import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s38142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657838145) (lf 7305793435686459179020) (lf 57349)) (node (lf 352291) (lf 1008913530189774888) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 1080980469271363612) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960349040680) (lf 909832137216704520) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1188972292932182020) (lf 3162411) (lf 115459727441956) (lf 1188972292932182020)) (node (lf 8560118005452542083208) (lf 1008908582051905594) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405532717255) (lf 9298122875837170237480) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1062972118612672548) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728588) (lf 3277139) (lf 801734196187250730) (lf 10035389081661512728588)) (node (lf 63225878470707) (lf 1135030262339436640) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 1008922876441264174) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641205973) (lf 122609640030268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8043618171440365453450) (lf 3408255) (lf 828760193340211250) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 1117009265485086736) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 8265123235300205346880) (lf 942183) (lf 942183)) (node (lf 9298289549712696230074) (lf 101164197019656) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597575) (lf 3285391) (lf 93463857414164) (lf 1597575)) (node (lf 15369347237) (lf 116561320181804) (lf 15369347237) (lf 15369347237)) (node (lf 15637979273) (lf 7600833269868454576168) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 882810539720867852) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3277107) (lf 8560172045895129923620) (lf 11476770955)) (node (lf 102816082649227) (lf 1008913531800387648) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 7084369473998944649260) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323242088) (lf 891817740988891178) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3473761) (lf 134152364916786) (lf 14161207443)) (node (lf 16443138213) (lf 6346436645261274316816) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 9297996782744185028662) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 1062958376529264710) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489084556) (lf 864780748316999696) (lf 909828284765143096) (lf 990879889489084556)) (node (lf 9224227823600260169882) (lf 8043537106642709839900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 8855401038958056620110) (lf 1925283) (lf 1925283)) (node (lf 139105067245789) (lf 8560172030501967134728) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 97861903990804) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 927837191689322542) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 954863187835404328) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 1564692) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3277117) (lf 108862791794726) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 1117005970372755534) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785989) (lf 9150449846254446313516) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679251) (lf 13289119814) (lf 7852679251) (lf 7852679251))) (node (node (lf 10256777044238822162438) (lf 3178861) (lf 15570108476) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 954857688666570768) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890928797) (lf 8265006138411358617658) (lf 123709890928797) (lf 123709890928797)) (node (lf 66528306077753) (lf 129755190755408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319055) (lf 774708756574732316) (lf 107757508788284) (lf 1319055)) (node (lf 1581247) (lf 954858788983521308) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1117012568583372890) (lf 16443580645) (lf 16443580645)) (node (lf 1007727) (lf 91268860657676) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 1044956066809085972) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 878307492667850806) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906611341) (lf 954876381975134248) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 14966620196) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301723147) (lf 3211591) (lf 8117477210822571278374) (lf 5301723147)) (node (lf 1433647) (lf 1008923975214694486) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 9298140892434703007788) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867109) (lf 15838576735) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101165808402568) (lf 3309941) (lf 120959835799626) (lf 101165808402568)) (node (lf 1405189058732695592) (lf 9297996761853464100880) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827031) (lf 9298276008120105762874) (lf 1827031) (lf 1827031)) (node (lf 1153058410180968632) (lf 630578718649188360) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6509830173) (lf 1116999920441557020) (lf 1044956066809086012) (lf 6509830173)) (node (lf 581699) (lf 954868684588318748) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 9150593986731289870426) (lf 16040927463) (lf 16040927463)) (node (lf 2023663) (lf 129751768203276) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 17249050817) (lf 8560280119092047478796) (lf 90119)) (node (lf 1400995) (lf 1116985074618228776) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 8265105201110486532124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 1004418174752014344) (lf 16175145191) (lf 16175145191))) (node (node (lf 11342520453) (lf 3375405) (lf 134151425392676) (lf 11342520453)) (node (lf 32438747504683) (lf 1135009371618508858) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 9298140890235679752232) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 14966636582) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 3211609) (lf 909820588183748650) (lf 79724123619464)) (node (lf 11289920815357025861650) (lf 1135039060579942512) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104575551798932480008470554) (lf 8265105211006091182126) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980549861) (lf 909834889686761540) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 3539327) (lf 990889780730888242) (lf 33537319477269)) (node (lf 33539064487963) (lf 8265123208911926280208) (lf 33539064487963) (lf 33539064487963)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732019261) (lf 120955406614536) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1335443) (lf 3178761) (lf 491540) (lf 1335443)) (node (lf 30239321546759) (lf 1008900885470511148) (lf 30239321546759) (lf 30239321546759)) (node (lf 127556637982856) (lf 8264916056523206393896) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 1004413776973873164) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3506487) (lf 8560280132286187012132) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 1116999922857476160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 9150404810258172526636) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132188991568) (lf 1099000916034355242) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 945853788618670227) (lf 3162467) (lf 111063023042616) (lf 945853788618670227)) (node (lf 16376070322) (lf 7084306408210998558736) (lf 16376070322) (lf 16376070322)) (node (lf 68725987057693) (lf 8265006136212335362102) (lf 68725987057693) (lf 68725987057693)) (node (lf 16577880247) (lf 111063492853834) (lf 16577880247) (lf 16577880247))) (node (node (lf 120957017759884) (lf 116557896769552) (lf 1062950674377441336) (lf 120957017759884)) (node (lf 33539064438813) (lf 9297915703657241051164) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 8855446074954330406990) (lf 1876069) (lf 1876069)) (node (lf 141304224653533) (lf 738667307118788620) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 108856349261844) (lf 11074117765)) (node (lf 1384489) (lf 963865988708352046) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 7896044225443127574568) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 122608700391444) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988683) (lf 3440961) (lf 127554489745446) (lf 11610988683)) (node (lf 11068316684945203691532) (lf 119860995842138) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269653364932) (lf 8855364991469339918380) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7718199347) (lf 1564752) (lf 7718199347) (lf 7718199347))) (node (node (lf 1761431) (lf 3309933) (lf 111063828348996) (lf 1761431)) (node (lf 7010591510958326464662) (lf 9150359758868735950864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 8265069188806141919290) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554793) (lf 1004423677276291154) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269903) (lf 864780749122306076) (lf 1062957271447273532) (lf 1269903)) (node (lf 1581121) (lf 6863008536317934354460) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1135030265627770976) (lf 15906676933) (lf 15906676933)) (node (lf 974943) (lf 7305676342096147333132) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 8117315080136474017828) (lf 13355835527)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 92919941079177) (lf 92919941079177)) (node (lf 129757137682572) (lf 9150512894450206359592) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177901) (lf 882810541331480612) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892722831) (lf 3162443) (lf 8560280133385698639910) (lf 13892722831)) (node (lf 11142328850567594852390) (lf 1117010368419266646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 9150666019036560490540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1675405039932162148) (lf 16376389748) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 6107144219) (lf 3539321) (lf 14764703824) (lf 6107144219)) (node (lf 16711622839) (lf 8265006115321614434320) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095471648) (lf 8855365002464456196160) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8255332443) (lf 8117197971152999383048) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319069) (lf 774711499381112872) (lf 1099008059235991612) (lf 1319069)) (node (lf 1630403) (lf 8855301932278463594524) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9298240000213807661152) (lf 16040911047) (lf 16040911047)) (node (lf 1958079) (lf 801717704855011340) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 17248952545) (lf 882795691481792532) (lf 1106053)) (node (lf 10773348923201055662114) (lf 1134999473396146216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893165191) (lf 9150593952646429409308) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 860280996711710732) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1384585) (lf 3359023) (lf 8117396144929766834212) (lf 1384585)) (node (lf 90068884478223274941366282) (lf 116561320345664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 9150666016837537234984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3359067) (lf 101167015591986) (lf 1204243)) (node (lf 12550824083) (lf 6420169578360718196752) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139091) (lf 8855419035764380090414) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023543) (lf 1062957271447494724) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 878287698908119056) (lf 909824986633027634) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9298239956233342550032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 963886882314960974) (lf 1876163) (lf 1876163)) (node (lf 68726792364093) (lf 801715504489578504) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 655380) (lf 1409359877)) (node (lf 100617059377319) (lf 1116999921515298860) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 6715398561528040243240) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 1004423672578670604) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3326265) (lf 93469628776486) (lf 1155085)) (node (lf 8633913991695749628042) (lf 116562058567758) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133604958691475) (lf 8855274919476792344620) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 14966784056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 151734014066692) (lf 3342691) (lf 129754720993336) (lf 151734014066692)) (node (lf 1499191) (lf 8043537100045640073232) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1008922876978135094) (lf 14832853205) (lf 14832853205)) (node (lf 9150697582724241866934) (lf 1062960575552520266) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221207) (lf 1008895936393117712) (lf 990893079265935416) (lf 221207)) (node (lf 68723839311917) (lf 7600833263271384809500) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 9298239990318203011150) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606975708) (lf 76971182817292) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 891820483057057812) (lf 1006706695)) (node (lf 31338833174537) (lf 1008913530592428078) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463941) (lf 9297996775047603634216) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314358828) (lf 129755190755348) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293049477) (lf 3547567) (lf 8117396146029278461990) (lf 95118293049477)) (node (lf 130303739125901) (lf 131955623329827) (lf 130303739125901) (lf 130303739125901)) (node (lf 134155184283844) (lf 1080980470345105452) (lf 134155184283844) (lf 134155184283844)) (node (lf 16443662515) (lf 14966997074) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 3441009) (lf 129755526299716) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 8264925050528321617936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811344028) (lf 1080980471284629562) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283577) (lf 1099000918718709842) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1564823) (lf 116561320050716) (lf 111056043720764) (lf 1564823)) (node (lf 11806492703664705601568) (lf 7084387479601361141788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 8265123247394833252438) (lf 15369543845) (lf 15369543845)) (node (lf 2105591) (lf 9395732492) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 765702101975515172) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1135007172595253302) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139655) (lf 1008922876038610984) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484269) (lf 909832139095752740) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706439) (lf 3359055) (lf 107763548586026) (lf 13892706439)) (node (lf 131403384971431) (lf 1080983768276009050) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 954868685796278318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320661) (lf 1004413779524010034) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361547) (lf 3391869) (lf 120960372670546) (lf 10537361547)) (node (lf 12953526441) (lf 954876380364521488) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 981901279884951616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599019) (lf 882780298318872584) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 878307491728326696) (lf 1062977062656868432) (lf 1319057)) (node (lf 178127595151426) (lf 7896134290838605381660) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 1004393985495842824) (lf 15503777959) (lf 15503777959)) (node (lf 8658067569) (lf 8117396131735627300876) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 11140382740) (lf 1597573)) (node (lf 11611218085) (lf 864785697394393132) (lf 11611218085) (lf 11611218085)) (node (lf 8486466157489704943750) (lf 6420241649148895789096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 14966423564) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3506479) (lf 891802890870947876) (lf 5033517067)) (node (lf 129204361732267) (lf 981891934036115520) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 8264925065921484406828) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1004400584847409194) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570207763) (lf 3539291) (lf 115460666966066) (lf 5570207763)) (node (lf 133603213598867) (lf 954848892573417488) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 9150666020136072118318) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986896951) (lf 1004413780866187334) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736230924) (lf 878297594512916496) (lf 8560280139982768406578) (lf 85837127663781805736230924)) (node (lf 855786745484361882) (lf 7084306414808068325404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 1117009269645836366) (lf 1892547) (lf 1892547)) (node (lf 114852675792889672121417788) (lf 74772159889416) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 15838576660) (lf 2483134469)) (node (lf 100617059360903) (lf 819750800632234030) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 9297942731852075089960) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 105014366601236) (lf 16846250187) (lf 16846250187))) (node (node (lf 80999653353768227677749252) (lf 3473723) (lf 97867675353126) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1008919579315667022) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 954868685662060588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663525096) (lf 1826876) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3691175955) (lf 3228009) (lf 13556596796) (lf 3691175955)) (node (lf 65424633258007) (lf 9297915697060171284496) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832853149) (lf 8043744286519220420662) (lf 14832853149) (lf 14832853149)) (node (lf 8121147497) (lf 122609640030288) (lf 8121147497) (lf 8121147497))) (node (node (lf 778255) (lf 1116999919636250640) (lf 8707908139066776682552) (lf 778255)) (node (lf 532543) (lf 8264916049926136627228) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1117010369560117334) (lf 7852564549) (lf 7852564549)) (node (lf 1056891) (lf 7231862344203410636812) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 111056043720724) (lf 2617434119)) (node (lf 57728185999397) (lf 1116999921649516590) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463885) (lf 8265006128515753967656) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 765702102982148132) (lf 16980484331) (lf 16980484331))) (node (node (lf 6346382602072256233604) (lf 3260741) (lf 990883183661121574) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 136353670520952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151127) (lf 9150548925446248644652) (lf 5839151127) (lf 5839151127)) (node (lf 16846315699) (lf 15570821224) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808402568) (lf 3539313) (lf 127556637229126) (lf 101165808402568)) (node (lf 66524279136297) (lf 7084369458605781860368) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 8265105217603160948794) (lf 778327) (lf 778327)) (node (lf 9445854497302812360888) (lf 630578715964833800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627507527822) (lf 1008913529384468508) (lf 120952453726268) (lf 8191210140627507527822)) (node (lf 140750441922720) (lf 8855274910680699322396) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274535) (lf 8855446079352376918102) (lf 7047274535) (lf 7047274535)) (node (lf 2056439) (lf 9395896332) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1188959098322862084) (lf 3326247) (lf 107763145932836) (lf 1188959098322862084)) (node (lf 128105521160329) (lf 116560716128314) (lf 128105521160329) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 8043744278822639026216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 1004423674189283364) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898509) (lf 3211601) (lf 120957688315946) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 1135026965952036954) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 23086432342) (lf 8265069182209072152622) (lf 23086432342) (lf 23086432342)) (node (lf 16443662549) (lf 1099000916571226162) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111123) (lf 3506557) (lf 134155183489116) (lf 14698111123)) (node (lf 16711622825) (lf 963886878154211344) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 1135023667215827008) (lf 876645) (lf 876645)) (node (lf 16846315707) (lf 738665111048454152) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813457) (lf 981877088682983464) (lf 15100813457) (lf 15100813457)) (node (lf 1459221259480481796) (lf 9298086840443081441308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 105012487749640) (lf 66527500754985) (lf 66527500754985)) (node (lf 8658034785) (lf 945832893065166860) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 7748515293456293724172) (lf 90117)) (node (lf 417827) (lf 1080956280485314600) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 1117009266290393116) (lf 15369674949) (lf 15369674949)) (node (lf 13282196222757368004648) (lf 909801897895477256) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342520455) (lf 3244331) (lf 120957285662756) (lf 11342520455)) (node (lf 1044936279962468488) (lf 1008913531397734458) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 8265123222106065813544) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1099000915631702052) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3293523) (lf 828755793951522858) (lf 10035389081661512728584)) (node (lf 63225878437907) (lf 1135030264486920288) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398212635) (lf 1080980470479323182) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 122610311200828) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 3441023) (lf 882803388063383602) (lf 1286173)) (node (lf 16711622825) (lf 1135023663994601488) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 9298140903429819285568) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 9127297032) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3293443) (lf 1044928579017981972) (lf 1204363)) (node (lf 8412490009117514285188) (lf 963864889196724268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15570878660) (lf 954857690277183528) (lf 15570878660) (lf 15570878660)) (node (lf 7449976939) (lf 891817738975625228) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3309875) (lf 8707745998485074772004) (lf 13624254603)) (node (lf 129205167055019) (lf 1080969474624847936) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 954863188103839788) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577312605488510992464) (lf 105014769614890) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 3490145) (lf 12348522552) (lf 12013756563)) (node (lf 16443187365) (lf 6420223621556246741008) (lf 16443187365) (lf 16443187365)) (node (lf 68725987057755) (lf 7600923349557583544374) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130775) (lf 1062958370959122502) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017759898) (lf 878307490117713936) (lf 101160438956088) (lf 120957017759898)) (node (lf 35738222026797) (lf 8264898035527627112476) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 8265123242996786741326) (lf 1990851) (lf 1990851)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 1044932977064558612) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 927848737299611694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 8264961092519480180776) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712109) (lf 1826836) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652997286160605188) (lf 3350935) (lf 111061815083046) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 1135020366734786638) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206611) (lf 9298023798844391161900) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679219) (lf 14966898758) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 3195245) (lf 15838576700) (lf 1237139)) (node (lf 101717107859607) (lf 7895981161854204739600) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 8855301948771138011194) (lf 16980386013) (lf 16980386013)) (node (lf 8121131065) (lf 129757338239056) (lf 8121131065) (lf 8121131065))) (node (node (lf 1564833) (lf 783715955829489692) (lf 945863679390810172) (lf 1564833)) (node (lf 1564859) (lf 8264925057125391384604) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1135026967092887642) (lf 15638241477) (lf 15638241477)) (node (lf 1007711) (lf 747674507984289804) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 91270471270436) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 927841589735833654) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129757137682628) (lf 8043708250025619996712) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507057823917) (lf 1004400584444756004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723143) (lf 3227975) (lf 8707773021182350671910) (lf 5301723143)) (node (lf 25841409253391) (lf 1008923977362178134) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 8855446056262632734764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936103172250681444) (lf 15839518828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12349341832) (lf 3252619) (lf 127556905664586) (lf 12349341832)) (node (lf 12953526455) (lf 7600923328666862616592) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 954876383585747008) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 7231754255613330292744) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 1134996726765027356) (lf 1062970465587003452) (lf 4362346513)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 9298239996915272777818) (lf 16577798375) (lf 16577798375)) (node (lf 2023647) (lf 134149814779916) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 17249018097) (lf 8707854071681992327180) (lf 155655)) (node (lf 1466531) (lf 1116999921246863400) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 8855419025868775440412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 1062954524547579912) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1122437) (lf 3391789) (lf 7305739405685070168100) (lf 1122437)) (node (lf 25841543503883) (lf 927847087293972544) (lf 25841543503883) (lf 25841543503883)) (node (lf 999912930287337614) (lf 8855446054063609479208) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3227993) (lf 93463857561642) (lf 87970662170764)) (node (lf 12550856883) (lf 1135043458626453624) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 8855401021365870575662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 107764957970500) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 92369916026920) (lf 1044932977064640562) (lf 33537050976269)) (node (lf 67624059232307) (lf 9150593946049359642640) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 9150666030031676768320) (lf 1892581) (lf 1892581)) (node (lf 68727329366109) (lf 127552476479496) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 13153894420) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1008913530458210348) (lf 56628540153895) (lf 56628540153895)) (node (lf 15570878600) (lf 8855211866882985787432) (lf 15570878600) (lf 15570878600)) (node (lf 7181262891) (lf 105012756348940) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3178809) (lf 8707908128071660404772) (lf 13624369291)) (node (lf 8633913991695816810658) (lf 1135012670153392192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 7084387488397454164012) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 12819251250) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243008891726479364) (lf 3228003) (lf 12348686392) (lf 1243008891726479364)) (node (lf 134152768077988) (lf 7600815242275805528080) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709890978005) (lf 8855301946572114755638) (lf 123709890978005) (lf 123709890978005)) (node (lf 16577781975) (lf 122609103142986) (lf 16577781975) (lf 16577781975))) (node (node (lf 270363) (lf 116561319952400) (lf 1098979471933276216) (lf 270363)) (node (lf 68723570860077) (lf 6420241642551826022428) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 9150593980134220103758) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527069) (lf 9395404812) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 5369200660) (lf 13221601413)) (node (lf 31338833174565) (lf 963877534318641198) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314768011) (lf 8264979106917989695528) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429734148749317144620) (lf 122608834625556) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293082253) (lf 3473729) (lf 129753513033766) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 119860996104282) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120960574963908) (lf 9298086849239174463532) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577896691) (lf 778320) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 3342701) (lf 13153992772) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 7600842263873569800208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 9298086856935755857978) (lf 14832803997) (lf 14832803997)) (node (lf 136905775554745) (lf 1044950569250971730) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1564827) (lf 878307490923020316) (lf 909835981346619452) (lf 1564827)) (node (lf 11806208975238779568160) (lf 7084369465202851627036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 1117024663211278448) (lf 15906676901) (lf 15906676901)) (node (lf 909407) (lf 7748398199865981878284) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8707610890496253411364) (lf 11208417415)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970471896088716) (lf 9298086847040151207976) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 1004410480049553444) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3195211) (lf 8707854085975643488294) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 9298239971626505338924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1675407238955417700) (lf 122607492366386) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3959644179) (lf 3187075) (lf 15570108496) (lf 3959644179)) (node (lf 12953526455) (lf 8855301925681393827856) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474209) (lf 9150512907644345892928) (lf 141302345474209) (lf 141302345474209)) (node (lf 8255332411) (lf 738665108095533064) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805813393) (lf 819747502097350696) (lf 8707908145663846449220) (lf 10805813393)) (node (lf 1663171) (lf 9150449837458353291292) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 9298276029010826690656) (lf 16040911015) (lf 16040911015)) (node (lf 9445859000902036996286) (lf 8117369110137863028748) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 891802890870751252) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 9298167905236374257692) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 9395757068) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3408175) (lf 8560118002699601379364) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 963875884313002048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 9298239969427482083368) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3391835) (lf 11945869362) (lf 1543675923)) (node (lf 16308986035) (lf 6862891436130552741904) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139083) (lf 8855446057362144362542) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147495) (lf 1098986074036666436) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 756694357259911184) (lf 8560199075189475590194) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 6346436651858344083484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 981901280824475726) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658419804) (lf 7453286321284087955464) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3391755) (lf 14093533204) (lf 2483101701)) (node (lf 96218610196615) (lf 1135001672419213347) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500754599946) (lf 954858789788827688) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 1062954524816015372) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3359035) (lf 765703200144965670) (lf 15944059559947)) (node (lf 1417261) (lf 963883583041880142) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 9150422824656682041388) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 516156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1243008891726479364) (lf 3424615) (lf 134152767569976) (lf 1243008891726479364)) (node (lf 31339772796967) (lf 8264898028930557345808) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 1080980471016194102) (lf 139103053766869) (lf 139103053766869)) (node (lf 2039929) (lf 1062972121162809418) (lf 2039929) (lf 2039929))) (node (node (lf 221199) (lf 1008913528579162128) (lf 1044936275599687736) (lf 221199)) (node (lf 68723839311901) (lf 954857689471877148) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 981902380738756694) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609606910172) (lf 6272631652368769122316) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1543577607) (lf 3326229) (lf 107757508788244) (lf 1543577607)) (node (lf 57728185999399) (lf 1080959579020197934) (lf 57728185999399) (lf 57728185999399)) (node (lf 13624713357) (lf 7600923341861002149928) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091627) (lf 129757338238996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3178821) (lf 882796790993616934) (lf 10537246853)) (node (lf 130303739076749) (lf 131955623329859) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1117009267364134956) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 14765514844) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 3457393) (lf 134153572876356) (lf 14429905047)) (node (lf 1515577) (lf 8855220860888101011472) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1117009268303659066) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 1062972122370768988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826967) (lf 963877533110681628) (lf 945866977925742652) (lf 1826967)) (node (lf 11806492703664705568800) (lf 7600896313666168111132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9003074085041038983332) (lf 8855419057754612645974) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2105583) (lf 107761535320076) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3326245) (lf 97867541135396) (lf 1122313)) (node (lf 101716168319113) (lf 864793393975787578) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806795) (lf 1080980470076669992) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167084) (lf 1004413778584485924) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892968591) (lf 3457359) (lf 111062083518506) (lf 13892968591)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967255) (lf 7896071250339426730030) (lf 8120967255) (lf 8120967255)) (node (lf 16712114419) (lf 122607492530226) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 3416479) (lf 129756465823826) (lf 12550643867)) (node (lf 1581241) (lf 8855364976076177129488) (lf 1581241) (lf 1581241)) (node (lf 1153045214564941984) (lf 1008922877649223744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599003) (lf 74772159561736) (lf 16980599003) (lf 16980599003))) (node (node (lf 1581217) (lf 927833887449874467) (lf 9003074085033454960744) (lf 1581217)) (node (lf 178125514752004) (lf 8043708243428550230044) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076870068535266164902) (lf 860280996443275272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067553) (lf 891789696731414540) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 11408850964) (lf 1138823)) (node (lf 11342749829) (lf 878307491996762156) (lf 11342749829) (lf 11342749829)) (node (lf 15637995717) (lf 6715389554328785485864) (lf 15637995717) (lf 15637995717)) (node (lf 16175145129) (lf 1004400582834143244) (lf 16175145129) (lf 16175145129))) (node (node (lf 80396297311661228071944203) (lf 3522863) (lf 90165322678308) (lf 80396297311661228071944203)) (node (lf 102815948431499) (lf 1008911876090232867) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271053890756686) (lf 8855220876281263800364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186217) (lf 1004403883382341674) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570224147) (lf 3318163) (lf 120958225186866) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 8264843985735028801552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 9298239972726016966702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798647) (lf 108864469598278) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 819744752043212816) (lf 8707854092572713254962) (lf 121506572230797)) (node (lf 1126004372998078634) (lf 7600815248872875294748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 1135023668155351118) (lf 1892515) (lf 1892515)) (node (lf 114852565098911132447113276) (lf 1044909887320457224) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3260685) (lf 16375513108) (lf 4630618117)) (node (lf 127005875364007) (lf 837765199141748782) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 6863008542915004121128) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 122606552645652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 101166210285606) (lf 9887580933094851559428)) (node (lf 33538124898317) (lf 1080977167783411747) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929188018558074372242) (lf 7896071249239915102252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 13154902084) (lf 1990771) (lf 1990771))) (node (node (lf 3691175943) (lf 3260777) (lf 655420) (lf 3691175943)) (node (lf 65424633159703) (lf 6420241635954756255760) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103053766813) (lf 9150593966940080570422) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926621122665) (lf 120959097602128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86441664369572614215221262) (lf 1134996725959720976) (lf 9003056044246666379320) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8855211860285916020764) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 1135024768069632086) (lf 7852564517) (lf 7852564517)) (node (lf 1056879) (lf 7305649320498383061004) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 1044946171204288532) (lf 4764917767)) (node (lf 57727112224777) (lf 1135002774548742190) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611397) (lf 8855301938875533361192) (lf 15906611397) (lf 15906611397)) (node (lf 139104127639725) (lf 1004396186398179364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3293509) (lf 1062940778772791334) (lf 1171471)) (node (lf 129753983303820) (lf 138552693776508) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839052823) (lf 9298122878036193493036) (lf 5839052823) (lf 5839052823)) (node (lf 16309182643) (lf 15570108511) (lf 16309182643) (lf 16309182643))) (node (node (lf 10738647176) (lf 3178869) (lf 129755660517446) (lf 10738647176)) (node (lf 66524816023593) (lf 9150404794865009737744) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 9298140900131284402234) (lf 778319) (lf 778319)) (node (lf 1153058410315284664) (lf 6051162634893771505672) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1318945) (lf 1080953531236483100) (lf 127550328799292) (lf 1318945)) (node (lf 1153027620231119008) (lf 9150422815860589019164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986798631) (lf 9150593984532266614870) (lf 7986798631) (lf 7986798631)) (node (lf 2056431) (lf 115458116829196) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061023700435124228) (lf 3375401) (lf 108862657576996) (lf 9740061023700435124228)) (node (lf 828755251310133384) (lf 116561320296506) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 8265105207707556298792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1044940127917113380) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898505) (lf 3244369) (lf 127554758180906) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 1080987066810892384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 23086432352) (lf 8855364992568851546158) (lf 23086432352) (lf 23086432352)) (node (lf 139104933028069) (lf 882810542673657912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 3539325) (lf 129757942218856) (lf 12550627467)) (node (lf 2039993) (lf 981901276663726096) (lf 2039993) (lf 2039993)) (node (lf 942181) (lf 8043744292016778559552) (lf 942181) (lf 942181)) (node (lf 16846250203) (lf 91268592222216) (lf 16846250203) (lf 16846250203))) (node (node (lf 15101075617) (lf 1008898681950502947) (lf 15101075617) (lf 15101075617)) (node (lf 1745093) (lf 963886878959517724) (lf 1745093) (lf 1745093)) (node (lf 66528037642341) (lf 882810539452432392) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034753) (lf 990868890009960460) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 990868890010124300) (lf 155653)) (node (lf 1351843) (lf 1116985074618007587) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1135023664799907868) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 1004413776705437704) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1122439) (lf 3260715) (lf 127554355527716) (lf 1122439)) (node (lf 1044936279962452104) (lf 1080966176089964602) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405532717199) (lf 8855419032465845207080) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1004396186532397094) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512712200) (lf 3424599) (lf 828755795293700138) (lf 10035389081661512712200)) (node (lf 11289668611578869858322) (lf 1117024662070427760) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 67626072694859) (lf 1117009267498352686) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114389) (lf 891820491177246788) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 3473791) (lf 909824986230259762) (lf 33537051025429)) (node (lf 1531963) (lf 8855401004873196158992) (lf 1531963) (lf 1531963)) (node (lf 876611) (lf 8855446067257749012544) (lf 876611) (lf 876611)) (node (lf 68727732084845) (lf 107761266884616) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335435) (lf 3318163) (lf 11945787412) (lf 1335435)) (node (lf 1368103) (lf 963877534184423468) (lf 1368103) (lf 1368103)) (node (lf 13289160840) (lf 7895981175048344272936) (lf 13289160840) (lf 13289160840)) (node (lf 8255283307) (lf 1004411577950584844) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3326259) (lf 9002893903664964468772) (lf 11476787339)) (node (lf 129204361715851) (lf 1080971125838446656) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512453668770955282) (lf 8264961094718503436332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13577380161132323242064) (lf 1004418177033715754) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161240211) (lf 3514795) (lf 107764488110136) (lf 14161240211)) (node (lf 12349489316) (lf 6715371526736136437776) (lf 12349489316) (lf 12349489316)) (node (lf 53332555816989) (lf 954868686333149238) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130743) (lf 1062972120894373958) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084556) (lf 927831143100301328) (lf 990893079265771576) (lf 990879889489084556)) (node (lf 35738222026781) (lf 8855193845887406506012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 9150566958536455831630) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 1062924286098538504) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 101159096746004) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 116559910821934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 8855256902879259574312) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 14965768212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049483) (lf 3375425) (lf 11140726822) (lf 95118293049483)) (node (lf 59926403915789) (lf 1135020368882270286) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 954876382243569708) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896947) (lf 13557555274) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237127) (lf 3244397) (lf 16375513148) (lf 1237127)) (node (lf 135802102669479) (lf 8264916043329066860560) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 9150449853951027707962) (lf 15101304989) (lf 15101304989)) (node (lf 8121032761) (lf 134153237332048) (lf 8121032761) (lf 8121032761))) (node (node (lf 1826977) (lf 819744752848519196) (lf 990899676335603772) (lf 1826977)) (node (lf 1564855) (lf 8855220867485170778140) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 1080987070099226720) (lf 15638241445) (lf 15638241445)) (node (lf 1007679) (lf 93467883945996) (lf 1007679) (lf 1007679)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 747687702123823140) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 981884785264377910) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120959836651660) (lf 8265069178910537269288) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980517101) (lf 90166329311268) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 3260743) (lf 9002920926362240368678) (lf 5301985295)) (node (lf 61026049810471) (lf 1080981569252753494) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 9150593961442522431532) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 16376127604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 3424633) (lf 134153975529546) (lf 1269787)) (node (lf 12416639145) (lf 954868683783012368) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 8043708263219759530048) (lf 1843297) (lf 1843297)) (node (lf 8389615707) (lf 7453115184498247565320) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830161) (lf 774711497837576227) (lf 1062977062656868412) (lf 6509830161)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 9298276025712291807322) (lf 15638257863) (lf 15638257863)) (node (lf 2023615) (lf 801717703512834060) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 17249018081) (lf 11006148628) (lf 155659)) (node (lf 1351717) (lf 1134999473395925027) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 9150566931048665137180) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 860277698176778252) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342585993) (lf 3457325) (lf 7453313358275015016484) (lf 11342585993)) (node (lf 58827026571307) (lf 927848738507571264) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998050958) (lf 9150593959243499175976) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1004411579695415334) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 3277145) (lf 990885382684377130) (lf 87970662170760)) (node (lf 12282388627) (lf 6198808649475800924176) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 9298122879135705120814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547861) (lf 1004418178778546244) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237020685) (lf 123158389325859) (lf 1062947375842558002) (lf 51129237020685)) (node (lf 32439015923739) (lf 9298167898639304491024) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 9298239982621621616704) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 129751499767816) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3227913) (lf 13288128532) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080958479508570156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15570862216) (lf 9150359772062875484200) (lf 15570862216) (lf 15570862216)) (node (lf 16040960235) (lf 122604942393356) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3211577) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 1135014321366990912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 7600896322462261133356) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 14966734898) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243008891726479364) (lf 3260771) (lf 120958627840056) (lf 1243008891726479364)) (node (lf 16376021156) (lf 954855489643282448) (lf 16376021156) (lf 16376021156)) (node (lf 15101305051) (lf 9150512902146787754038) (lf 15101305051) (lf 15101305051)) (node (lf 16577781943) (lf 1004418179181199434) (lf 16577781943) (lf 16577781943))) (node (node (lf 270351) (lf 963877532305375248) (lf 891813886658396216) (lf 270351)) (node (lf 68723570860061) (lf 6715389547731715719196) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 9298167932724164952142) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345131228) (lf 828739301008375820) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 115454224334868) (lf 13221798021)) (node (lf 22542605918217) (lf 981880387217866798) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 8855274917277769089064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 12818448404) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537279629) (lf 3506497) (lf 134151559610406) (lf 10537279629)) (node (lf 95119232770189) (lf 123159530725472) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154714497220) (lf 963886880033259564) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846332147) (lf 1826896) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 3285391) (lf 120959433146436) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 954858788178214928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 981901279482298426) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905775456441) (lf 1062972121699680338) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826971) (lf 927831143905607708) (lf 108857020432444) (lf 1826971)) (node (lf 11806492703664705601592) (lf 954863187030097948) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 1135039061720793200) (lf 16443547845) (lf 16443547845)) (node (lf 115457138689183988937637950) (lf 97865930522636) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 93469494558756) (lf 13355901063)) (node (lf 101716168335497) (lf 1080971125167358006) (lf 101716168335497) (lf 101716168335497)) (node (lf 129757137633420) (lf 963886879764824104) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104127590573) (lf 891817740586237988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706443) (lf 3244363) (lf 101166478721066) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 1008926174237950042) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 9298276000423524368428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1675407239156768868) (lf 1004410480989077554) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 6107389979) (lf 3219847) (lf 15838576720) (lf 6107389979)) (node (lf 12416639145) (lf 9150449830861283524624) (lf 12416639145) (lf 12416639145)) (node (lf 140752589668572) (lf 9298086860234290741312) (lf 140752589668572) (lf 140752589668572)) (node (lf 8255135803) (lf 9126969352) (lf 8255135803) (lf 8255135803))) (node (node (lf 12953329821) (lf 837761900606865448) (lf 9003056050843736145988) (lf 12953329821)) (node (lf 1728707) (lf 9298023790048298139676) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959)) (node (lf 2105473) (lf 8707664920497642422284) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 90165322481684) (lf 1204357)) (node (lf 10773348921001831055364) (lf 819749701120606252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430036103) (lf 9298239962830412316700) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 12818939916) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3440943) (lf 8707691955289546227748) (lf 2885787659)) (node (lf 102816082665643) (lf 963877535526600768) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 9298275998224501112872) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 12819185706) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 3473755) (lf 107764085456946) (lf 1812111379)) (node (lf 16308920467) (lf 7084252365015470014480) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139035) (lf 9150593962542034059310) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121147479) (lf 909835989198389318) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 774708755769425936) (lf 8707773027779420438578) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 6715371533333206204444) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1008922878588747854) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672658419772) (lf 8117369107938839773192) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 14764703764) (lf 4630585349)) (node (lf 127005338443943) (lf 1135001675037114412) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 8264925063722461151272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 1062972117002059788) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 3391803) (lf 7453250308979743342630) (lf 15944059559941)) (node (lf 33538124898341) (lf 981897979403911246) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953375891) (lf 9297996777246626889772) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 1564732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 151734483853316) (lf 3178857) (lf 13153894460) (lf 151734483853316)) (node (lf 30239992635415) (lf 8855193839290336739344) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733455517) (lf 1117009268035223606) (lf 121510733455517) (lf 121510733455517)) (node (lf 66528440393833) (lf 1099000918181838922) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 778267) (lf 1080953530431176720) (lf 1062950674377605176) (lf 778267)) (node (lf 68723570745373) (lf 7895981168451274506268) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 1008923978503028822) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 90169349013516) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3227927) (lf 945863679390810132) (lf 2617319431)) (node (lf 57727112241161) (lf 1080971124630487086) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611403) (lf 954868685393625128) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 1004393987374891044) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 3195205) (lf 909818389160493094) (lf 11610988677)) (node (lf 95119165653132) (lf 131955624009840) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151175) (lf 1135023665873649708) (lf 5839151175) (lf 5839151175)) (node (lf 16577880243) (lf 14764728412) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 3482023) (lf 13288210502) (lf 12416376969)) (node (lf 35737953558569) (lf 9150368766067990708240) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1135023666813173818) (lf 794719) (lf 794719)) (node (lf 141303956185273) (lf 1062977068226936936) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564815) (lf 981874339434151964) (lf 1062960569982206012) (lf 1564815)) (node (lf 106115624272032) (lf 954865386053386268) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 108861046964236) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541129293831) (lf 3162407) (lf 101166076067876) (lf 22541129293831)) (node (lf 128105521160357) (lf 878307492936286266) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139599) (lf 1117009267095699496) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 122606553006116) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3490127) (lf 11409162282) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 1117012567442522202) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 189124053827670) (lf 8265006131814288850990) (lf 189124053827670) (lf 189124053827670)) (node (lf 139104664576213) (lf 1004418177570586674) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 3441021) (lf 127558113624156) (lf 14698127515)) (node (lf 16711688377) (lf 9150512881256066826256) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 1080980471687282752) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980598971) (lf 90169080578056) (lf 16980598971) (lf 16980598971))) (node (node (lf 1843361) (lf 927833893154439208) (lf 1843361) (lf 1843361)) (node (lf 1459221259480481796) (lf 8265069172313467502620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 12818907144) (lf 1908841) (lf 1908841)) (node (lf 8658067521) (lf 909804095509331980) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 882798990016725012) (lf 1204359)) (node (lf 15369314469) (lf 927836092177694764) (lf 15369314469) (lf 15369314469)) (node (lf 13356277897) (lf 6862963506918730334248) (lf 13356277897) (lf 13356277897)) (node (lf 16712016041) (lf 860288693293219852) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3162419) (lf 990882084149493796) (lf 9597722763)) (node (lf 129205167038635) (lf 1008911880586788928) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791076880) (lf 9150368781461153497132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 93464864194602) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3375457) (lf 127555295051826) (lf 5570453523)) (node (lf 12416606373) (lf 8855139796094808195088) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029609626) (lf 9298276001523035996206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986667575) (lf 122608834707526) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 878301992559493136) (lf 8707908135768241799218) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 954855490448588828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 8043744299713359953998) (lf 1990891) (lf 1990891)) (node (lf 114852675792886373586534460) (lf 1062924286098374664) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 882803388063301652) (lf 2483200005)) (node (lf 127005338427527) (lf 864786796906020910) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893197963) (lf 7084369471799921393704) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 122606686879764) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 11140562982) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 1080977171206242382) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 8265006130714777223212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 13154115652) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659591) (lf 3309929) (lf 14093533244) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 7084324422609508073488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 7600923351756606799930) (lf 15101305045) (lf 15101305045)) (node (lf 8658034805) (lf 120952655151184) (lf 8658034805) (lf 8658034805))) (node (node (lf 1319067) (lf 1135014318145765392) (lf 9003074058645175894072) (lf 1319067)) (node (lf 516151) (lf 9150359765465805717532) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 1008926177526284378) (lf 6778560549) (lf 6778560549)) (node (lf 1056863) (lf 738667310071709708) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 120952453726228) (lf 4765048839)) (node (lf 57728185999369) (lf 837769597188259894) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832672909) (lf 9150449844055423057960) (lf 14832672909) (lf 14832672909)) (node (lf 15906726061) (lf 11006369828) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154255887) (lf 3342661) (lf 8707745999584586399782) (lf 3154255887)) (node (lf 1062944631225090188) (lf 981902377450422358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7986667543) (lf 8855419034664868462636) (lf 7986667543) (lf 7986667543)) (node (lf 2007157) (lf 15571083368) (lf 2007157) (lf 2007157))) (node (node (lf 12349341846) (lf 3228021) (lf 134153707094086) (lf 12349341846)) (node (lf 1405189058732695606) (lf 7084387473004291375120) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1843423) (lf 9298167921729048674362) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933496) (lf 76974940848136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214830097) (lf 1080971123422527516) (lf 129749620490300) (lf 2214830097)) (node (lf 1597507) (lf 9297996768450533867548) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 9298167937122211463254) (lf 6912794663) (lf 6912794663)) (node (lf 2056415) (lf 120955675049996) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1188972292462395396) (lf 3424553) (lf 111061680865316) (lf 1188972292462395396)) (node (lf 1044936279962468516) (lf 963877535123947578) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 8855401018067335692328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 1062954526426628132) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361882121) (lf 3260753) (lf 129753781469226) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 963886880167477294) (lf 1794139) (lf 1794139)) (node (lf 139104933028053) (lf 1062972119954849848) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 3359103) (lf 134155988795496) (lf 14698111115)) (node (lf 12953526441) (lf 1008922874427998224) (lf 12953526441) (lf 12953526441)) (node (lf 827459) (lf 8265105220901695832128) (lf 827459) (lf 827459)) (node (lf 16846250171) (lf 7231889363602151653384) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 1008898686447255592) (lf 303139) (lf 303139)) (node (lf 1876165) (lf 981901277469032476) (lf 1876165) (lf 1876165)) (node (lf 66528037642281) (lf 891817738707189768) (lf 66528037642281) (lf 66528037642281)) (node (lf 8657969249) (lf 1044912086343712780) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 548869) (lf 17249050849) (lf 1062926485121794060) (lf 548869)) (node (lf 1368227) (lf 1116985077504344104) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 8043744272225569259548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 105012487913480) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520455) (lf 3309867) (lf 129753378816036) (lf 11342520455)) (node (lf 1400875) (lf 1116994973108994106) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 9150566937645734903848) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 12819152934) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3178841) (lf 882798990016872490) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 1135039058432458864) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961290) (lf 1135023666007867438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664461525) (lf 1004411581708681284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51129237069845) (lf 3506559) (lf 97861904072754) (lf 51129237069845)) (node (lf 33539064487979) (lf 9150548910053085855760) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 9150593972437638709312) (lf 942115) (lf 942115)) (node (lf 68727732019293) (lf 9127460872) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597579) (lf 3350935) (lf 12348489748) (lf 1597579)) (node (lf 30239724216359) (lf 981879287706239020) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556637982856) (lf 8043555127638289121320) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742795) (lf 909832137485139980) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3424567) (lf 1062939679261327396) (lf 13624270987)) (node (lf 129205167022219) (lf 1116998271643877440) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 8855256905078282829868) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209296) (lf 1062954526829281322) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161436819) (lf 3539297) (lf 108863999754296) (lf 14161436819)) (node (lf 134152768077988) (lf 6862945479326081286160) (lf 134152768077988) (lf 134152768077988)) (node (lf 68725718605853) (lf 7896071254737473241142) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 120956816408716) (lf 927848735286345744) (lf 1044936275599523896) (lf 120956816408716)) (node (lf 68723839311931) (lf 9150341751067296202780) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 9298140911126400680014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719069) (lf 8707908112678497615880) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 990893079265738772) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 116561320198190) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 7084387486198430908456) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 107764957872148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246859) (lf 3408193) (lf 120957419880486) (lf 10537246859)) (node (lf 59927477723149) (lf 117661972848726) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 8265069181109560524844) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255332403) (lf 14966931530) (lf 8255332403) (lf 8255332403))) (node (node (lf 1499287) (lf 3260781) (lf 108864805060676) (lf 1499287)) (node (lf 135801968418983) (lf 8855211853688846254096) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 9298023806540972556346) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 134155384815696) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269911) (lf 837759151358033948) (lf 1044942872669356092) (lf 1269911)) (node (lf 1564847) (lf 9150368772665060474908) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1117015867118256224) (lf 16443613413) (lf 16443613413)) (node (lf 974959) (lf 765688906493804556) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 7453232293481722200100) (lf 11208351879)) (node (lf 101716168335525) (lf 1008906383028650038) (lf 101716168335525) (lf 101716168335525)) (node (lf 129755929673868) (lf 8855364989270316662824) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104396091565) (lf 122606552842276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 3342663) (lf 1062940778772955174) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 1080981571400237142) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 9298167914032467279916) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675407239156768882) (lf 16375513183) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 3959660571) (lf 3449251) (lf 14093533264) (lf 3959660571)) (node (lf 1515703) (lf 7896071233846752313360) (lf 1515703) (lf 1515703)) (node (lf 6510321745) (lf 8265069192104676802624) (lf 6510321745) (lf 6510321745)) (node (lf 8389615675) (lf 630578719991365640) (lf 8389615675) (lf 8389615675))) (node (node (lf 6510092321) (lf 774711505823563816) (lf 1099005860212703292) (lf 6510092321)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 9150666047623862812768) (lf 15638257831) (lf 15638257831)) (node (lf 1958111) (lf 7453286323483111211020) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018049) (lf 90163980304404) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 1134999476013858856) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503843527) (lf 8855446047466539712540) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 1004392886252634124) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187977) (lf 3506477) (lf 828752496758816804) (lf 1187977)) (node (lf 58827831894059) (lf 116561118781504) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 9298167911833444024360) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662154376) (lf 3293529) (lf 1062942977796046890) (lf 87970662154376)) (node (lf 16308953267) (lf 6346382602065745772560) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 8265123225404600696878) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298276040563618513108) (lf 1062957277017636932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51131384569877) (lf 734172510832263184) (lf 8707746006181656166450) (lf 51131384569877)) (node (lf 67623924949035) (lf 9150666003643397701648) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 9298276011418640646208) (lf 1990885) (lf 1990885)) (node (lf 68727329235005) (lf 134149546344456) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3293449) (lf 13556596756) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1116987276527599660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9297933724652820332584) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1004418175020449804) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 9003074047650059616292) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 116562057609251) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410819158163) (lf 954865387127128108) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 12819300408) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 151734483853330) (lf 3309923) (lf 127555697705016) (lf 151734483853330)) (node (lf 16376070308) (lf 7895963147455695224848) (lf 16376070308) (lf 16376070308)) (node (lf 139103322218715) (lf 981901279213862966) (lf 139103322218715) (lf 139103322218715)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 778273) (lf 981891930814890000) (lf 945857082321141816) (lf 778273)) (node (lf 35738221912093) (lf 7084324429206577840156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 9150666037728258162766) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606975724) (lf 882782497342128140) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 882795696314450053) (lf 3277077) (lf 129749620326420) (lf 882795696314450053)) (node (lf 57727112241189) (lf 1008901984982138926) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832722117) (lf 9150422822457658785832) (lf 14832722117) (lf 14832722117)) (node (lf 13429788191944845590572) (lf 127550328922132) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611021453) (lf 3522881) (lf 7453286337776762372134) (lf 11611021453)) (node (lf 130303739125925) (lf 123159530987616) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364932) (lf 1008922876307046444) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 14094426194) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 3375473) (lf 127556503011396) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 8043564121643404345360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1008922877246570554) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 1098993770618060882) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237135) (lf 116559172567068) (lf 945864778902454332) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 9150404801462079504412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1135043459767304312) (lf 16443547813) (lf 16443547813)) (node (lf 2105595) (lf 101164465455116) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 765702100633337892) (lf 13356032135)) (node (lf 128105521160359) (lf 1116999922186387510) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 981901278274338856) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1004411579561197604) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 3293515) (lf 11408998442) (lf 11745222791)) (node (lf 96218744414351) (lf 1008926176385433690) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 954863188238057518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 1004411580500721714) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361555) (lf 3375485) (lf 16375513168) (lf 10537361555)) (node (lf 16711622839) (lf 9298023783451228373008) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095008) (lf 963886881375436864) (lf 123709958095008) (lf 123709958095008)) (node (lf 16980599027) (lf 74770817384456) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813469) (lf 864783498371137576) (lf 9003074065242245660740) (lf 15100813469)) (node (lf 1613893) (lf 954876381169827868) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 860277697908342792) (lf 16577781927) (lf 16577781927)) (node (lf 8658067577) (lf 828739301277106188) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 945846087204503572) (lf 1335429)) (node (lf 10773348923200854310916) (lf 837764099630121004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 9396019212) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 3457327) (lf 882795691481989156) (lf 5033271307)) (node (lf 96218878664843) (lf 981890282822516800) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 954858790057263148) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 14966669354) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3490139) (lf 11946033202) (lf 3422724115)) (node (lf 133602945163411) (lf 7600761199080276983824) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 9298167915131978907694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 909835982755938374) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 783715955024183312) (lf 990889780731052082) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 6862945485923151052828) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1080980472626806862) (lf 1990887) (lf 1990887)) (node (lf 114852675792889672658288700) (lf 882780298319200264) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 15570108436) (lf 1409392645)) (node (lf 127005875314855) (lf 1135001672419401772) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 9150368779262130241576) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3440955) (lf 8707628905994274553894) (lf 24740957921293)) (node (lf 24741897609229) (lf 1008919577168183374) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 7600923344060025405484) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 778300) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237015) (lf 3211625) (lf 13288128572) (lf 1237015)) (node (lf 65424633258023) (lf 9150341744470226436112) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 1135023666544738358) (lf 16980353243) (lf 16980353243)) (node (lf 8121147509) (lf 115461539381328) (lf 8121147509) (lf 8121147509))) (node (node (lf 188431) (lf 1080971122617221136) (lf 8560280143281303289912) (lf 188431)) (node (lf 11658900734477227884572) (lf 8043555121041219354652) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693605) (lf 1080981572541087830) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609204256988) (lf 738667308729532428) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 1044942872669356052) (lf 4764803079)) (node (lf 31338833158153) (lf 1116988376039227438) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832722061) (lf 7896071247040891846696) (lf 14832722061) (lf 14832722061)) (node (lf 132507057873069) (lf 860280998322323492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611119757) (lf 3227973) (lf 91264834306086) (lf 11611119757)) (node (lf 129753983303844) (lf 136353669906467) (lf 129753983303844) (lf 129753983303844)) (node (lf 7986667603) (lf 8855401020266358947884) (lf 7986667603) (lf 7986667603)) (node (lf 16846315731) (lf 14967079004) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458889) (lf 3506545) (lf 120959567364166) (lf 12416458889)) (node (lf 66524816023607) (lf 9297942718657935556624) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 8043744288718243676218) (lf 778331) (lf 778331)) (node (lf 1153058410315284712) (lf 1099008066416705644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1826959) (lf 1008895937198424092) (lf 115454224498748) (lf 1826959)) (node (lf 1153027620231119008) (lf 8264979100320919928860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 9298140915524447191126) (lf 7047274567) (lf 7047274567)) (node (lf 2105535) (lf 111060070252556) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541129293829) (lf 3227943) (lf 11006345252) (lf 22541129293829)) (node (lf 128104447385737) (lf 927843788759089210) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 1135023665605214248) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004418176631062564) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3539279) (lf 115460130095146) (lf 1187857)) (node (lf 1071961176664260774) (lf 1135026963804553306) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 23086235734) (lf 954876382377787438) (lf 23086235734) (lf 23086235734)) (node (lf 16980549875) (lf 1062972119552196658) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 3473789) (lf 129757136912476) (lf 12550627475)) (node (lf 1515689) (lf 9298086833846011674640) (lf 1515689) (lf 1515689)) (node (lf 843877) (lf 1117009268706312256) (lf 843877) (lf 843877)) (node (lf 16846315739) (lf 7231862342004387381256) (lf 16846315739) (lf 16846315739))) (node (node (lf 12953329809) (lf 963877533915988008) (lf 12953329809) (lf 12953329809)) (node (lf 1459221259480481796) (lf 8855364982673246896156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 860285394489851912) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034801) (lf 76971183144972) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 909820588183601172) (lf 1335431)) (node (lf 11611185285) (lf 927848737165393964) (lf 11611185285) (lf 11611185285)) (node (lf 15637995657) (lf 7084324435803647606824) (lf 15637995657) (lf 15637995657)) (node (lf 9150666052579048063144) (lf 1004403881369075724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3227955) (lf 1062939679261163556) (lf 10403029131)) (node (lf 129204227498123) (lf 1008911876090257472) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728595) (lf 6863008545114027376684) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 882810541734133802) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12013723795) (lf 3408225) (lf 129754318340146) (lf 12013723795)) (node (lf 16443187379) (lf 9297861653864642740240) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956382669815962) (lf 7084387493895012302902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 87971467575436) (lf 837759150552727568) (lf 891813885987225656) (lf 87971467575436)) (node (lf 1126004372998013082) (lf 7895963154052764991516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 8265105228598277226574) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 882780299124572168) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 909824986230177812) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 878307492130979886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772377291) (lf 7600878305864728363048) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 122606955347988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605194) (lf 3178813) (lf 107763280150566) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 1080977173353726030) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 8855301941074556616748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255348851) (lf 14966882372) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838921751) (lf 3342697) (lf 14764703804) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7600833256674315042832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218709) (lf 954868686601584698) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131113) (lf 122610311200848) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319063) (lf 756694358065217564) (lf 891820483057057852) (lf 1319063)) (node (lf 516143) (lf 9297933718055750565916) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1080983771564343386) (lf 15906709733) (lf 15906709733)) (node (lf 1007735) (lf 7748371178268217606156) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 129749620490260) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 864791194952532022) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906414733) (lf 9298023796645367906344) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091621) (lf 12819136548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3162439) (lf 7748542329347709157414) (lf 5301739535)) (node (lf 129753983254668) (lf 981902379597906006) (lf 129753983254668) (lf 129753983254668)) (node (lf 65426781003799) (lf 9150566939844758159404) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867123) (lf 15839256684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12349259912) (lf 3277173) (lf 13556645962) (lf 12349259912)) (node (lf 1405189058262908968) (lf 9150422809263519252496) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 9298239979323086733370) (lf 1827035) (lf 1827035)) (node (lf 1153058410315186360) (lf 6567671468958578475016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4362346525) (lf 1116982328255512604) (lf 134148203872316) (lf 4362346525)) (node (lf 565315) (lf 7600923335263932383260) (lf 565315) (lf 565315)) (node (lf 108203214782563847118569510) (lf 8855446081551400173658) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2056383) (lf 127552744914956) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1188972292932182022) (lf 3457321) (lf 11006509092) (lf 1188972292932182022)) (node (lf 1044928033423917192) (lf 981886984287633466) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 9150548923247225389096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 1062939679261450276) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3162451) (lf 134151828045866) (lf 10035172900632860393480)) (node (lf 1466419) (lf 1117015865977405536) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 981901278676992046) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980582645) (lf 107764957872188) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 3383707) (lf 134156257230956) (lf 14698373275)) (node (lf 136902151184553) (lf 1080980468466057232) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 8855401031261475225664) (lf 876647) (lf 876647)) (node (lf 16846119099) (lf 97865662087176) (lf 16846119099) (lf 16846119099))) (node (node (lf 319523) (lf 1008898681950724136) (lf 319523) (lf 319523)) (node (lf 1613957) (lf 1008922875233304604) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 1004411577682149384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969217) (lf 1062926485121630220) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p38142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5249925341840a0114986933f8b16088a99ec2050bce4aec008824490bb234442e533b8eea0e6a99cc2a307354cde34186810b4d4cd61e28147069125964b38964a667179c30f48878ba2221a998c7d10fb21eb2997c3df007e04c449583f689771b6c25d532d87da0f9c266532ba6062fac5ed83a317794ca60b880c5033d4c9e40286670f5d4c962b0872b082613ba991c56110ee4c3439584eea64307d40ae44bb824e12ea98fc3eb0c7a169a981d30319820e94659531d80920b4c111531b8aba07d44038570873b0f0c1ce5319897a12e40a684eea62f07d42b85315a60a4c4e0f481c703454c46984930ca61f05ec1cf530d80c60912985c55f0ac212e2984c5ef0bd61faa983c29507350c1e1018306a60b07a40ac530387520ebc6a24d539806354c1d28d76a6030b1c7da52ff8eea0e7297ec3ed09754bee49e882f923620ba97cc2070bce09021ebc3c103e60f5a91bc0dd077a19e43fe8499252e1a9c448d2371121209e06e82ec8bb7176c36283370b1208bc4138930873f0f0c1cf52f787861dd41cf52f58c7a02b415742fb878e0bea979c3c103da0f52978cfc51fa20af47f052ef8b5e180a976c2f725d71a3c34585a6a5d3135427c52e7840202541494575902215d21fcc2bf07f14b963ec87cf0ebd4b8e3f88796a5c30524276482587c618ac412888087eb00ec1fa52df837a071c0ad52dd87861b34368839a9103080404c829287f316d431483df0402025401d829311020fe246dc91b11b54b6e0de81c702c14b6608c803d249a484e924813090a3246c428492b91ba214e4618852910f013411148838b2a165c3c048778be2484a421c7df0fb608f417e41a9878220540d44719902a15ca09cc49903ca1ff42aa8679077e03741c2891d124225fc4aa885f112225f4421895325ae0bb408081030d4a1a9c14385d900aa025401786290b560a4c44388831236258c411892b10ee003c2c4822f02721c640dd87cd02ca1d8c1cf52d78cf20efc06e82eaa5ab039c08552d390120f621e8c7f30772079c1d883d0a5a31fd41e752cf8aaa1ff424c8568a59b07dc1ec52cb87be0fd62da83f4a4db025493652318b6648c2964d23510d14b1e0878848a58b1dbc40187eaa5870fa42b185610831227640a92c28eab1d343aa87ea821f25ac44e4109821e070408452c38aba07ec2ba52c1a58216ec2db91eea583428c2d990a482c741e412690be82bf057c0df8162a57f049c25f433d877a0cf295ec82b11a94aee2e28222a51b0ee494652b9806a0fd2034c3e900d203cc20c52b78682484a18bc02b24320c5c1a652b58b8a4ace16692b18092088a957c3b90ffa4a3c94b92ad918a4aae4bf8890a55340341269018a54f247c42cc97310b14a960f992a3829205823b7c7710ede169a950d07f218a09347c34223840a088a94fc2070485484e1039212a14f093485343db87820f6a94ec5c10ea6187a94dc7730a761eca94cc6790d4d4a5e33c822705d912362b180f309194a563bb84ad0a354a4e2aa81e7251a15a4948c8cd12472494491528f877a0d54946c1e707a54a2e3b6816d07214a261e1877d0d021faa943c55f07861dfc3f552858c1a1d5a0d4c1fb07b5069e0d381bd035149a62c492690c9d4a0e08b8132a50316c410a527f8bba0174205527d8152166c2cc8595056205dc015527b842601ec93cc86b105725b441552778d0e1ad293ac2c3042d49ce03784288ec31dd43f5475d8ec21f443ae5271900a1eb2937c94510d949b601780fd017949ae2c49269928225ac49452678f161baa92bc1fd0072495a932c69d24c7189c325526183fa0ad410b525f8c520afc325525d83d2057292dc3f50c9e496646b894592c62512929c78d0dd522069298880904320844af86eaa4af0b1410b52558e5e054c1a648e991d2494e4b588d2a4a316e401f83f8a49f0464099524d8b76085a925c72f02a613b2924c86f109f253442752478376244c4b98860a48b1d243a787eaa4871a1435a5241838206fc17d87e1069d1ae634382fa8ca3028406c464d8aba15d21a1c5e704de0d0c03582448af319442bc864c8d671acc3e986b8a47f189c327523d8efa0e6a91dc5a70d261b343f55239913a25ac4ad448d8d221232914c3c705f11ede2b1869109211ed63da87cf0f6d001e0038003245121e62b1848c904f209c43c5227a44e220291bc97f129d237e4b588e89037206c46f523592d62202919c8e111d548c63c6864e9163209c458490190422402917c007000248b62eb8408926f180c40ec81d126d228641088a091c32074470522b8e7e3f8a914c6270869209621a8825110d489e4b5894091df1fc435342f5878e0bd2412c82511dd21d64b58874a44b227c911c963110548862ec8602a43f041490ec921243725544214151829a05440155219829e052c0155217828a050c01543d987820f6290ac0dd0205484e0378244a423157c21c848ca41f22cc4bf896ea41b0ee41e8520b9f8a0b1487e52099f6a421c903c2bf20d948165c08b7d09e62de2901c1bf038e0692900c1c103920692109c1fd042547fe3eb87cf05360e7a8fec7d70f9e05cc1ce51fba2861a748a04f5ba23e1a7488e43f387be0fca7accf5b1eb200bc0198fa89eb33d6c7b580391eb13d6e0188037007a3d6a8fcc2c7057a3f128fbc2bd058641b28fac1e7079d) (ReplayFast.packedGroup 6 0x4ce29e5c5430ae54ce699c80fea79305d428e53c782d2149c9e2c7650a194f0e06f86770206096c35353c1887214729dfc5b7058a495c9ded26f0c9d4a9e0f092a6a77707a40d053ab819a07ac9d553b9887212329bec1ef26f94ede21c93b582fe1dfc28e53b3881a123c354c7e109dd1a8e35487bb0d454ec60f08568a75f077c9d6c7ff24194eae074810aa753211446653a7900248329d2c66b0e0e1eb2953d28d254e06529d1c66524854e86400920d25234a442b4539f81d24dda9cec9530d4d4e6e9ae83f0a7334d743764959919e25629cbc1f90ae54e562b493939246255a9c8c68724514e3e3489228a71b19fc176538b82064e269b086a6a70f073c0b053858f32253448f5383a51a4874081538184aa42129bfc1f50c994df62a2857290bf236c42f43f9a26243b489283f91f9d4dee0f683daa6f3017c03081d8801f003c42f53718b7e187a90fc499243e4a329b4c1bb12594d9608086a526c3211c4ac53418d0a123a99cc1b303294c8e2dc93608b1324cc2c453198b7e4cca988c0c700554c1e34286aea603103427752ed81be040a96cd0790b724222968c03f26c14ae634382f6a52722f4493528f8f2e16cc3cc4139878604e2942c3ed26310c5e1e28316a4b70f7c92d42f9840e0be2941c20726e1090e1038242a503081c9b445db83fe176a936c3c725d9499e1039310a4c3081c991524d806204c2920c5b324cd48b61dc9292a3eb0f0c9b245718aba15c24c4c3c72671209604c8824930f0b0c9804827877e209a4c2c3c7260d1c662ae871893070ee4968498183fa4b624bfc3df257125f615f926c92e7204c35a4971838649024b6c3e1245925ae01e924c92cf16ec930496383fa4a024afc801251d255601f9282924b1c84942430584060c12107c1fd041d0f4e1dc83d285d70efc175429384020a4a148c2010521246e0f192148ad315542b4440787c2101a205c3e108150cfe1de833e845f07fc117422d83fe08b2176c3bf05d90b9e1df82e6886b0f8c21a42e9877e0ba210ac1fd042908460fe8210842f07f410b430984060c2248bc3b923e90f3e1dc83ce879b0ee41e643cb87720f2a468c03f07e50fc61ef83f089470f94251440987c21022250c3e5094114262ab85088a1b155c286447b8ab611ea283c5570a0d20ce4688832919f234446748bd91a222f244dc8d11135211e4688846837724940dd485b924a216a47ac92511e9230e4928916908b24944224873918621ca41fc8c3107d20c64618830914b230c452400f9236003a487c91b121d20f648d883c9207246c481495392aa254a479c95511e5225e4aa8896911b2554446487f92aa21fa2efc9670bbd24164b38904813725cc04d494d92e625c2489c973122522d64b988b4911725cc445486792fe219a411c97f104524464bf891091e325fc47848b392fe22ca499c94d12bd24364a6890c9183253446048fb92c623ea476c96311d920e64b18838921325b448448f992da23e2456c96d115921964b58864903325ac40c48ff92d623fa3e6c9850f9924c64c487cc925f26043e6492d930e1f32494c9830f99219e4be87cc8bbf24cc2ef4589925a1622432c9290b11218e498858890bf24bc2c441bb90ca06ea42ac863037520ce43381ba9047217c0dd414190aa050204dc8330135003e411800e903f207c00748199032003a93ac1fd0b6649d21c8c3bb07210e4e1dd83928a17155c28544e38ab2138a23cc55b08f111fe2ad847e88fb156c23e443387c610ca21bc3e3086d12961f284a4a67b09a49a0533b84d64cf298fc3c3267515d62ae8574a61b081c98652e18ac24b8297fc209263d4b3e1e192fea56f17c495b528d83ca4b3a440c8012519210e315888081df03bc42152bf8db64afa928c3df24a1495e2db9256a5170eec945527f87c249fa94ac55f25291ae61e386b8a47b0f0c91e42f7878e0bda17ec3c705f912462b184908553082415442ad84120ab2155c2090555145e2af8516889b0fac226448b8ac6122a244c5630911123e2b1848e86970f141a5434f878a0d3a1a8c3c506a112e61f684b887430f0c1d0439b87860e6a1ccc3c30731091610382448483081c1204247840e091a157c209055d12fe1f684be847f081c11f44f18ac213c2277c56109dd13b62b084ec86930f141a4434d878a0d3218dc20b06350ac610482b088330fa420c44bd87da12f2274c56109d113ae2b084ea87ab0f041ea53778d0a484228fc55f0a3d146e2af851a8a33157c28c451d8abe14722b7c55d0add15b62ae856c8ae715742b9534f87d24d3a9a5c36f26954c762e5931ca6170fb498552f584124bd29bac1ed25a5492e2b0924aa4ab0f1492a4343840e0d0a98bc55d0a7a4c5a9b9c6870d6d0be611f82450bd60be29b8c877048a179c214486190c206ea121c58b0b8a49cc121536f807e0fda9b6c13326d724ac1fb487d92ce21f29b4c1492646056a453c967114d4d9e34386b0a6cb0a541cc536382e6067a9b0c6e926bf0fdc9aec8db12c14d6e08b932e90f74aac43d535983da0f629abc1f307b14d564288960a6a707d40b053518ca6197c2d3527380c649ca9a7c06f0be210629a6c0ef01d600aa1fbc3df07ed00862cc8021253d4d2e1e28725028e0d322b8c53f0ae14d2681a913f268f062c7ee51ff82f647fa9a2d3370d5d12ee1f684baa687)) (q (ReplayFast.packedGroup 6 0x554e01e813124920852aa8c09102c1553e364811d0945553636186e8aa97107c277554986f60572aa3c3c5078e5516031823eaa8719e4352554187761d9c43354bb83820724a5d553f8ffe4fc60f193f0aa7b233c498553b80820fc4a02d405042554e6104820705ed1b6625b84f08dab1b6436a55378ece1e62a4cc02b269a5262107c03d041d54d64089396aa671f4c3265531838221e2a51c5f5294610a2a97c64108cd514e0729452aa5b05240ad552b8fa21f8435840a7814e027423341eb819a07ac0d2552983e60f52a93c07d2a4b49e410a552380aa00d403e9521a57a0fcaa8fc4050bea109aa8ec17f0efe146aa8dc8030dfa1d6aa8cc80d0eb5545e0fa93cb900e4f2a9d4d3a907a554560b3876707211c660fd8718aa271fcc2918568aa2307e4326546d83ca1254a3655058e3a04fc19f437f86fe5412a14c3b5051250a2a87c529032922de45388b6aa1b1b74196550b8a5231daa84c2572109541e1ba9505901e0f6a9f2c3ad27c9540e843825922f554067c0912f04b641d2a7fd21900560c341a654fd86220e72a7dc5271b9153e638b833ea37b3f3c1629074a37346f48dc874323e546f639f874523793386a7c8ce10a4a2efaa7cc5230a522edaa7bc15309e153d60b7819e824b049409081d8a9e7129c27454f183de15042b754ef878605cc0ec547781e21a14a3b54ed82ea53ae21f851ca9d3366424a8b809b5f07a40a2815a971f02441bb92a2971703340844b7596ea379c5c784951b5d2dd65ba8499092e36aa5bacb8b09262dd2a73c69101e6123aa6bd4d719d1539615b8e5ea9c741dc7e882b721dd09fe20e841b04fd52be09f94aea7c30e8c14493e0a9c30e8ca2b54df8726536c90653a783ce0a241d1876d02da4e9ca6ec39329b722d446354d981422232a6bcce509322d22a46d48d07ed223631982ac911319e41d182890596222444692ab11960bac0d693aca9ab079c9d353db8eda4f6a3ddc28907460b2c444888d2556232c17587bb2419534e10c82dea9a305cc96754cf83c64b5c3ff92ab118a0f4aa66c0df03ba1254a65d433243b487408054c9852a0e7aa34c7fd03ca51a2454c13f0e3a06ec454833ca8c3518408054c780860362a62c4a709d9530e02a822ea98312bc26554138d22504aa5fc2f5039e0d420d8c1b1072552f63b2879891e723cc49054bb81ae067aa5cc15309dd52de0a484eea96b0a1c9c753d18fe64f42a59d34d05f552c61f683eb0a31504e07982faa62305cc0d141458a96071c0a281432776504c98854af8e3a0cf2a56c91d0ad152ae220817d0a3952a629e856ea94310e4a5054a7906623daa52c13f0e3a4da2a51c073020552863e787d3293f1474a4ec1c910f14f8e9f18194a76f14c49db53e582ce1d9c9f28194a93716bc1fb5499852e48a2a4bc149260152561dd88b310460e4409b82ff0699524e0e4851ca9230244952416b82d60e429c7c0f3271d523e46e83f6a91b180ca45c81d11a950960f79424a9131df414e839ea8a30f0ca285487875e51c29e0c7732781521646181690eca06ec26c850aa907104424554819f3a436c126909ea8ff21640ca547da5f221dc215547b828e05729d0c1e7274151e60bf839ca8ef10442475475881a108aa39c913123d51c6906819528df216c466546d81be0402a35d40507ed51a633b80df26c9519e402866724ed519622d916ca85750bc14a83d9037a0704a1554638fb64fb2966c81325994b4e0b392d2a84f05bc0b8802aa5a70eb4a1341f783ee4b4aa30d21b10a9517e0b992f6a89319e406e88f711e2211c44d894f25ae5124080545d8fa21f643d9545b907e252aa2cc7f5074e4fc2a2bc28921dd515639387eaa8a719fc23d54518ef20e7436ac6d50fd5513e0f6944d90260f62a25c67f05d5512615f86a4a88f180ca22c81d10d5510e3e982faa8831df41cf543f894e146c3ec84eca87b0a1c32082daa877037433c9364a873059c1d28194a86f0ecc3fa920c8cfb0eb433e543581ba0402a19c5290fe615a2a18c80926ad50be14a87cf0fa60e7c0e493eca85b24844a9921b123a4aac06e86792532209c12a8102a8574fb43ed839ea853059ca13c767072550964088572a84718cc155537d90224df2a10c7f52839507e40986b6a83b48343cc941b929a231a9d1c805274550669bb843901e203b428c84af0055151e4038546a82f20549fe48378182180c40e8836a82b05d49e0541381a606829c2c7fd270a4a32a08c42f08f5503e4038543272d503617a82fb0d160abaa05d07f281316f4a03c04107e20854a02c87311b9500e9558840a8030a6431f53f98a524fe29ffc77f0a3d4ff60f993fb86fa0f6a9fcc1e1093202dc94692a7124206cc90d81008e3719a4359467d8ece059c1dd85290fe607842aa891d123e22cc42c894d07260e440c981950f321e5c94780950c521b0c08b864b128248d4087886505220c1c38d867d10cd4fde24c93a0a7eb051c1a653f381ba4fc690693a902014fbe3bc817706320e829f5c67927d54fb614a9228a7d74ebc4ac86a4a7d3244442b53e78c361aca9f2c79927c721744bd53e182da1db41c953df87f610929eec3fb09914f6e0b6850ca7b30a1c16c53d78382073c0ad53d5828e0d3a9e9c063253d4f469c28568a79f179c94f53cda75248322a3c1ef0a8e15ca99cc84510b6) (q (ReplayFast.packedGroup 6 0x21b44358945103a48bc9128f291e76189c91f88650f161aec3648f451e6e131427784b8a45f37e4ac78ea39d0e56347058ea31d81382eae681071d0e092412d8e0a9d4757347518f091bda041c2d8821310d6207476492258bae3d5634e86009d473b7c70a8df908a2116c7848ded020e57342d88e87078a0f1c751954700c6092412382130b2a21a443888df107a3d5474a95611c9a3cc604a8e872b1a3b047988ec49eab37e422d8f091bda0f0c1e382b10126030476981911d693a8e7848ded020e57342d883c3078e37d412d959d042621c441e95ad017a3a8c04995ba9c47041cae685b11d0e5634acd8e229d473c246f681072b9a16c4743958d1c223a846f98ea300ae096c07e927a9e1338746fc4f0580f64bec3004e1d87de041c7438f551c3a3c226fccdf91e0a38547aace870566561408382b71d293c166f681072b9a16c410b8ded020e57342d88ea790e2236c1fb8eba9bf337e475d4e01ab9a3a1cac68f050bae041c2d8825b00ae084c434887110d6206c417881d081201ec30084971e1537e67008ded020e57342d88ea704b650146fc4ea79c0237b408395cd0b623a1c70382130492382eaa38df49c0f041cae685b128d538066f68e871d763804aa38249020e57342d8955c9c0337b475d8e870566561408395cd0b6256341fb88d311be3a9c6fe8df30572382c22c8e011c0e0264798c62b08e210d2753c8dd10e637b408395cd04b6258a6f6c107008200e46f68f091d4e3aea784ce87056656140838e1105725712753c10700823a1c70ec45f08a656a4ae24ded820e00cc01c80412b9a16c47438ded1c4e239c439821104920964aa38e1d08be37ea713ce872b9a041c01995ab00720104000958d1c4e3c1471084591e123a9c7854e279d0e573408380332b5600e4000958d08be11447118e2b1d4e389a6f6ce872b9a041c01995ab007201042d880072a8e0924108886b103a3854ae795d0800f041c019803900825734743958d1bf637b46fe8e0b08a6381c0038e009c3b37b4ad88e1c9d4f11c42044df9820e00cc1fb41079d0e572c0838df91d4d3c861c392249bf33c84adf8e872b1a57346fc8453084d37e6743958d1d8a3b046fc81071d92001e2388007246648ba790d5cb1d0d37e60838e5f1bf23a1cadc8ea79bea00bc70a4df9800656fc743958d1bf2114c22f8f411e623d547908471245e238c47684350c563a9c16695849bf33a1cadc95c6820f57246fc81072ba33aecac7c45f1dbd041e6fc810704925724adf8e872b1a397cadc8ed91d823aec6fa845300ae57447648ec5126a11c4ac74df9820e56fc6fc8e5f1db2574c76f55d79c22568c71355d39d0e56e412495d3127a20bcaea8df51c2a015cace807aabab3a1cac68ec0aba73a1c124958d1d8257462eb95cf8b56180434e8ec8ab37175c3004df9820e5724adf8e5f1bf23b6299fc4710c5620d446f84349bf33aec2288e872b7209246fc8e151d0e56346fa959d00f620a440d8ec11d923b14238896c9bf33a1cadc958d1bea015c7604107ab92041c72f41a5a46610d2083c10707860f1c74383c50482165411f801b05623a52083d5cd2b9e3a1c99f82b3078e0f141e182410b2a08fc00d82b12b36551cac681d50386041c16d81a51bfa37ec6fb8df908a257420d2c3c30386072c75d8eab1d6a385422d8387034a3b4cace81911625573e743933f2b3656fc3f487d705a61ac4ae755d1870e381c70084711049573e7558ebb08ba1f5c3ef87b307863b2476f8eb51da61a741c387911abd5736adf8ed8ab933a1cae495cbab72397aae4ce8707de571eadf958d084d571674382b32b0a3aec76f8e9508be0adc70a5279a4f2083aae1c11902615706417807cab7f0f1474383c725f209bc0e881c304e20582ac1c7912b0556f62ce82b09e9f04641e183c52ade0c6c3688f4ea57b4af41fb55bb8c660ac299fc3c5078e08fc00883c5078e4cfc120558587860f141e382ab2b0a0aa2adcc2692a8d56de1aa8d34ab6b171c3d5870eab6700f412b9526ab6309b4aa3559b87860f141e3823f04820074acd55af81420ac2ad6c095017956aeac683c5078e17542eb824700c637f2ad4c7df07861fa41e283c70566569c2ca863f048e006c15455a787860f1c15982b905563a52ad2c87111b625faad1c3c3078e568631e80ad05615116a228600a88f16c412c9446ab3f18ac21a4e4d9e760634726559d81fa3b22acdc5970635566608b89012b234d5492649018b5a5642205c40b0b02128a472c90111c9565e2d89447a88e258aacad2790425564e2ad80e50375555e08b9556ab231b0cabb558f903625b2ac6c3c5078e562e2f8806f048d562601e9556ab0f18643ab55858b2a006c12355838b6e085c937923eab0321a4438886d11be20f44a28435017a125c325557f8b7a0104aba546fa8de064aabec5d7080d55ee34e864aaaf302643158436aaef1cfc3745575a8d6085aab9c19f08ba068aab8c6cf0e1d55be1e183c52adb049c36d831aa7b302c49ec5225800600141499225061155ae33c82e9113624c242ac89710a955661e183c72ab155a61e183c72845559636181172aca0c1c451956790a204c2ab2c3592ac704c49aa86e8aac30254060555f907221b2aaed46b12c5556e46d83f6aab302841545557826249244b1555580ae102a140c0910501) (ReplayFast.packedGroup 6 0x3cce79984ff1e99378e6f18c149c5704743648e2aabdb130ca9355eb87f6132aaf4c85d12611b8e3c586e286830d0411f4de39bc614946f455db8582576aaf3c4712ba1575eaeb88d4abcb107473755e383063c663c18550842716c41094e558c660aba725c5d90bae39549a78e6e9c7b15842b185d90bae38f49a78e4a9c13382420e8f1e9c0b381420e8f18a94f0fec6dc4e8ba94e11ea281c5610ac617642eb8e8b269e3c1a280c5030a024da2af0c24f12c5577e2798db29d2715842b18e93269e3c9aa47c03b018220fca4755dd8c6619caaedc5b10072085aaecc25912c5575e40e85feabab566c1f9492992ca24a2ae9c4d50ace36d2ae8c05d0bba102240fc81f2b9f23b478755cd8d861baa961c0652585572e088932eab931314a9355c790422362ae2c0c11076213c09a55bf8b3a12faaddc5b5265d56e62ae855f180a370c2928dc8a4b716d492d55b18abe158cad5c0ad0c7a1132071c01b01b1038607080e3103156a62b0855f257d569e9aa86eaab4b16e499755a382323bee4688efb11b95676072944a98f3024463c559b925604b2ac7c90911a956363f387d50d6156163ff867703c6125c9ced39d07a556063fe8499251a4e4c35355778ffe0f329ced39d119555d6a0d8796aabb565404055278d9e4c2a70dce2f1c364afe1f692bea9ef0cc4183548b8fe61e72a38cc0528d7148c5fe54598efe05fc1cf541d8fea1d94a0e54078b6a2602a02c1f307020f6a9dec207040a09f29afc80b0ebd1d864028760a6070db41a752c7822e1b0c09892c706111806a458600a5cf1d141298602a4f720349cb526f8b5a55da929c385055d08b602e822ca467179c77f522f858a25aa7a7c58309493d1604b86272b013d060998f3b909e20ea481c8ff1091228e48188a29e6f0b0410b4f318e7e13d2794c7730a2d3c6e07e80c29e2b025c05e4f1382ea147a787c0970c4e10d2785cded03162584428924e9e1318a415f92e69dff0d041224efb90a604c2760d21324ad3a9e3ec87d11d471c243d74ea18e5e53da74fc41900ca10b2450c29b02f60e62114c11d061208a410b4885807a0e1c08b8293110a48d44508869061215ec10b4e8782b609e40ae4e7d900215a2114c10f10d1003e0ff82290456003a73dd4371ce3208c4624e6da77a0852734c1df28e1393643982169c4304747104e338b7a010410b4e218d921292708ceb51cbe393471080410b7a55d415982b505863844ab48e329c9b397c7268eba9caf00341844e4d808216f4726887111b639462de804107ed393610b82b3056a556474a4e478c52193a4b4c8cf12d1356e6ad8d5d0a4a2f7271cc933128d38ae18488a510c5389e3fd83d2996b0ecc65a4e238c820b5a70ed35f0dd538362c68e0b8b3a1c3a6fbc1e328b1259e2c083068dd3259c3748e5e8fbf37dc4a4864e8dd3382c37487df2ade3aec7208ecf1d6a37b46fb89609c170c8477246e986423b9475d86e91dbd381e16695588dd31f7c3748e149c031d0499546e9aade0c743744dfb807e0464098884f11b24942374ceaf1d6a0b4c98e86dd07861f5c3f283c11c823b3c01f86c1023237bc13b87591db21d0498186e926aa04ca6f7c1d1038605623efc7df0b723aea3efc96707860f146fd8ee50da20c6c19081111c7200fc2d785b50afa001c0ff83211cf6383473e87df1cae04c442484591ce2026440c805500ba37bc20f8e6c9bf739a41908f1292cf001c4b385bd0b7616dc7108f131e1e0c7c3ef8efb1dfe391c74f824b007a37ec15a9213041d259e75d8e1512ce39024bec6290c95259e4b3940712fa001a4c0c3f724b2192a4b3c31f1dca0104ab78ecf0232260409882b3109e55644378e9512ce3ad26fec055049a549a6fdc1111e9d37de46d92509be718a432783ad108537b6360925292fb092c757493f8e821ba23efc3c3078e18ccad740079c16001a083c09709fe10da003c007020e1f7c49f80412b8924fe3ef8e1d020e57342d88ea712c51f7e00381072b9a16c43ef893f1e8208444348871103620f446d8e2712fa0fdc785497d88be116c7158e4d2ac124fe00381072b9a16c449f803d1ca2389c6f988e6927f573400387df020e16c4109886910e2237c46d83f71d763b7c22f84511e6238523efc1072b9a16c4743958d0fbe00cc109886910e221ac40d882f103a3b2476085d700ae180403d849708111f7e49f87df1d0e0f0c1e283c70b2a1674123801d00c60c6c6fb493f8fbe3aac7438df507860f141e380631d2a091c158859700460c6a003c1072b9a16c4743958d078a0f1c7058ded2b46001c03182470b2a569c764897d0c523a84912893f1be721cc108497dab9a1a7408385b11d45001e7058ded085e041c6f98007058a0ae4aeb40078c82382c6f68df3000e568c08395cd0b623a1cac6821310d6207476492251bfa21ac40e8871107a041cae685b11d0e563434e92251c4625f47504df38c82001cad181072b9a16c42298dfb05723aec6f995a512c537ee3208007020e57342d882131c0e38046fd4ded820e57342d88e872b1a37b478d8f150d3a189c75182b3057256147504ea3842237e6937864a9bdb041cae685b11d92489449f88730422190408395a91d0d1f7e08395cd0b6207f4743958d03a21f7c0e587e51bda37e47848ea308a6117428e95d507c2175c705821310d2)))) (q (q (ReplayFast.packedGroup 6 0x1d7ab56ca2f1462169a515ca291456169ab55c30f06995aa618793f481cf082410380e6ad4f054427756a589524b82b51c4a909d15a86254924aad3f07d42ba569d81ea0762b4dc1e116295a6629b851cad2f17242165695811e0422b3ec4ef2cfa13a2b49c0a505595a4628f81c709e15a3e1d98bb8ad17184cb45568d8a764f22b45c6610d655a261859254ad0f054c1a856858fa61f843ab4b3f8932124c59f5683929a522ab40c52d0ad959fe0de851aacfb053425e567b84620d9413e56798976147ab3bc1c706a159d628e851702f24bf2948c8012522245ab39c5d72b2d5576019955cace31e14433566f82fe05dc25e566d82a60d3ab35c041042908b62ee822cacd3077cb33c3b31305599648988c6a777152c9dd552582d24f8ca5e407baa4a01ea0cccf531779065e0cb81ab033157a62aa95e92a1d598e08b924cacc34d3c03482f4acbf02b4233565d9b9635d41ab8d329a570d64695565b98b60d5c6224b2b966a2cacb2cc4931665595e0358244acab05fc1d0565380de4a7ab22c0eb2c8935a66b484951b09594629884a70991593e414807aac9b0d0c0ec40e38022038ab25c4530915592601a925a9eef00c47bb56478c52496a38cc53d0e31591605082f4ac87008c06c53038a921eb2061c231260502fe0618003017d217e42f925099931254664564182e60e72073c0e705e958fe1788692ac7b1b0c991563ba5ea119ab1ccc930762316ab1bc6c3022e0c22300c60107ed58d662f83b5173158ce099800d018158c608b8f02ac5f30bc5c983b3183d58b605482ac9d471f6c3e98ea29c5705bc09443e587ca38aaa46c5af291908a636482289d8300e4760561d8b5e4cbaa4cd539293122a62ac88a8a50b4c2c94243178b460c5aabdc7272c3924fe2d6893e8dc716cc3714f558b563d52785c5b31e153c6e0178f1aaaaf16acabd553b8b7a54eaaa3c03d2aad51a624b9468aa1f0784a874145837e05129f5c7ff27d54fce0f193f2848717441215267aa8e499ab05c5e12c15580e0f296029e671494799536f807a0852917c5af26dd1d861e1876083fb07f4917562b80760fda912c5ab244948fe2da923ea4cb16ac9325593877e564aa7dc52529f54e962a493a4a86b078ca1a53f9876a4fe29fbc1e527ed4a5e1df9296ac430afcb105629875e4eba981c14726051b6639386d8aa2b0eb4a8a54ed8a7253b2a1bc1df286d50ce0f09432a78314dc9e054158a7250524c4c77d13110fd61ef83f492d707f44b549179002245ab08c0452c21536616894d8ac4f06f40e4810aac4b5894b138a89074a278ab13c3a70766271ab12ca7315560eb44e456238b5e25fab10c095052318a4148561f8b720fdaa06d40d055158762d285a302a200ac20a84eeac3710f4076848aa9731cbca5c56198bc2178c3f553858a524e12b09c5352c25585e14a9458ac2b028404e922891e715a4479847cac27129cb07561184ee4aeab07c1750a3507be0f7856eac1b1ddc0ba84b30a72146ab05c62d0b7e169aa84c25d2a11582606f849508f137d6003824d1be9581e34485a6ac0b14b421c94a10ae606f40e0851d0fb621e2b01c0dd09324874946548783c22004a43522d900248b2ae4c0df092e19dc23e54718da21c3aa22c0a1055d50e63e987db0f59501640187569ea7203ca024f498e0a1d72799c1691e653cfe0f284952a253cce0f081949e5f077ca1c4ea99e6a56c47544f038d860c1a718d4712b9238f43f387d50ac617d47998e311e92131c227845b1e5a3d343578f3908e21a746cb4e318bea38f4a3884d50aba15842b18e31098e116c6c88db52b1a36dc2498ecc9c63390ca388f2f1e6615840e281cd1c62068479f818b1e053cce71e8f2f28e23ccc26a85210ac207140e68f5303423cfa7a9c3fb09aa15742b096030a4a36d279fc3fb17f53cce2908f2f28e257242ae81c5039a38bc721818d0342511479c4f2fa8e2572471e845d08a61f9c3ea85610ac617d422f86af1e663cfc7a48f2f1ea656ce34e847109aa3682799c7e70faa17d4357855d0ac6581479983fb2c0e3cb4ad98f38ac0f158426a84ff1b6e1a747955605ac0a0fecb0156058fce1f542fa86af0aba157c7a68f390d3a159c6ef56038ac2157c26a8db2ac031354aa747c58a161f1441155ff80164cba636cc6d09e631c2afdc6cf097d51c671e84050bea108a73cd47117fd399e73c818f1ccd3d3e6cb8dc5092a2dfa083c4ff1e9e041aad9c5670d3a11c46d454458ace0fec5ff52d1852a4bda929c32302b93a4e12d85b12b12002cad94e3d9c7a3b0a746d445042938f62b18561269e3a226ffc55d0ac6371c04794e89be3043c101886506121884929457787f61332281c5d70bb237c47498dff0a0615dc7214dff8bae1764afb85d503a607140ad837706ce10749868e8c8aef1cfc2bb858125a137c62eb85d90aee15842af8df11bfe549c26286cf1c7a140cae584bea9ef20ac4254e4b807a04c26f8d5fb2bee175c2ec85770b021754191831f1c9638f401e811902622124427810f10de085412d8df1083a3a3477794f72be957ee28195fb1c8557f646b89450c9157ee2bb95f982324cbaafbc1d3038a05726ffc5610ac63a449a78f1e9be315842b18dff269e37c2afac26d2619392e2b085631c9557ce05082acabe320c447355ef9d3e108a90fc1e5243d) (ReplayFast.packedGroup 6 0x42f2bdfd1fb22755ef61bd93d4a9bf1f6c3e786b48c231844303876e835b0e8c14487ff0cf25ef417581ad0366537abdec893255622d4462839303564eb2718ce311db95eee0fa97b9901a193209ac80b0d6d04be09a8005025d5ede2df85950c5e1d5430f5711874e2e5aa7ec18d032240a28dbc3e9236d34f605695a129fa00aa5efcbdf1a7a0eb46b64c479732317c1d68c46982b0e9c60a4d5d9aba5c42bdac2f12f215ece3fe87f31b195ec66ef8de90a4e303abd7cc8f0a4e2e8abd6c03107ed5eae2d7962a9bdb16cc6f64f0b806e3c2a987c29b261d58fe31b963ea15716f4855574f8c825d3ab85c7f72e155ea640493fcad571ca4b5556b98e525ae2a3cc77f28f15a8e39396a28ae307d42b857a7806a587aa88c80d2a215aa639496a8adbf1de4b6f568d8ee65a32b52c7272d4959b6397966caca717c4b2946d9829a1b62a76c77b29d9528e34e94a28a03155c28054858aae5212745c55b1d155e9608c95669be70af46f9556b877e55aaa0cd4b128315e8e864824b2109496612790baa36f17a42d350d1a4b20fc2834c25304b241a2848d0d1236e093c848577d8e861d148be520b808a5e1a904d2092efa482c15b8fe0af43093c865579f88ba0b7abcec26310fa23227e3c24f28113ece7e382c7057a0b0c7d94fc7a40e3edc15c8fc6a40f0b14903579b82aa0762bccd07f2afe452abcbd2ab252d5e5620694b8821b023c086579383165e32bc8c0632ecd5e3e0e3851aaf1b2f341138bc0a73316e401f9398af173f7c1278fc0af135dec8a057878b96088abc2d07f22d6093c862577ba0ee093c85e494b907e252c2bc4c4186ae310269dd77b06aa0d6c69d45eb8bd609029cac7fd272a1a92bc1cc3b074a2e52b1fc5eb2c7d5e067c0912f04aa42ea03dc5b100ae01eabbfcc1f185a0d5c60d577da4120ae490550e7a2f6429e7c6825b210d3b0608b8ec09f4b439c8538fa492b325649d6577b9b0e0d64694577998b2310c1ab8c8cac7b1cfcb1e495992b25d02acfc0992b3d5dde6588cbeaeeb32e45d983a5195d4e669cc83f6aee7082410282d6a15b16e48564ca186b60d64650577184ae3dea086c10d03e2056abb7d57f1f095db62dd917eaed716c48f950ab8b6a16bc85557698b6216dc2de91eaaecf17ac94f5765849e565a96cd2d90b7616f48a95761a7023e2cbb08f74a7035d949c09062aecb096c12690c8aec73e2c12c8f74aec3096c1278f7aaebf1b0437548e991d210d2baed14f2afe4212bacc7092eb15d6e3ed87d30f5e3a8cbacc6f7266d5d161d29744aeaf596c648575585e25bda03dc03300f55d4e01f9322ae331b6cb8c4f71807a3dc2ba8c5b704295d3e2da92c0a6071c2c9815749a0fe0b147ec51f7a3ee5d22ba6d08521f60ae48bd51f7a3ee43f415a9086ae9743bc15f9142a3f30aec8fc90fcae9343bc8a182b920ed5d1e3ed87d30f655d160b38e68996332c45dd83a317b15d0e3ff83d2ae831ffc3524e01a27645bc8b58e0122554e4e9c986a2ae7f254c350573d8ffe1a82b9dc6ff0eb55ce621c848aae6f1ffc350973592b24eb2658c3af074a32c2b6ad31f2daa4b3a214c3e907ce10a2b99c3e907ce10926aecd5d074e0ecc5eb4d5d9aba0e946095731824e1332b97c0b105a95cb63b281690a4e142ab95c29505ad5c6e347972b0dee5c6ab95c7db0fa61ebc75186f725d54a4ea19929325a535866b083a707662f6a6b0cc17074a35821bfd6a506fd5ca65ae8b6e850702441415727838e073c0579216ae271fa43f3863705625c4c05281d8ae4b024413d57038cd25c0ab91c2092e43081416a571d80ba08ba5aed71d162a0eb45ae520fa41e4b4ab8fd3250b4d5c761d383b316252f962918be4ae030244b80571b8c5a19b633685a6ae33049c25e56ef86165bbc1ce57178a7a118aacad59500f95c5629884bf09995afe3f096bf2c0d5a463ed87e12d215c4e0549708879f1fec1e7571197ce35041d68d889a970e946a5570f8bd21062b86c0e909155c2e3fc87fb1b095c2631b82b0ae0f130c25e57059b1a2fa41d68d429b072fb42928d82ad4f5ad4b53410d837e0432b75c6d12dd55c0e104820505b15c0610c837705095bfe6be95051a515bf633887aeade71fa43ed87e70fa65bcab7dc09f013a0762b7cc04b01b15bde31b82acadeb02a40ec56f3a612091ab78c1e906ee4c540d18089010605bc0b8802b040a082c19256ef838e0d32b76c3ed07ce1322b75d6b309995ba60e483a0adcf14c428b520fa41e54dab72c13706a15b8e0248650adc31f6c3e987af08c21ec2b6fc3132c8152fe1048207041652fa0a9c7e102a65b7c75083e925d6081c1058350adbf1a2c34787e107da5acc975820706a15b763e987e12b0d5b4e04896d2adb7117c35956a986ce5aa2b6cc16507415b5e2cb859d0d2551e61899478829f0d341a5814f253d58b61cd962d07395b560bd82acada70ddc0af410d839e04321f2c20307c95b461fd84d0ad9f103427456cd895a10e428b56cb8c5a19cab64c54b034d5b1e103820b06955b1631b95f2ad871f6c3e987aead83178430f56bf881a5a8ab03c68d2c0d5af6189839cad772eec1d98cea86ff5ad42d341fb83f60dfab5cc36504625ae2b58c3832d615ae6187834aad6f116c21656b587da0fa427456b384160fb436d85a6ad631f4c3f096af8c3a)) (q (ReplayFast.packedGroup 6 0x61346de4ac995c210342ab85550c9a613c6de8ae12d461934570984f0aae1554c1c949d15da2bbcb03848f039e10ec5645839b072111aa4ec64d0aaa155cc278aed15de2b84223949d30a6524c24486cf2c0d614e2068ae0a93b111c2e6949cb09f2b84b66c439081a4ffaa4ec5c708c53cc621c949e95c3613c32685550ab236d45708ae30aae374422398532d9a10e479884c508c6171cb03949d30a1614e2ab85550ab2374421c85570aaa15646e8840f27fd61463bb85a7088a1472c27c64d0ab215546da85570a623742326c56d0a7a19342ab85592c0a36ca326c64d037e07049d9584d89865b9ac24c43908c5583e36686cf2c1d356629084390a72119c60480b1309a0eb46ac817f1d7a12ecc24584da7c64b8ac25c17f30931dfc1ce4edb8d3a3b6ac23c723260160e62e685c1084560de1e989690e8d60ce3ec84e509055fe62e0870eadcf10347734e4f87d655f23e5c3eb0b8e60da250c40d2681111e223981b0f9614b4223449d8fa61f44bfc44178b2e166c20b93dc888f111c72787cb0ab2155424e84a1081a5b9c6da44a1893a393c2ac85551dce36d43e584472dcd12762238e4f0f9660cc2ac855507da12742508ae11b6a12b4b038489159b143c268449d87da393c3e598330ab21554206840f15c236d43bb84ad2c0e169c2228879039214c428e44479c9e1f2cc1985590aaa0f9c24e8acd081a10445708db5095e12b4200802b2c0e111c0768878959b0f9c2ac855509422b846da84af095a1004260960727fe123c2239838894312cc2538acd27b912762ac85551c9e1274250841b1dce0fec6da57f58fa612227a5c40d292e1f842444e4f8ab6155455c8ab7306615646cf87cb093a5fd46ca84a7080253cc20d84a19e961284727584582f200aac21c5590aaa156c9a18d9eafeb156c2aa87cb2fea3652c20c37b02bd60fe401983586f61d6abfac5550ab61564b288d9eadcf14c426456bf887e14dc32c8462a9e7129cb5194f309d61f6439581c702a2169c225851ead2310fcb7353ddac0e12242478445039e2b26c0a85a689070724241851e8f97156c2ab85590aaa1f2c5648dd11b4660d4773c4eb09d2073c3f0848e959315642ab8ac90f9636cc29e93dc95932b243e584ed037e15bc274853d081a5afa564c55b0aae1f443f0856d0c9a070456488790a7a364a564c7cb0fa219340df84eb07d215b43958727306614f42ab96bf159255f276ad3510d691f2e2ab85592d225fd43e595171bad1f2eb48889d0ab2155cbfa8d7b093a3b9c3e581af26fe20446e98db329e2301c1d98ed50f165cda76ac5592fea155cb488db30a7a3b52bfad6912fea1034c1f96be8ae3201c2b8583fad2260f60fa94a8afeb5fd4a5481bf09de1f4498b57f583ea19343e887d309de5fd4b5f583b8ab6155c2ac81bf03824c946ce982b881e1a3424756bf8ab6155c6c956918aaa155c576855b1b4615646e883ed306660d46de96bf091e073cc0a93010fc21c9c244957d8876169aa49c48909161f84278c1cf09e14ffe244848b0fb6524a798c5170a321f6ca4e4f179e8a495a75ec17f27fd385e2988acc9c075a4424447778eee1dec2d3490b8d0a21e247ec5e30e4e169a47dc8050d691276773849d0d3a156c2aa849b11fa243479844f58092036224ec49d1dce16b427a8ebc893b3b8422f84511dce156c2aa8f31120e242c40d88df11f655f424e8e17305603f478b841d1c0560e6078802ab06f18c42d358358ab6155c2ac85551ba210346d14f318ab21554798583387fa60cc75e44f58ab2155439f83f12b1e13d2c15c55b0aae60aac19c5a907e2236448685590aaa13dac18c0a3005512862ac855509ee1284c17c8ff120d60b604e80a310f155f62ad85592af960ae04b84328943155c2ac811909415c7e1f383fd2e3d60a6408856cb04f1b2418346058e8a1812404c80907ad609629483b327ed608e3fe8568a523079c9485821878a1c943f5581f8e221f8419f822505f56076a98856eb03707d42b758198fa6123ac0bd2c9042d605639584eeac9b593435c40eb803603ac12286b88da71b5c36987eab0271c9c3f586d709e160462f38244b01f1b3436587eab01b07741da80b703295b363bb96ccb017078c1d8920cb01318643575807901649dac02c39d02521dfc3bc84b8a71b03949c658038cfe089c41358018cce1aca38fc7210e3e169abffc219065d19b632d866ca6f718741bc821905090dd6407837526f55ff633b84970d495fce0f197f2aff7078c06f87ff0cee125c9c557f9881a5fde98097f5839e123abf9d3a902055fc639280c2afdf1a14bf6c8110d6d5fae30686150edd5fa640187aca5331034a7348918bfa1fdc06e929911224a5abf3c72309dd02061d98e6880ff0204000807eafcb20342b657a389de5a9c0639202a4b34964bd1825904a6418abf1c631089917b62f687eaafc354e4015934d00c60beabefc20705f957ee26895fb09955f760f1920cafb74ea40804215807a0854becd24902554f360f193cd01fd382e2e38e0b0ce55f5e1f583e70b3e16443398462afab1b3c25c4105a79a04120f7c54503dd5f4e2c585950ce554fe24b953ea4b344bc92c9074afa319c43da57cf83ba0ed405b9524af9b18bc33957cb8fb61f3c35857c98c12184c3b757c78e165f162a487b4af87035c0d357c1844e) (q (ReplayFast.packedGroup 6 0x3a7608e98269cff16c41084e658fc25e441a74e5988ca5f8c2364e178b6a16bc2dc91f29c0716bc8564ddd80720b1478b4dd98b2a163430f4dd588e21f0a6e9c5990b22187a6e8c59b0b26187a6d5c2092fbd36a692588769b4f52e4b29966c9b4b0f1c40886870fd5367e392834c9b3b0c341a44d7ba84e067a6b2c09102bd356601b818b0181355e37f983e9a93089c85d4d39a9fa3eac0c78fd098f30fc49ae893e98130b3cbc34c078402025440c4bf385665842564cf3b026123a63f387d50d6920562108edc8f8723a472847bdac564d74baf46f18dfa5012326c7950f821a82225c1bf07b5111e38086f10b4d105e1e3868f0fd506d699b86b6835f1b3c262870e81df1b3c97040818102227420b84470dba1f0c2ad8557035e1ef42ac80ef1b3a35940da85210896369c0fa97b91b4a15145f983b3079e0d4c241c1492641112e2a18080836b606c04040ef810203bc296856e81df07d4040cac90896107c96f855b0aaa105c24185591b3e2b24209844b029202042768ab7157223f42ab8da30eee2052040c5590aaa156c20b8d9f088e120c0778ac90826112c20d8bf5083e193455c8ab70aae368c36785a701025afc38740818ab215542ad84171b3e111c24180ef1592104c225841b17ea107c2ab8da315722adc3bb8553036a1ef43a992a52546359c0e192450c6a18b4b5f846308ce36b429080b1010119362ad85570aaa368c55c8ab70eee15646cf87c3035e1ef425386dd02924b843918dab25be146c290853302b6057c6d681f306a619346b34815887e147a225c815088e1bcc2ac85550ab6105c6cf85571b46205439192e1096a2adc564841309062ae42d38777082a03bc5fa84470dba1f0c3de8c073082022c015844b0a3a148437f837b1b5a1d7c4078d67286e0eccaba4c0795c2022c96f4815959215642aa855b082e367c20a8ab9156e155c6d18815037a2b84045952c902b156c2aa8417102a120c2ab8da315722adc2ac8d9f1592104c3bb8447180e146c29b870f0d964b82603c55b0aaa105c24185571b462ae455b85591b3e2b242098777088e1b3c2d394eb088e205424186cf0e1e15542ad84170aae14dc6d148158906105c2ad85570aaa368c55c8ab70ab2367c56484130eee105422384a7102a131c200851b15c305f4c2248158ab215542ad84171b3e155c6d184a710292b7602198309593155420b855b0ab2367c2238ac90d9e1b2c2744ac98aaa105c2ad848315722adc2ac8d9f0aae368c2238ac915ba0524a5b97e70fa21c3c9a187d90b4e14dc32c87b295bb1004a794ac98aaa105c2ad848315722adc2ac8d9f0aae368c2238423084a610c0a494b701160244bf387d10fc253cc30f8ed50e1d205629884ca81df105c2ad85570aaa368c29c80ee8f9305243ddc1e902b503be22384170ab6155c2aa8da30ab2367c24180ef156e2ae4b0794ed0b4e1cac1ff84132f4503be07781a6837313c43ca40ef882e156c2aa848301ae331c077864108c606e415c82c30f764bd474e47bb8ab215542ad8d9f0aae1eec6d141b98ab215542ad8d9f0aae368c06b81b90f771dfcb098d948a330c841ce41b98ab6155466392f50372396415e8e648373156c2aa8ab90a3103be2aa855b082e2adc22385571b46583c2418ab929da169c06b81b901de1466b7892b081df156c2aa80d7198e034c06385571b4653b40ba8ab9156e15646cf8e7f08b24f2428c93b5096a3524157802b1cb203bc1448cf8837302c422384170ab6155c2aa8da32c1e05d42418ab9156e15646cf81af037253b406380d701a6169c66387c908b25a349e48519276a129c25a8d49055e1c3c015837501de359c3dd8cf88f93105c78885d50ab215542ad8d9f1ca2104c4698f231036101a241c4470b8e3b8422385c11db6105c22385c70b82156c2aa86b31b5111169f18796882f105c24e8483088a105c3e984470f92528421c87a70a6221e438781c1039e1d440ae47c98f92120c20b84470f8606d40d787bd0ab215542e685c70f9e1b74a508439282a14843d3853108ce30246ee80b11ab2376440980811af91f26b0284828c9b0ecc1e744838f9260f420b87c9100e19343998445088e1c3c22385c10b9a105c3e48815090619342ab8559093a35ec1ad8c7908591f2620b85570aaa15643e44483882e155c2ac855509061f2624e8dd0890719342ac84171022155c2418dd3102a35ec3e484471592171c7704ac98ab2155c56e8adf082e201c3268733088a1f4c223870f295214f4c1d957d30391f2622386dd0f9206bc3de869d306d193620b84830aae15642aa8dd1101a3752241c49d082d111620b864d102a201c4068483088e1b443e886dd0f86155c0d787bd0ab211146eb8d7b1baa606c2908ac9079e0d4c1ab93f51a712b262ab855907660e9c60391fd1aad0f3e3cb941b079d111620b84470d9e1f4c3e884448c9b120c22386cf082e1f4c3e885570ab215546e88445881a1112241c4470d9e105c3e987cf0872120a278d41b2419120e244848310f11116278848e882f111c57084170d9e11142069492888b111c20b864d0aae155421c86f91b79105e5708447082e17342e09474882f2b84a4e8445159219342a985551c2e105a222c3ed07d60fa47014417ac0e105c9ee87770b4e111443c81d530661faaa4ecac915c2193422385570aaa) (ReplayFast.packedGroup 6 0xfa41f580dd01ca268cb868a8cb1172a441f383ed0a62622ac53c3e907d64d92c52c0cf05a9628e2a48462899f133cc50c3e707d2627e0478424b13b1fdc9c5c0df092e19dc2fe938aa5e70dcc9794345868a0912b82c1f306d6051cb82834cb13702dc24a8fd8b1330f9c1f58466b12f204c9ab58959ea626e2a9bc6472a6d624e0de83dab123624457f87fd160962463fb87f915f942b60f690ac899f6114267588b8e0a1322c43c49509322afa57cc677272a14a42928af89e530fac1f68f288cfb19f4a19553f93a214a456754678ce2118a750c81914c320a403e49f187d20fb438b871514c23a8454a44cf93e2268c9d38a8d07ce0facc438aa1092a519c23181e507ce0fb432086690cca286c55687f32a7e247c4a6988b13964d1454c85230eca1e4c36e84cf1521622e294988aaa7f50cca89953eb11f4d1454c5467a74e2a344d189f1310e2a8424a852128ce1904334866514362ab4c45988db112272ac45c1e50fe615a448f885907d60fb41da980d2f9e4f440b28a990ec6147aa33d88928cd60264059808b113152c5485467a74e2a344d189f1310e2a841f383eb139662242339467016253345565889804e0f9c00c83eb01b2119ac43c9a31022621c93b8543155a14b454c937d13961484320866914365f3c3f797bb1551621e9be802707ce00641f5846308ca19a406c49f1a84a27c2214c61d085161f61f483ed2e670524275542580e65cca4f8c9a3154a50944f8809130f95ad639196b4b0fb4e9c54684971f0d5096b998aa513464e9c5468677092e037c0399425155a61f4a8b8aa0b0fb07943fe8103243621144908957251a1a9c29085fd15222aa4b76c6fd2dd95096552942504920f9c1f48dd30845509603993a7151a5094c3e53a78d224e9ac3ec07330fa4dfc550588594ea1d9475e8a98b0fb037c24b81e50206486c490928d1e7e50cc290953f95324d144e5542587d60fb43e787d3101a200c9d38aa1155a2a340f2849501be040c90d8921251a3cfc290851715314e9e1f483eb01e612429b2c68509114d160ba94b0948f61fcc418175159605cc53d81c9284a2b3c9b28a91310a2004058987d148e2ac424a80d714420e8c9f84a4787d20fac2488691148e4e9c9a25365a89e620c0e480cd135661f4a128acf03ca02c41f383e907d62b543fe849909162ac433b84630c824d92a12c0cd310602c40b98a7b039226ac44e8a9130fa0fa41f58547284a122c56d8ad515620e9ca9f587d87d20fac06e80df30f95f5e9be80d72fad621606689aa8f6f03cc3db588383d2068ac40c0cd30fd1ef62dc87bcb0ff0f9c1f58464b0fb2ac43db8a46a68b035c51046078b16165c3039344b0f705bc0d158798dae12e2c3bc36f28f55a0e5908c1f18522e4c61781e32d0561d643b9412b0e707a4a7758078cd2601ac38c52d303561be3d487a30fd561b622a8878b0d71c0c3ae58698da612f2c33c3a72a6d4f4629481e127a15a0e294966707665a0c46358658c5a18bc3f5569dadf65a72c31c6cf06596186337865d0b4d617e2a88e58b0bb130c72c585b875e2c7ab82c7d107b5357e401875e982b5c1460a8bd90766357a60ac3a5182933265a38cc919c56166633849519155da614c82d6a1571f843e9875e889303b422450a3aed242ac85185ab21411bee37786fb0b4d615e25584ccb0ab0ab4154863b0739614e8688578b09f1e349cc584d8a921342c22c3732a5106d640581b4af7318ccbdc48a391460c22b50c5b926b558ae2ce962a88270fa420996a10b4d610e1f484132d4a169ac1fd471064912de1f48413029a12dac1dc269044546ee2dc85af237512de27684b70b4d60e62d785d90c0160de40286b6ae2b5c54268583396520d5c592583198b20d5c621582785be028416b581d859a57ca0c2c185022a04cabf1c03f022e3beabefc7d10fc21adabdec66705ad395e1c38e5705255ee672a82ab014a0bea224c44910f14db601f936cab37045cacd57a386c654a2074c0e912155e460f085250ad15dc631982d128895bd6405861926e55afe332880526cd5af60a39656a6d74dac09751f9a3f24bc24c3c987210e0b047f056878e5e5a1ab46c29d0efa0e82b15c29924d94b9e2ec92e6ac270154b094da99b524d3ab09c25100f9583e2e78222aafb5aa41b3934b064a0ca42e7870eaac7073c0e0808b02b555460fa814706da5542a92c7252f7904160f183af016e0412a7ec30b269553ce1be9528a9d70e949d75227857a193c9138842a9bb149ca92547383c21494c1194730a155286160957e9c0f381c7085411919a23d424b867701be504406f8497119a232c422895302025ff4058864108d15276718980ea8ab1584a2a54938daa0c6aa3ac49712b1506e36081192ac53cde2dd8f36a82b43b488883872245500e2de962aa7c7070c0e8815aa7bb1fd40b485271cd14f2606f953ea72715a4a39850ca5f30e949d7816729b94a9640983d6a5471de4b5e51f3afa64dc2856c37107a906c611381b0916f17ac97c86b6872712649c9928c83630eac3b38289036206cc0db8393116e0cfa45ac54f0f69224e15480a52de906c61d582890ece0b9c44a8893114e22d40d8833e9e770d6c4404f23844e037433c88272806040a78bc24b049a3e02788d77121753b8637f875c9db71c943af4ddd8b6e377276ac5fd04c5))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c00c4a4389e62b3a50fc53d143d28867a98019074e4d8c53d4a1f8a8a27420d5c3e707da1c1426640278356009c39983e707d25a7c252c423084a02446e941ab804e287c2798acf035605a4290854916061fbc4d18ac5032600ec1f9c3f311ba214c3b2932d094a1b743cb89790262230c08c850a93470ecc4d14a1f804e61f429087c515c62b1c2a48531131b263456f49a3b08a00624ccc4991e4526363fc873315d60f9c1f483eb2da6108c21284671ba6023c3208669135a5f3c51247c58a7a2b1a282c8c52e85009e013853d0a0912961f483ed09491416bdd8ad8894b412426a904c804f148401380e108670f9c1f48ad9159e3d4c00c8423084a18640478ad527ee26aa070cad91ea600641d283b3075e29ec56d8a210eea200c37f96fc804f61f429083eb07da03840138ae315be3af42998a7d15d61d9ca8a87f3075a22cc4b7932d0dba1e5a013c0e108662b14013859f07ce0fb425284d51f7e400cabf82b3075e0ad426782ad1f951296013859f07ce0fa48008fbb2afe0ad415983af13463f22219c3dd03160f9c1f4843309aa404ca5090508867062c1f383ed20aa528480b43dd87d20fb48e58097032600ec1f988d311be23fc21b84330b060f748e7847123ad0f7626a84a5023241220c9c3e707d20fb40c941ab8a622bba0c9d1c309aa46fa070d87d0a420fa41f5816901c2064c57f8ae315724e9c52883bf1ea600640ef81ab314e2bf43ff920d0f8a036c24541ab87661524581419381c205a4c3e8521032606ac55983dd07662aa21eec3e907d60f74b8689ac87bb4fdcc538ae6835761f40b480e103261484282898d07ba06ac5218999134e07c60f892d49333200454693f7143e601c55f41aba74e06ac4cc93f7314e29521eec3e707da0f724c6c3e707da263452c83dd87ba1bf42664a598a420f9c1f483eb14b2036c245989f134d2b161f483ed1fe613547fc4a5990020ee40f08169241a1f162ab83e907da233446281bb0f8a13648e7498d83c2148406e836b0a922b141ee93f7314e2c22454d46f2fb914160f08521158206ac9d389b914b203741b5854916150dae1dc94851225064e0f083e907d6133c00c81931ea6296456081ab03e60efcc4a80dd06d65fd41ed436b86a60dac4548a6e8327263400c40e1b0fa14842a480e10326133c00c8505131b3d4c5744505b12e1414c50989501be3d4c0f0816914b22c14c488b0b077e19fc3b284d709b251ca282c493092a62549668f53160911de57392cd1359064e1f383e903262ba45758475092662a45734475876620040f08569123e4cb44a686dd1531064e40083b903c205a42ab83e907da0f748e5819308ee473c26c8505104611d4a5644778f8a11c4a564193a3960fa41f6819308ee14148e743dd87662c2c382837b065d064e0db8801077207840b4855708ea4e82070c16907ba0f9c1f48aff15c62634581876513e20ee40ef83b32396244c42d88c3290a064c0ca850b08ee00dc08c9099237e0384469940292272334a1b44d78aae06ec430892d122662b223ad1cb07d20fb4238847308ea473c0dd84d71259472e1f483eb07da472c26a91d29e53133c00c8f5314b12ab61268f7e955315245754aa594fa3af456f4aa183be05a40c94a998eca1fd43cb47c59222156426a84db0f892a5612b94089523536ca8a4a8d816e39a253ac5bd2cd528fe0b9839894370fac1f68acb1e5252c49a2851715b606f43e785732a7d27c67a98018939704e424c942c9347133c15647938fb21f3c3ad45dd90065cea26ec5dd2e3913263ec87ae8033628400c41ab87d20facb86401983562ab401383e700320fac264879309ba519c06c44dd89ba2a840d58547155913760d58aad0f263ca454c84c90162133c26e8aa5147e268c06e80270b3e079454696030202149442089cb2556035c96b82ad14360a244f84793899202c426e8aa51346133c51f85210f26580c55044c983562ab42648aa10a8661fa3c9c1ab0a862ab2264c793099127c6a2f8a74899306ac55683e707da491c54884c90dfa2aa23c9c1ab155a152454844dd952206ac556866507ce0facc5141ab835627c4beb8aa109ba272c2908523311d06ae0d586412fae2a841f383eb151a1e4c4d14a8d8932125455298a7151927c6beb8aa10fe6133c51f89f1134603740f285691242486c54a80b102012a560d58641313127c60d5864107ce0fac3c9c46709ba03344e541abafae2a843f984dd139662142678a3f077e622cc40988d268a2a642918a91315627c455496b5152a62243c989791246230c2b481ab315b135c2855889952262341f383ed311162ae3f9855507ce0fb4433896f0f26622636e84c8b103620455297d7154213744e583e707d6629c546849513460334c448464b15318642115881b102623626e988cb1035f5c55084dd13964d1454c852331521374c4089cab153133c51f867913464e560f2849927295f5e26e89cb0f060f9c1f585452fae119226ec4dd154260f4548588587d60fb43b3988489bb13749238aa8b117133c51f83e907d619d433f84891519491e279987d15291376c5484cf147e0efcbdd8aa10aaa1fcc0f085292d6a2a54c458a9902d21d94a42895731562a3433f892d09ae1374923850ab1570f9c1f483eb2e1a108c24489a30bea186433a8aa509321a9ac54c4cf147e) (ReplayFast.packedGroup 6 0x179c138930c932300fc2dc9564931b006437e87d92fd65012456c39d073218ecaf9486b83ce124c33b84a490bf17642d8824f0c051f162de85af21091b8639085f28dbf1fd4aba83cc8b4734e49a4459f9fee47640c6904a8a9b07840ef81dd16d1150610582090efe0e8226bc5290f31133e0e7815c894b1ffc9ce4477893250ea23ad3ed039247d2219c80b2b0d10a633482d687e73c5c78843ed91be567a1f5c8ad10d50fa63ed87b084f7086413d43e78bea3d221e7c80d2d5d06ae1dc81691cf5064e37086df10bd009e33894d280430c2c1924019b0fa0084c0d8027159e0f3c01083e707da13cc00c84cb15b100660c980190356274200cc02107d2269c7a98019074a0fcc40183eb14f61bfc3ba87b087e706ac56d43e980420fb41f384cb07d214941e7856508650fae01096ec87d30f3c2b280210356286c21943cf80420f9c1f684cb158d064e0108027148d038633b9474804f00841f383ed099500861f9987d0326009c23a80e115fa00841f383e90949008605883e707d20fac2148a01314226cc1e789d903ba3d4c2118425003217d403997fb15724e9c2458a510042036ca9280ff14d25e5c42043cf933a135c2ac83eb07da066c1e78f5314d2006438e87ff03c60d541e988c9118a229c43394af0ec60bfc789839d15de1db454140e188ea61f40c984f301c22b540d58b0481c311d401380b10a420f9c1f48423084a01cc04780911ba6038490f89ab0a962642070d87d032613cc1f985210356038223ac3e707d262a4c50987d0326009c058847708ea133c2a084f30b3e15242a58b0b13c2629ca668ac08a830fccc3e81930ab2148426b8aff14a21c5406e98a7159e2ae42a4854b0a6219fc58189d915de1fbc3b281dd290a24b223ac3f330fa064c29081e308ea629c5678ab90a92152c29880df160627641b58aee88eb61f40c9852109e6167c2a4854b0a622c2c4f098a715ea2b0424a847488ef0fccc3e8193136613cc4dc43f38a8a009c058852d113a150c29e801913a22b6c56583dd87664f720c9c1930a922b1a0c9ca2113a61f1457181e10326006401383e907d62bac56383dd01ee11dc06785312e1a2894559864709262be21eec19300321f1457184cf1496009c0588521135a580cc4b8ae6879f0674c3b4193804e02c42908193158e06ac29f852b265a15045748aeb15be1b744e987fb02d21d940ef83b30889064e5638ae31002079c29083eb07da06ac9968ae90dba1c2cb698aeb13ee0d6c2a589d307660f3c3b387651549009e0c9856507e661f401384f307ba274c554878313190f760c9802709e61cccc3e83f30aca14842a68535143e2bac3b28ade804f0fcc0c980270b465b4c505932d06420c8c0af808f137226641ee89e1135f07a40cf89a3838e05724ccc1e500e6006479492a52e0a2c144cc8a6e87bb064c2d1987d15d20fcc013932d0646057c04789b903ca1c2c585852107662b149d083dd01f20daa2d1c1ab07e5128e97484d5023a1b24c1784a287e7064c1f9859f30fa2b1a2cfc4f315b110a6048842881c3038421943f3b082023c0398f530032064c29089ab07ce0fa41f584230bea186456a97fb2b022ac433a84888327167c29e854b13b214c457785a330fa2b8c29089a3158a064c0d58afe8327064c01d816916061fbc1f949a38b3e14f42d18b030a96268c4ec45a38a92167e53e8ace8b331bfc0f84591870635920f8c8030f5e1f646ab402794860f9c1f483eb004e07c4279842308ce629c30c866915822b6451896950a9626e4c4d89e083e3009c53e85210b4616442cf83e70b320fa41f5842308ce109430c86410cca19a457f8b0314561fbc567854b0a62023c4ec8aef2f9e26ca013c3e707d2009c0f88422934f0ecc4f844d787720efc2678a50804f29f4521802705fe14841f383e907d62bf42798ad5160a15242a5853126962c244ee8af314da1fcc0f081690eca0ef409f8425011e26dc4d384d7310d269e23a89f087271ffc35341f194fa0e4c0f88a511486009c17f83e707d6119cc508641133a17d41f383e907d626cc06e842500e6269c24b8ab9091612240e481cf0fc21f6c4d7894f0d425cf44f89890935f0fac1f6851f15de03741df899d0ab24aac96b82ed050e08941d08351150629a43b6871d252e219c500861d3121269e3518957108a040c0ee89d90a962b3a0f8ca7d072617d49d384cf157207c44d994252ff5267633b867915724e9c52843938bea290c01382ff0a420f9c1f598a1133a54bc1c9499d8ffa13cc2ac852107d20fac4dc89ab269615242a58531133a26f44c889af077a04fc38e81e10eca05a455f89a709af122c24480db0cea135a55fc7fd092619dc55f4a43b0fa290a55fc92d12465e4253ed69f07ce16641f483eb08ce5eec212842301224dc252cc6ff06f60c9a521ca43158d26362988ae30a42263252ac3730649290e0d58ae90a96274c29085490a7a14c44c68ae2943f2bac57187f31485009ec3e8027143e28844e94a4395d207a40cf932d038e4b7c0b986dd02ba023c53e835306e626b400c81e5074e0f3a510c54b158d287e0138a1f1442290c4ec81ab09e62782521c027143e152c510c52114aa2b6c5108433948610ca52ac54f13a12886510878313a2295456c4a2193a207a45104a5589e62c0c0f4819f038e05cc0ae8a8306e6)) (q (ReplayFast.packedGroup 6 0x115c8718843246a21a422e8e3321b929ee43583b3143229be10482051c4508a63648f210451288652f83b3138926fe4f783b3137d1b7e43580cb14de1b7c1138a2113cd29be1058209073205cc1cd876314d205fc1028a5f142a29944e281df0a4e29ea36fc207040a4194105820921660e640b9839b0ec605fc1c2886b0dbe29bc510c20b04120e640b9817f13de27e44df87f503be288253dd3dd149a5082537c86b070a05fc105820907360e640b98207216606f40b287cf019629bc4e489d50fea0d541e688cd118a230c955938d14f620949e24a7b8a42148c2b989d694df081c1029065041242cc1c28a6f21b629ec86c845508b643548698843259238ca53dc20b04120e640de839b0f9e05fc29085290a4e15cc5764a6f840e0814435838502fe082c104839b0ec60e640b990b320ca388c36fca1913ce289c4e083550a4e077c9ee86df283a00e42dd98171e1129a6105820704120e6c1cc87d92ced298e06689ac94ab081410491f688ef190423b4a518c820b72526c64101620b72525c9c7016e267a51ec24d1f0510a61028209085128ee06c89ac936b0d4c1e549b186aa4cd4533495994be5a1c549486b8416081452a450186ce082c103933487b30524bf340e78ffa19dc9c4946c8197032c4d883d901ce292c53e849514d226d21ecc9b110d6032c1ec820b040e0824073953925720bd44c987e10cea1f4c3ed89b501b607240e094bf07424fec4cf87fd040a08244d081e70a0226541d190f520fe0ae44ac45019342079c4cf899b0aaa14041de820b040e08248c3910b14de435a280c9d114a10f66280886b0196081c104953905ea1f4c0e08a2507b227ba512c377040e0814b9245019362079407b855510d6032c5158207041220045128501147a2934a6a8a3b2a720bd43f0867501b652fc53d8a62947b245c51249d386ca0d2248bc20b0412445c1c390f48a030e141e48205041229f45348a030a020e9c51e89d3160d140606f81e5040a081c104953905ea1f8433a87db0392073ca5f8a6b0a020d4cb92450190020ee448b9291119a148447a847d08f6101421784ef0a3a2b94578871d027e1402512c0cb136228941058207041254e495c82f50fb65ba45424a7d9456081c10492b91579289640081e51456082c51293a129aa28ec53b817f156a149429189cd29a22b0a51dc521282128965158205041228ec53b8a25142e5c8c16b80b10c8251a2512c20504122894a3482bd058641c2512c20504120aec1609070936328940658a2b156e21ac4fe8a6915f619dc2ad820b040e0824073953905ea26c452587e10fa61f6c06d81c9038252fc1d08a67150229ec9fd8a9c94f70ef4105820704121ffc0f1911721ea4314537c38d14db0e3c19a833726d129a61038209257121ae065820704124ae44354a5b87f6119a52bc71106a1294e3fa980a90d7032c51580e714ae21ac52589b5092a2af2435c0cb0412081c17a81c104920814bc28dd12a0e295c06595390fc252fc104820705ea036c073820510d626d45518a6b10020d5495080732fe521ae52b87fd040a081cbc285f50196082417a80db01ce4a8483f90c500e6092c895886b2fe6294a52bc0cb01ce09245128a2b040a081c55b8afb1362292c950907f218a5e14039824f1ba23d4cbfd8a9c94a728940658a2b13422a2c54e87fd03ca0dec9c58aa6934b037cbf9486b944a032c51589b1134a21ac4d04a4b944a032c5158a53149626c2529ca25019628ac24c8497156d29464d0899f074a263a527c495274129369fb93a11497124c4d24a498a524e82523c3a7142d291652289c1074a285a522c3a3075e271a521ca1915560eac5394a41943a0e8c53b4a3d945a2a8c1d18a849477082c1048399073607243ed8daa9473078c0704a31874e5f72515c0f30d2236aa512c0cb2a72081c10482f514270704a9949c38cee124cba049978a965b42065c9c30196284c1028209135a265c8fb49ad840a0824a7149979386032c2c985a1132e26b433949c38196284cc228a3d07460ec451d89b314b5265e51289c3040a08249be80cd08be11645278997227643bc83b9139226a125404c862b0f8528960658025002e060c06c84610cca54d452d8a4f0a5244fa065c205041210a40654a21840a082416b82d50c8202c4a6e4a1f81ae5c0a50dc3fb08d9280630c930693e31484b6849d181ae5c8a065c0cb1307082c102832c8197611451e89d914b6032c1d983a7138627c451d40cb94a6276452d86dd308a28f43ff8205041228044e189f1147627443b3879512f6233c505898303c6265c06582d49417082c1028353064928064ec8a5b0dba611451e8a01149a282c4fb4a01b08a28f452989d914b61b743ff817f14761d9c5008797141725ec4679436940305fc51d8767308a28f40ef87ff077214a45278a452c0a1c145208a570ab619dc5008a390e2e0d5c43388c52ccd2806c228a3d0772082c103968714921c5443388c52cd20d4c99a49f78a4e2a624f8c20b041228fa4f0c67105b92776065972293b3081410489d38ce20b5a4e8c2050412190406b82dc937b082c88949b9840e42f24dbc205041262922a0c7f12a6d05fe0bf85409367082c104931e935b082c1028a450e160cb24d5c68b05f9269e2fe886a8f3b2004bf9479b8f3a1ee43cd499d8fb21f44c49839c9333) (q (ReplayFast.packedGroup 6 0x26b402d479b811a016c159886b041608241d883b5148628fc4e4408d80b621ac1058209155602341d183af151228fc4f1408d80b6032c104808d141e26e41138a7114d2515c544408d86ee082c10480cb00b6210c1448a8907321e6c4dd808d25b5210e1058207041242cc880910306664cd4538479b80b6032c4358aab04121e6ca708a888f3721ac55581e30196037407b805b05660efc1058025040e082400b817f073229a40b98af702ca29c406c89e30aae0ebc05b8fc31fca0ccc19a8e7107951b7e3fa97dd286e263a350c20520ed0ce610582052a1a1e6a02dca2500b50a3e1bc861d2779016e43580cb0416081410486df00b60a3c4f78a1914e60ce42ad822714be210c1c386a120d9210e1058205041241cc350c24b06ce50522adc20b040e0824858838721710ce6435855b13dd0a3e35089b701960ce436f886b0b4a082c10285930b42081c2cd8209146a285c14787f5217a3adc83b90ef044e0b941258a15079a5a1c4628a232a821c54a9296ac8d430ce402d86df10d61a8451a8a17132a0a3c3fa81e32fba3adc42146a190d65c8c2ad80d72c49156e102820905ae5c8c10390bd20ee43bcbc4824d0c5602647c1845f083e44ec89a8dd5226d0ce636f80cb077e082c1038209141e279c4f686a10fea26dc4c990bd1d6e43bc88980dd03c628c4172838d119a23140dd9541026e0ce4388835113d50a3e5238a1880b71b7c02d886b0ab60814104972305ae116489c405b851e016c36f886b0196082c1038a19146a279c4e08a170fea0e9c4dc8227142a5a1c5118559110a26540f188432fb9221610389e7040a164c2cd937d12be5e22147c6df10d60a3c50c8a3513ce285c51487f5074e15540f394d51087233446280cb077e082c1038209217a43bc889822705ca0b8c1c68a152a8206ec2edc7112dc90a3e36f85db051d1e5e544852314fd1a8650783a713d9176e435855b93a25892147c05b10d60a3c4e889c889c348742b4428f80b60a3c4e889e2851f016c36f87f509c223344638845129a0a3cb9180d70162148406589c713ae148c4ea89cf019e263c06e8df728da12644e689db08720fec334846289c3082c10383cd29aa0d4c4d889fc851f1fd402d86df040a08241478e230f31135e06b89c6851f08141048767138e035c16a405b8dbe21ac06581832c4a210c02d828f0366059c53989ed150250dc29488c5118e4aac4a684d70f820bb4113850114b9135e3fa820b040a1382147c86b0dbe060cb12884300b60a3c10282090ab623344bc943713de29cc54e87670fe614a426b864105ba032c103850114be089c86a845721b1156e42d886b0dbe060cb12884300b60a3c10282090ab62a74b97950e8ab7216c147820b040a0824a1b88c7129a156c54085292a1e02c416e86412a1a522a2add437118e25343b387f50ab629bc3ca455b8dba260a147c20b040a286450b8a290fea50dc3b38529118e2534270405b908621ac36f81832c4a016c50c8a170fea50dc3b388c511660a3c96944e1aa1a1e5a147c9e701960efc1058207051e28bc4dc822705ca2854b438a230ab211fe38a8866851f279c10390bd0196081c11395251429016e421886b0dbe060cb1280cb2d3e26d402d97730c8244fc293828f14fe29cc542960503be19e4b9b8a7701c217f44cf927b150d0a3e0b386410196082c1038527051e2a8c54b8a8f0fe2581454580e509c2253c955847f252e256223fc0cb01ca1fc433c83bf08fe076ca5444e1819619e435097fd0bfa268493d8aa688ff156c47895411046138423f428f8a4e059c32080cb03be50dc46688c5119622cc4a992d3110a0b942ed828f2c0a2bc2442c205040e419486a84512afe434a2edc8f50fea032c1058207044e0b94171828f14d62af4b43855b2b2611fc57284e12a810a3e3fa8205040e5dec350405b8196262c4f789ed14061fd40ef94370ece059c33c92f9110a233446288c7051e149c47a92ab116625344fc95152c0a5dcc4fa86410ab60394ac9847f271a5cdc3ca954100b616b42ed49b5840a0824bb9846105a9257ea88861e910b50dc463894d0fea059c102820930ce2934734484390d61b7c0c19625146a2a24421820504120b5c89f84552271210e0b3886b1556077c290884314e2257c580852515ee26d45618885092a26ec4dfc0cf2d2926d621c856723a1257e10582070ade06fc1a887d10ad9221606580e50cfe0efc105820728a63a2c47b8137119e26d41a44843941e032c10397c08dbf21ac105820902fe0e6c1cc8a690ec61f3c0b281bd02e61b7c5558a0f14e22bdc4f1835503be210c442850d0a4214942b98b00910b246446788812e862c042ba8b0690871b7c5078a6914e2032c113820b040a081c104888521791b7e1058209073205cc0de816507361f3c534886b0196081410386df137e28841138843139229ec4af8885a0c642c485c862b0132221480c495f819605fc4ea8227040e29f4541845712bd2a0e0bf83850b4a082c0148205040e08248719067216a433c3c8878d0b6e18a487090e504525c1c86f4a7d88b2430a53dc20b04120e640b988432e4227024afc57313ae148c4af96652789210e065886b041608241cc81730dbe26fc5348a21044e05fc10283b314322a5c2938a7b05aa081c4218461218d210e1c28205040e082483590b721d6) (ReplayFast.packedGroup 6 0x5c06583bf0b4a164c2d0859b01d207e40bf89dd05160a3415c8a19145a285433c87ff03ee28a42aa94d5118a07ac0ba8a270eda219c38b828e83ef07dc07442b9851203a45318016851b005c2a7805a851703a400b80cd02fe082c103801700b6153c90189d282ff03a400b89dd051605fc14482050b26081c2cd89e7142a5e24a92861e851705fc14480cb040e0a2cbe089e68517005c4ee80e883f307e4074c01700b64dd4102820901d20a244de817f01c2032c1df820b040e08244ca8a2d1432037433c81e30ffe4eb487790bd1d6e23141c6838f104629b4433813714ae28520bfc0e10512032c104945681c30a24105820900b64c7c0658205066e267c0bf8a1705722a144358a730d4247dc4d690ef03c6190422f8459051a0a2c07091350f8644e215cc20b0412016c98f82b8866f005c105820900b64c7c10280cd066e278450b4337802e03344d68289802e0a240668289002e016c2a7962703d50a3e14796ac85130a2419b833908ee0e8c2148a2513cd135e02d8805002e287c332929b144d11de4358289002e016c332854f0f6a1c2c547433990d60cdc065833908ee135c52f447786ce282c19b820b0412505219cc4770672245c19b43398672125402d8289100a005c1058209263e287c33292431481135e113855a88ef0a2419b83a3079b005c50f937d14510ce6435833700b60a24102820913420e8cbde8994866f082c104805b263e0a2415cc2050572285c33291f685cb3f1415a8fb48573005c0c1820b0412016c98f82050cce135c16e4289802e016c9ba82e50572016c144820b04124c7c0658205040e0cdc539855b067227bc113925906ce297a19cc37727790cde512801700b6151c1058209263e0ce428083368673082c104805b263e032c19c8a81133e27b406e92ae86731ffc065820504120e8c2ad822713fa264c4f381e72e460b5c0588476866f032c102820714ce29744cd89eb0ab6037424c825327021e72172c05b0416082498f80cb150a2894501855b044e140453542b9802e016c2a382890416082402d931f040a28941928367223a43ec1c382b88513082c02d820514b20a2215cc0cb1502267c4f68a85246e2972144ca251ba107dea07805a802f016ca8b801681d30b5c338805a811b535495682ec802f005c02d86712ee6005e046820b0412016c98f80cb040e005c50b89c11452059c0f082b9137a42f41c782e505c603a450a81f7051103a606582e305ca15541df822714da279c40080e88573082c104805b263e2914144d431143107de2aa80cb077e082c103880129aa233446281bb0bb6219a00bc08d0416082402d931f01960a24540820b0412016c98f80cb0512271c145828d040a009400b82b9075e0ad415d8a7303ee03647da42b9841208148fb820b00b64c7c4d686a108b2117c3329139226a2a1489d84930f8503a6bd48a18811b016ca1880e90416082402d931f02fe023450c417f93b2016a074c20b0412016c98f817f057203a453942b98566082c104805b263e009400b81f901b2292c7e2417f841205fc1d490ee83f307dc02d417f80b60ce41d19431139103a6159820b0412016c98f808d948a43ba02dc025002e016c159879b057228ec074852102fe016c06583372a6a07e40468289295229e2046c5930b42016c1598673057205fc3cd808d10d608248878647150a276c55192d329b650da19bc2b901d205fc046805b01960cdc4e3852915010ce610490ee8573032c02d82b9066f0a24104879b21dd0ae602d886b02fe29cc04687f501d214843cd82b30b261684442867326fa2a043cb817503d6267c4d680cb0162159c9f940e980b60814104897b10d605fc15c8a7301d21e6c046913f0a8a14e45408a7f03ce507215cc79b00b6032c10486de81d305fc3cd805b019608240749457138d03a619b817f0f36023402d886b019603a4539828902ce50a445d88b91166216c44b896f301a15044d08aa3273e567454540e9866e05fc3cd808d00b6032c1029437118a231c95588b3111650a40748339057242742988a7886730234a1b88c7129a1e6c19c808c81d30cdc0bf879b00b60acc06585930b420824886959d14ee03a488782cb0ce64e7c52540e982fe023402d82b3040a009410480170c8e3ecc54280d908ae03a219bc17f0f36023402d886b01960814104850d079a21ac02d808d0f3605fc28680cb04120cdc53986df8512443442184611109143606589c913aa271c3b2828927c205b40d688bb117222cc4ed88c3112e2314286959d0dbe10bc07489cc879b2a5c53f87f50512483cba282c520dd0cde0b4879b011a016c10282090fea077c4ac8e6882ff1e6c046805b04160814104817f073229a40b98337079a29944e281df0a4e4f744acd20728390f364bc820b04120e6c3e7839902e605fc04683cd0a424e5c4af852912b10f361058209073205cc02d884301620cdc04687f502ca0e6c3b1879b040a39a41e6897b8c8247da1e6c7f528421e640f3897b13ae233cbdd83cd06ae277a4bcc05b041608241cc81730f360acc01280171475257e4ea852313ad25662938aec866f210c19b888594aa016a19bc20b04120e640b980b110d62724046817f152e149c5348a5f037a05941cd87cf0ec61e6c06583bf040e11842b99189221a436454e833705ca1fccaf448438f36)))) (q (q (ReplayFast.packedGroup 6 0x2ac47028f1d1e4a37749298e6e956329340e68ed7084257b420e845d08b6113c76e958d1556390c01b8e3114d2239c42995c2955715842b18e351c5238b471795b31c4928563608a1495535a847314aa7839a115c76b4aa5884a179430f4aa38b1e187a54ecf012b523baa543c0332b2d28a62b0855f1dd22a1c36186c1145101ee07e807a952f00cc6fe493f8d860cccb189239127d2a4e1ad8d60951f20c44da4a8b8caa1ad2544c18b0fb92a1e75f93231dd12a16ad48e98950757c45344a8180c629f253fc03300aa093403e4a7d84de48ca474c8e9266529ee3a2948c94f349cc122410791be23fc0834a779cee570c71d4a738ac2158c53741cd839a57da538c03f1df529be2f2841891cb135453488e52a9d29b695f8f1e84530e1c1144a6bab7e113252ac523174128b61f8803f2b3527c601f936a8fbb00fcaea41cd945a0fec52a85210ac2157cafd8111039a38ec735803f11a223744298e67026507362b08a2d07f614842af95fb0046044426595a913e21f740e6870b073a3afc72880412afe2374159885314d604cc72282c3056a394c72a8e3e94d755fc29081c5039a068c75c855d0abe0ea41da8d5a94d3135493f4a678b76573252cc6c10d86296473b4a658c4e18a473995b11cb527c64f88a2c94c715842af8ef1257e3cb252fc5610abe3bdc95f8f4c84230b0c108886f10da24cc4a28a5d8dd6160c9184a59ab52398a514ca291d59295e08b8ef894ab28b419183fb145a14842684a2d83a60714516815c949b074c0e2815a9497093c7304a458c1e164a520c35b2b6d28b65208323145a398475f8e431d7216f4020818f26d528b60e981c502b629042108edd1c62292c1278091145a15742af8a4494972904afb83232a4e15742b08e771cea574caf24a1d943a3652523cbff17f613cc6014a45973a31c42928c6e94873bc477984711ddd290651685210fba1f5452087b12b712906516855d0abe2904a358bfe948315742af85290a4e36f251fc4951ac528ee01e9764946b02140154a318d761b04361930b1de928be2798dce945b14840e6988294534afc7684a27905e26d2205c0570815289606f944a933b1f843e9868d0d12241c3ad421bacf608c4b5c821b043a0ae43cb89a688970d8c4ce96ef069a1f3c2254a238caa19842c94a218cb219ac38f4a1f8152055cbcd4a1d892a125c6e249078e061bcc2c9440b89aa046427b8907103623fc2054a198d8616cc3c686290dd6256c91a810f1cad285e13a8886942b16f40208e1c941f16e43c595c72595282ea2c831a8aab232c4a987f10cf21264c1295430aaa1a9a501c0b729952806145882293fb1c8c3ad49f98a7a5b424fbc0d72775226e0f28100908f1ff4353483781ba271a3c3c1e501ba1ff433c88f711e2512444d8847129e4b5c17681030202550c3538055005e18a42d582550c9e57044a44645894e13aa2aac6450c8e19e40f280dd0ffa15541df88cd118a248c42292ab0ad2040c08092d705da1e1c0178255012a17644338739106d27d637e87ac93df2164c0649ed87f611aa4f5c5a102b5278e2df867293c31854306859293bf149cbe749dd8ffa4ec24edc0b727e106864c181a093b302b431e82ac93af0c4401549d583d24b6c0cf49d381e200aa4e8c36728f514ee0ba853b3105273e336829d1d4e164a4e6d66f259d27260b481e12725271e24c81e52705271624b96588003000400581308b37166c2f385e500e200aa4dec7730f5d26ee3f087d30eb126e62958573037e53124dbc6cf098a4bf24dac03100f917b62f485ec836b02449bd4019803206d24d8c0191a791bee00c86fa935b0064c30466d803219b2303c0190c0d269e00c94b293430064b8d499f803258aa223c019088d266e00c8adc932b0064c28477780321dda47ec01911f9264e00c8ae0931f00646bd498b80325f824c1c019284d25ee00c97ea8c230064308471f80321c7a4bcc0192f91257e00c975892b30064bad491780325c9a45dc0192de122e600c9606910b0064b05486b80325262421c01929fd1e6e00c8dae8f2f00649754145803205123b7c01926a11b7e00c93368daf006493646a180324b1233fc0190edd176e00c923a8b4f006490c45a18032485a0a8c01902a100ae00c802a8b2700642d3455b893a4dfa288c6d70a2212fa2a2c78b0af115064058a008a1b152c50d44d78fb61ada0f5c58f03d511de3fa8a3088930ecc4fb442986b6269a1f9c7f530cd0e4e33c8392879b001ca4e40e98b4a03a21c7cdf51cbd0e363b9969886a300e479b43398b7a380a19bc81324ed0cd60f19742862f15746d242b982963672147c8012f650a36344844885170204765428981023cf20fcc01905c2032c9a641f7892e4f0a0f5c5972dd505fe298941881d31ca418b407b84b601ea070d38f2cc1016e1f9906320ea09447ba402580624b1a00bc0cb04120a24070945701d20384144801700b6032c1df820b040e153c50f866509ae0f34a2e855702da05fc4ca80dd03ca009405881eb143a19fc24a946d28c2210409b92ab11660d44413928b066a28520f5c0e92746016a012c05b002e153c07488050cca1ecc3ed929b004a168490081eb089a4c1c247841b08d907ae074805b0cca005c2a7846882ff016c0748805002e199494d854f004a16849d580cd089a11a2074c0e10512) (q (ReplayFast.packedGroup 6 0x604a3eac1932c991f0e0c996fa8da7064c36947618326603a3aac1932f6d1b560c998208d43064cb0c460383261d822edc1930da916260c994ee824b064c0924587832651422b1c19326f115860c993088abf064c933455d83261d522a9c1930d41141e0c992448a07064c94444dd8326176a116c1930fd507660c981d883fb5424bb141d783d2480c0ae41d38326081c3cf87a50cb24c242c941cda59e1c3a0e2c57f0869064e7218589007e568c0c98ee9039a3b5caf68ed08327074c0fe85890b7200fc1fb88d30326075c756419391be206c5268193083e3b340e68ed70ac2157c10582ff257e297c78f84550b7e298c26e95e7038a3a4431989990bce0c3c2c941fd8b1216e401f83f711a6237c5268193083e15842af81fd03a608b40eb84dd154e386a26ececd0ac2157c531959f148611c4536422d8b125a840e985890b7200fc1fb88d91266234c46f881b149a064c20f8ecd038a56c45318627045a1bac2c08ab908e210d4004840883fb16242dc803f07ee237443981fd03ae1374116c1d3045913762c485b9007e0fdc46c893303262934375858314b22fcc92d422d8f1a2a720ebd6a10b11074e6fd8588838b2a147524193838a162401f81cd1dae3b742d7949b11ba236446b8853126625140c9842f2b62115455381d704a6093c11686dd1462074a116c5890b5e3b3426e8503045a3d5c77e83231d01140e7078e1f064638da26ecea91d360c8c72d41d783262a9c0e68ed708aa10bc7668589007e3b74a4d88d7128a16bc71881d71eae38dc754822d8d3a497a0ebcedd1c622ac40e9c73f039a3b5c0c984551d9a162401f8edd2936235440e85af0a0617fcba9869d0d86297a0c9cec703a6162401f8edd2936235c4a288d5103a237442985af0a0607141ef81cd1dae075c26e85ff0a0e38f40ff824f1d02299432481930459141e7668589007e3b74a4d88dd10a6234c40d850308e2000420444dd9d9a162401f8edd2936235440e88d31036140c0e2869d0bfa3a0442f8e3d1c6211c47ab84092ea600242c187c283af074c52680450fce1f5476686af0b1200fc76e949b11ae251446a881d0b5e140c0e2824907be158c771869d24ca189c32485ff0566088c2c585cf25863ba4761819308e22aea0e9c589007e3b74a4d88dd107e07141248a4d1d8e074c98e920b1c320acc04b8d591d71074e0e98edd038a292c2c4803f1dba526c46c89331c623a0c52c926e83a73b342c4803f1dba526c469881b0a0607141278e3d1c6211c420480090f86160c2c4803f1dba526c46c893324de3ba20e2c1c511a216220e2c8dd10a6075c26e8589007e074c0e2815d02620c8c18e8a5689bb23744298aab0b1200fc0e68ed7045b3a0caf68a7683af235440e88d91266237442988d31036162436e85b90c063b0c5398aa9146208b45268277008a3b340e68ed70fce075c26e8455181248a440a8ec72bce3a2226ec5892d42297a116ca4d14e62aa4b0882b304ee17142c485b911ae2514116857f0baa160432597530d2a1ccc30f422d8b121b745398aa9149a5844159803f07de0f7c11685830b0e496c0c98a28845b19042c485b90dba237442988d9126629cc5548a31149a584415982770b8a235440e86031d86234c43a881b039a15742a9855f2ea61bac39987ef0f0a27cc31386230c5223a455e822d09ba49fc1df8717125a230c28384f319052af674795b11d0927ce46b894511a63b342c483df0aba158c325886513e6124c4fd4aa98b122aac2dc86dd11b224cc46e8853146239dcad48aa894e72aac46a881d0c063b0c2c48ecd1dba140c97792250e82398446988df1dc629340228ecd039a3b5c22a8ec71d6211c4139959f18123a5a301c5890b722934961806514e6175476e873f0c052ae62c485b90dba236449988dd10a628c478f95a92d423bba55ac27726392ac62c485af245e237446c8853126628c2555d4090b1128c62c4803f07de073476b855d0abe127c927975f099a578a40ac06304e24f3a3f1c3b3252116260e68ed71d7e116c2c4475793a20c6a2c4ca4d1d7e108440a85891d7e2aac52687d50fc63b743ab873f07f637fa40ac8150b123afc0e68ed7089e293420e8aab0fce1f542b085631e4e3d5c79a84d508e2108476e86af0d3a368240ac5891d7e073476b844f149a107455588151e4e3cd47a8847109822ac240ac5891d7e2aac52681cd1dae1f543f188150982108476e87570e7e37fa40ac5891d7e073476b844f08ba29340398f4d1e5a382471784710c4e37747878e77156a237c748894104d2221c15995571029162675f81cd1dae113c5558f471e863cac2d986271462162479c4a319d7e293420e8f1d09aa205475f8aab1e8e1f542b087e30bea1cfc3ab94a68b13293420e8f1d07c2073476b95a9098228c4779842104063b74281858924dd2ade24c8c64956329343ea855d0ac21f8c2b18d911b2a13ccc1a8dfe955757dc0e68ed72bda2aac78683231cd6392408c803d1c96213c4378ab11556293472483231cd6073476b95ed1e1a0464725884911fe107c7839601063e3bb2558cedd2bc238c2555c1cd1dae57b4526841d08ba116c22784211dba38c4ac68aab15622ad652680731c123cb479c8f4d1567579c23895cf11c52ac652681cd1dae1084af6841d08ba116c2278edd2b1a2aac03981d3038a) (ReplayFast.packedGroup 6 0x32941138c989c77005c40586191c761ada793c1df07a532ae1d68caa9e4b2ef41d98cec996b0e9465a4aab86f62aaa791c805306e19943ed87b299cf5a3c6734cdb976a0ecc66d4e678fb2399a666ccd3199a333a71dc6810d0638ea650cca119820d54654464b8b6a43443254f21829a5a8c01584430b253c7e11282410ac3001c2b04ccd89e6333257bc5ad15ed3c7669f83a917c13c5e877913b217a44dc0d291388a2b542c5ce417d8b2e05f428a802b02ee220a2d3c1c7015e169a789c5c70e1d05f60be817b0f013c46196936306353c3e40597df0ebd06c66da8dc91a9e34c4680871d0361006640597df0032171c3ac4f0d811e10b2783c30b1c6d07f60fe95008833006c20c4f058fce60542c94e7b807e3ea20a6c14d1cf53c0661f835718a53bf6b2984229df721dc2114ef9af163ed277bd07f218a092c895416382c63e120a5c30d02953bd6876912b217644a40d291269de72e9c5ca8357173101b6036814908313bc609284cc83030e6c0c04d4780821764127860095ef095457b4bed8b16165c387444d8156264c226462b882a00aa0d2c62b013211c40d295e697bb41fc89d82c322d92f462d0815c8757351c5ee8bd107562fb2777c63b0459181e40586072a561ac43ac8681120d3bb6054802a858b385476f82c51cbd3bae8f491c9209e5a848c64ee9a1da44c415e91229dc73f3c89882c722453b768fc974b25e13b5e83b914104b63e0a288c51109992f761d183b117b9351e1d783b50752351a768c8050f5d3b3674a82bd1dbd3b2e7ef82c722f53b1e30d82849477176451d4ec39d2a0ad472f4ebf8ec2176c1964ebda0fe0ad487a42e5a9c60b9416082bb20d93ac615995691d613ae68918fcf058241d275bc98720ee3f4416291429d633a54a728e149d5b16bc2d59150857f43b489882bf1f9d3aa601f900c9d4f16dcbb64ea58c6221e274dce0506993a6670293f49d2f073c748c1c102b91f561e3808b02ae07e43ea4e8f839e0d0c17d4e8b8686056a744c36730213a16233846d0a5a56aa741c63f0b253a0605482ae9cf712ac27546d9aaf612dc36c4e778efa1de44f04e758d424a72739c5c52561388e2dc85bd2e9e42ba1d0c3a10ef2388a738c0a3092139bea7d8dbc9bc71d8436984cc9817378c2948523181539ae3f087d30eb5154ea1c85529c531794c0a4503878608b42818e289cd31f940e884ee9ccf18fc47e4e638fb2398a5f2c52917c9398e31f8e049cc31dfcb2a4e5b911a18ccb498a1e9ca719ac32c8e049c931a0422396dc9c8b10f443c44d78f9e135a721cc6d18e929b6536823e9c7f59d425c4e3d9c0a08b262bc01b18ad38ee48396849c6f0d9c9fa4e358ac20912718c1e103ba2cca717c2e1019608ecb548a229c5b423c8458471211918be3178e298ef2164a62bc01118ad3896a2a872b0b25388e3be85929c3f2dc42498b7c8a1f143cad54e1d824a4bf270dc54908d5386697f84629c1f539cad54e099b8e373c2948c029c0b1cb439485929c07264c28e4dff85c2032c347868b088e5a1231cc63904591d2e3a5875104592bfe17080cb05de0a8457f4dfdaf720bda6fdc12903f137dec0e858d256137d618a83289bab1a2c3cb96df055d350e05280f497d32fa41d48d429b4b36943a2874323cd374e0f4819e8267569c0994daf8e3e1d626d5c3d507ae0704a214da5a3561cfc8d34da198de1f646af4d9d813e03626bdc017100a25e43d74d5b839207040cf4d3d8b9657721a2c5ef06892c5600b880512b21ac2583cb15160d34ae518859298df1bfc40187ae98cb05dc0ec4c57803a262a603c1c90382068a5f9cc5d09e6315a5d0c19d033607625b7c4b50aa12c2e58583b1075e301258ac3b130b52c2e6bc83b517c12c261379332951f5eb49b688dd00162a3a583cb15076a2dba582c1c130f52c0eb1a83af07622ea218cc3190b252c0638f855295ff16844f94afd8f4a1d82300c5af0c012bee0ab81550f852be60ab815503b12bde02a85d91e09161e35585868c174d7c3ae85c70e3d161e00b860b0b7e1ab42c3859295eb260c0ec4af38f161e448a2444582d21d942224af18392073c0944aef87860c443e1802a95db168492e4aebae9245b2574c9930a352b9e83f8fd9058244ea085c1c303aa042a572c7770a2d2b8e3e887e10d692b8601b8851107a58ca564d16922be2b247ec4adf8b764dba56ed1bd22612b6e221802a95b31f943eb875a95171a045454835ab5a301c41a40bf806e3d0405f4ad58c721132567c629244d2b2ebce83d29593025c0c680372b892b1e31383e30b661b049359262820f04640c68037020e21240994ac5806e2b2478a4ac3863a0b7a560c12500552afe0bd8abd82ee00aa0a5c14b02512aee0e0938695730f140a381d895635164b8c4aab8e0a610419796110eb92aa647e96a6954f0d9c982444b8616112a54ed2ff0c66119a542c4a72d2129deb2d835b1a5529ce0fc82fc94db01ac03381d894cb096ca044a6389865f5252fc5ad244129662de935a92ab0114b07492b92aa24acb0f4a5781520762526d08922fa096c7c742f185e25c22525c17b03b117b624a80df03ca486c4a994a3108d064e0c985ec943f064c50f4a4383265a72518c19330c928a60c9986893e7064cc3948e9832661ba449c19311251fae0c99492882f064c20b47e78326))) (q (ReplayFast.packedGroup 6 0x52471286a90fc203bc8db5389829252e4c0a824480db01b42125387b0662cda9c1d76f1ee9378e6f18a22a70341fc7c3825722554df63508592a6f7170c99953799c0a0d3a9bac54b09a14dbea048f74a57f13342688531257d4dae11681930e610d2e702834aa6d3454489a82c71fa54d460058a70a69b00d403c53498b9e4ac29a2c6f3002e2782899d027224a44ccb509110a66f170430f532d93c21bb631b863b0a0d177663787d90bb91b9e0e482fc823f047c18d457b8dda15ec373531f885e49ea826d04d269d4c2ea7b812ea5df4bbc9b853098c8e1fc44ef52f188a61222977c5e5084913ae511980889d3492c43b84e909d617bcb2b52eb816e3cca95cc8b90911438e6468499166d43761cd839d05422af26f3cb99182a4bac2fe8750959b2b342664d4597fe35cc1d28d4e95ab5d0c1e9970b1bcd1d4695c8d45075a363a3a5c7510ec21d2a289c46d08ce144c56a4e8d8b3a437269fce8d21c635e41d68d3ea5d72e6460a85fd1ac14b5637c870d0f2d3a3687183b3074a35526d8c5d91d1936b66ae8c1509322d725c6cbdf092a5ca251fcb65147e35ca5bbcdb116ee2e3424b8dac96ef124c24c8b769357165498689aa9a97206cae84a3b8e7e28ea3c0c3b31a951d2e3c0874aa59b2284943985ea5932c2c66a92c599720ecc5d952c38ffa1fc46e452b99ac22faa94ec7a50f3e38f294dc4991ab94a4617e92898d225c3a93dc1690a1149ce2078e4ea4db125465b5051838e4142933c48d269d48ee91d912ea4bf19c4be3525b9326147a28dc7770a35494e34e9176a49f55fc72f52478d3a40e2922c70509a13f1e89d916f222e43d450c916c9f7f001c76c8ebb1f8e397a731c705132d37a63f08e629b632e446f484951b6132c6a9d902a823f047c7df44e789ce108a5f4ccb117d25dda91dc69d226148e6a05914a9db7203476d47598fca1f5c3ac4a318b8e28c43cf8672a46f1ffc4d25233a0ee54ec89a522f8ce20b7a913d6d70ec118e631a8638a44b300458c849917fd488629894c0a43b31c4639849916594436159910ca1af435c01f803b1f5548663cb8e64a42f093c866520f8daa38d2906c48b0912539c0e081cf2e25472e8e58b409e0b2fdc5ba46a98d523c127d7c0411f5d481e4018dae9c7b0f1471e5005a3b240140c5905ca40761d4a7351e7a57e13324c8d1e7229e45f481b8991223948061ca95bd063541c614c9070a3f34e3c97a87b6a3d31cb49e951e784a642e485f9019132243327e4cfc905b5475e1108f50a3a74bfc16d4e7b807639ea7d7c039007a3eba8e7d7a1210d3bee4cc8efaa397333c24c8cd0a37b062c57051ab98522c848c4c49918552a762ce85951539443e29e84d0a21b2764904450f88ce143c2364aa38b2e2a8a256c4ad15c9440e5cc913aa203315463b83b3173943ae40a908ca1cb0824093956d053600aa871cbd5180a0e9c5f050e1a18e45d41279082a1bf357cbe950dd8b1e19ca83dd07b229d42d685a913a97ef5df4897873f22652cae5fb8b1d092a303a55bcb2b30b22cac4e28ab6a1b722e424750d98f2e0bea86bcfd3006e40aa86acfdf210a0b048a050cfa05242de8a291132d4244d285acfd92062062c84c50b38fb21f6c2f949d793ae3952857d077281244d284cd14b222e45bc4959030a11b3fe4abf9147229242fc8a581a521e141ee85f824f20f141c611d85929d733ae4837d1252afe41d2835c35b16e9419e26884cd0a5612fa5edc5fd17b541962d795d707ed282e266832d024e282c25f5055999e2d0424a8cc4a0a306fc0cf4c0b8aca302a0e9c66b03a52a1e12d8a8693b70ebc4ed49c98a4a272210dc3650435039e24980e68357077c0d5498f802e263a0bfc01702fd39263418e48925700fc495478789321e1a4d3d539134d268600b89a0933f16344cf41eb8b3a07aa36bc0170dad3eee3bc8fba9bef0b34b714a85859a37da3bdc77b150934f61678d3c954f051c5534a23802e288a63cc0170055197e32f8653002e164a2b0c2250ac115662ac94a491530774454436b8a4e0daa2abc5b918f106ae2ab81aaa09f05dcc024a8d875e2a32302c25d0c091d56316875490875b1c4214959802e2562826c48d2ca5412e806901b056e3eaa824c983298d336e7928cc09977336c65d5017814256bc809c02b063305dc18c500383d24ca45765001aada0a74b594ff9a0f641f4831907f034a41b2534d0cb22b629a48b94e83802e3a0a7f9d0bf049641e2520ca411a4a0d646bb4a1f814a287a7e5ce970d7114d626684d10a6a12fa7e4d5a108cd3f16298846c9e731b4479c4e9b9d36081c1a44c41898212ea580c6d309d92b6663a8c4118a91bee58086fb15b13f0e37d875a8633005c18c839e9f7f048c0ec4fbb86260e6a78acf1528b6498a7d9c80b0eb131465f583591795311e85e825322812e665cc8c4707660e946284b9997525c445cc4fa986220e627abce111d7d0c6614e831907393d46ad092a325fd05460a884ec9d071b7c74144b79f12431c1269082805300a425b4f4d89960494afd45118a221342514c12514513d1e3918d5e8edf197c402876f0cfe51527a1c2ff2a293896712822c9e83152479ec8050f6528f683b8a3d21793ce6367812899cf339c65e4f37a01a093c80c4f358c26164a796d65308493cae83b957f22693ca62948cec994b) (q (ReplayFast.packedGroup 6 0xb44a5496c92a2249f4bcc94b121ae3caca8589d3053600ac317811108de29c409891471a9621224e9cdad0562586c5bb41818f3e1e94350924f1d7505f607794e304f20dec9b88aa30b7e5b046e88dd901160214047837302ae055420f89d3156a0b3c18e898f216a19c48678181303627e40be8d3e8303178c40b8ce716ee36b40c092cc93a7538c077827906f62a8c98c808b010a0dcc1b3815705660cb496c94b10ce23caca858ac105a243944e984cd1c8a52648808fd3052a5e4a560c0ef056653dc16a45e9af1248ca240d0b30b250ce6a258339214a16b48504475802e287c6a18ac081df03bc211431b81da123a077c01708ea18b43f487db0fa6120433780ef06351206a71808b08ea1f4c0ab8155002e17a431687e900ca4a24b878481090e07644c18993135a0c6c9bf86710df23192722d50b2afe57e48404c6586460acc1b9855108ca0b4496e9498863711d4b42831a96d70a5c6f54475a9c6023c1bd84748d7700ac0768e4488eb538c35d83230116055c0aa801700ca19c41599845063e5e647958b6b307a1be478889ad081e2ddc6d683c308ea228401580f518c92dae2e3801705661c3c5f695710d9a1b2c9708e9f2976526445090128d77005c18dd4e30122022c0ab815500ca19c4c22836710ee0c6c16985cb059e0c744c794750d76379c91e817d1cb11aee8a7903722fa5a8488e431b85664b64a58950d2afe422480690850e7e5d4cb5095f9265e1aec839908102220c6c8728aef05a92d8e5b18b6aaa23504c17d89a7052e07240e781292ae24884c2e550da29e454c83c8a3b2055266e076899b0915536e16a94db0916483418c80ecaa174034abf902aa7df1b5c9f78deaaa13130cab8550788c2606aa80d079152e3e12866d089219a09347c754ff838215ca50ad16f229628548b348fd91fa52daa7bc37706f64c649b884590bca4232673d2b921b6339c0ea86a0a9df56849064b6396c62da2a71c37b29c5539673b839ca9c70ddc97754e1a7ae0bea240c4810d2553760c781911f61536e00b95a1015a404aa69c79f0f4a39d2070c4250db20382038c0710055532e75d838f2a76397a985d30b00f952eea5d986d2f8537ae0fc82f49bc337846f554c1ad423f4aa5fc5a3244952ce64a8c8d0a522e9aa58d063295b55fc85f4a89a0623f64544914aa94f3b94b508eaa80d301a417d54a5a93a1cfcbae54a3aafe453aa50d57f2941499e93384269ed700d401f8f6aa94341e48a7825b1f095276844957f22a5524e06280d12925526669f8f2aa92707a44f5548b83163f02a42c48b091203c4bb3547b9f6a54ec7e95475a1ae45148a091352c7a444a6fdc2f50392073c6fd4c7798ee31c46398b2d18aa60945ce5473a0fe45ac12d8f86a8df07e4914546ba10654ec8a64ddfa10645d412d8f889b4742f47c1952322692e26ac784f696c7124c24c8b628923594c11f85eb00ce124251cc5290a4e377c6c08da314722e22209c87708264d3a788c54b2f85339e00b843921b6339c4414d67892e359a72cc465002e3eeca2c88a124e63962496c6791259274ea7a8f1081db03b44e9546980ce123a1f4c7d307d1519e39f857aa8bf1f4c2f94a6394c62c3258bc493162d13b63f284eca5df4bbc216545796ca2e0c1d98b18a8ab1a849b854538cfe1ec2a28c77330f140260c59008a8970ce42dd85b123d9145628a8c70a01f052427687d1201d470e6b98bff076637228dfc22510ee001c27787d10d5142762fe86a28dcf005c7dd83990f2e1b9a807c7d90fc238927dbd2251f6d298e59c83ad164d06061cd8399114205dc28884ef0c8a1f640c0462f81164d0c01592210252298c72c417d802e0e6c1cc817d0c5d239686991bf230623948e14bf596562c6c24b8bf48fcb1f643f087e51c492ac6558956c9f6f300c6008bcd17822c644488b9c99974274807818d1f6d28be6dd8a2f1b9112f6b8c986309790e5e0568397056132de1858f070fb20e6a656cccb196e0e9c656419b833a066c521544997fe02dc5be4ef38eee147a628c5830c912b665e78ef29483290456c4bcf98a20d6c1aa8bce9adb0ed41d78d6c99cf07241cc4c139826339aa21c791175150eea1b8c529e033c046344c13982636241da8be698270ec41d78c129407079450151098c52189c884543987ba36f2a14d4ed2c1a164a7b7cf6f280d1f9e0a487e6a81f503c4ea5427abe647da7b7c03f006a3dba4acc80512b21ad2a12cfd1227603f47c140718b4201c2a0cce0527a9503e06880c527bb16849824a5795264f72052c0a514ad502e75d94091cbd501600a9642a73f11b49cf8466a807034c06385a088330a3420c53fb8e1649c20dcc7f503714fde5dc8b0f092a2ec2738d14522861e2c89f409d813a39c2532cf8720fe45ac532914a85773f3c87682bb22454f0e9e18c28a7e32ca458683b316713bbeaac8eef28894f8631494068b4f073c2d353dd892a2f7a9e1c4951841143606b850c9bc3149c6f04a558a522952993c5b52bfa4b2a383c6f50e0e164a714c0170cfe4c9a580ce290b2623f45804df98b6e37e410b46d38da612e29dec5a10b354eeec13802aa763035402753ab8d0e269a9d3c6f9095213329cfc4390aa14e761ad8d729ac353a424a84f31b211d466b08750a72f3284bbf53938b6e2a5a9c6d6b730354e2e32a860a81df) (ReplayFast.packedGroup 6 0x3bc31786f3002e19742e3890704320c84167934b0dc20f1c36b823d1d2e0be2370c2190c5e3d4c334865701de1bcc00b865d13c2171c38f8a73120e0b4c19082cf015e610454492e5215655141cd86e1081e440c69f8c468c5f03bc10f821905a60c84167865d015e195c33485c7002e1c3c5f6957126e23eec317845108b638140d395290b46041c56c8de7225d18be334821901de02bc5f693710b8e55c4387821f05a60c841678657308a18bc6fd96a914f118be7dd8017029e090486b8a891a7e311c89a9141224642f42ec8a7a815f195c07780170df202bc32e83fb135a18bc522827d0be317c4211462f8cae02bc19283fb01de1be438286690b8e005c5528085011618bc16a8b1309964d542324b1387f619a4c1e8f11002e26b4159845520265e64795950b162e062c7d68fb48c5f11840649233099502be07786f90e0a195c33485c7002e0b3c19082d30432087c32e83fb135a5b245529845307a3a64042866f015e11542d18ad92256505458940af810a0fec809891702ba06f40e080af0c5d2b063e8945e8caf0ddc077866902fa339c22f845b08a2171c320837b30360c8cbe195710e1e2a8c1b9801717da2b9436686cb07fe0b5418f8817079a2b049708085083a36b44c286572f12390a6d6c6cd002e536c91383c314723b221e6c2251f7a58fc1e64ce78cd2339a693c07b22d133ce12c907696c354240944ac981ea3d32077c6710cd203ba55ec1e3275203fa544c1e9297519be1cc88a11579198e6ae875109e607943fc8569123a249c95588cf11022f7c67998031a4d03be00b865d0cde03bc1fd817d06524afc9a1837e81df03bc22f845b3036069c70f46579aba379c60a8b5d093245aa077c17d01de34f419740ef81de19bc32b8aa5010a022c0be801724560cbc98e86633036387a331d52908aa2d8448b855102ba51644c981c11a7e02bc89a9145205200ac08895a48caf0244564815e81df005c07786630cae1c7c21940ef9512005c077860d07f626b40be81eb065103be544875d07f603ba544c669159219c400b8fb315120cbcbff931d034e5eec70f4a3996ee2c5c6d68a39227d2a2600b8fb30cba19bc230845b0e3e54643ae860d13c20cbc194821f2d660c547358c11143a44ec8b3903102322a22881cab72205350e1778d429f67198c32b86190e3e3ecaa7bca6f084939be73c85671cdd282e1968367084607acc218a0a95e360fc1974a73901a1d7a17ec2fd15e229caa71c40f21b5537626395b4a97f20bc005807ca90736645c084971b9548064c1812895df082457742118f1a0842114c2b504510dfe3f2837e8e53094c39450d98152480280bc01721b1086e00b821a9d630af450c40f181e2520a1cbc63d072d0b1675882c4933f005c4cf42f38c6e0bca2f6c6770bd9272e3fe89ca9ccf082480b46d98b1e1b624d8c2091361396e3f08e66803300643594dd5aad2396a577cdd52ded11162938444939f082c57742118b6608424d9c9b3139d15661de855886d7077c1b54c47988e448a69dcd3b2ef152ee0cf94f513aa05c48ef5485862643727dbcc870a4a32327a7d2b909160c540764e1f8b4648947db4a1d9e9e287470f4a458b7e29126f0c6911823104435d4c0d9bc2304460b8523181951ee58b83b51b49512e8a690351256446a962cb0b25891046208831a87ab0f5c1ea8ebd8fa654c2664ccc9167f2cfc5a28497198d2f5ebcc913b15ce536475e4b1396262f6424c8bd69f5b55fc7e94e059c0a169a5fac3a317a92cae1f496ca962f2cac5fa8499162d06467f78191031e3eb29aac0ad2467049c0154b1796562c5c5fa508d85ca423250ec49914391f7681d9121022e40ec3ee9152a34b51ac919819128f537866f085290a4a3792822c63113c540163de91668b3f167c8024fefa08a46940c68fee94971334b98956f2ada03b4525802a942b285483f45a78b4e0d3298cc6332daa508a179c2f32d254b76118966ca59b2b9cbcc47298e82297a0a7c5970e52053a944c1f924fb1e5c914524f810a263a915c1e924564ca40688aeca45707a4a07932929ea477e0458a348fcb1f443f250b5a6aa15ea552caa5085942ce0f2969aa14b2f34601835717c12d661ad835916b12d86990815f0116245a5aed72916ba2d841d28b1e83ab07543f48878a027103c34684889c1347648528e089f6f404c89d4ac986f605f422d8fb702ae15bc22f845105665f0c56483fb297d42968ed873f23bd2b061fd8ac0820f3f448149139227e041c89e4fb782fa0fec0be845b30360d9cbe1845f06ee172485293192d8253847db50a582fa116cc0d93d706ce5f0c22f8377214a10ac43b82f51f6f168c7db50a582fa116cbe1867106ee0b3c5604025a22e43d4818916f22763e1c1c38024a1432e8c5d384f3173d124643b87b709212b265649030a0273a7c6024fbd891a594ca424fb1917221e274fd16f0f1e45a203dcfdd22ea420c7c4807b22ad39668b78f8720fe43142dd8a96947740c48b7907f22d628ec8624e459c8a00dc01e8fbc9c8b405401c8fb08b3f53742cf4d4b83ea056a673c3fb02f931969158fde958310acc0d836710ee5d84721840d156e14548b449d3a2821cfc8a2417da9c603bc13c815702aa16fc20f82b306f60dcc0478085011637649b88dd126325b04551817d06460c7c0c08ac12ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195e6098b03160e058c24a8d6d13e24aa47b643a1a70652c4a808a970dc100960708425082a05249eb93b325be03141b9865f0c26182400b837f30ae6134b4f83190cc62a7418e83a1004a3b748678c13195a12545ae40e1818a0dcc1bb84cd09a214c432f984d2d3e0dec18c92bf065a39ccb0892bb14b64b7c009801514d65c5421d92a3055e3b7432b80e12849198e0278adb14b512c66528c28847b2f946c140e1982632ec279932a818b133406283190d66182430980e106ce400419640e186320b5c062c65f0c12133410f8221002e03140708acd25fe02b4ad584b128ee00aa070c0c5059a0c6423340c58632134416d845706320b6c00b865f29be0d9c1b982210c1238a430c84cd09a20c7410f82191d064e9c25880e103d2031411e40e18632537c741859d07362b8cb4f852105661a541a98017019200aca3b808501c2198c36b8eeb2212192c89a46d78f8a35743a88b5d09e612543c08bf08cc7198c36b48fda00e417c0c591dc8cc72e643318b5c8daf1b5c885862923b91f165c68d5c8dc3501c84346d7a3823dbc8ee46cb9f8a56ac52d465f86321aca32ec7c520f216c48a745e9804612ac0a844dda10a50248a744879d863ad2118c231282511d620692b8879b2d8c6b484991acd0c661bb818085f3005c015920101b10ad69b78f8483030dec01084dd05f20c641e6920b0f4a1e7c2e384750c3e5154ab48e951cbe3ad415a818088eb0c6417c87a50f3e008426e89550b8e005c21186590dee164c7df819285f30f3401097d309ba0c641b3930d0b8e5f34aee96cb1c163a348f989550dba0d4c17b983d06e62f5c21188171f7e0084320822d26d6139420684cb08c20be218cc3cd0042005c23a87d30fb61fa4a2a84dd24160d9c2af815702aa0214045937f084628ec2f4984d143a472c90e8487081a076490289831b3a0c6491245e9804211d41e684dd06e6482c3e987db0fd251541b3855f1476108c9bf808b010a05540ab80170bd2287490e8487081a07645178983258a5e222f4c15502ae134423083672416005c1968a4b0bd2332223ac3cd09ba11d4c2687832a2e0084045808502aa055c1b3920b065a197c9668a15139e55b223ac6cb079a008426e920b23e60d9cbe9930d1476022c042815502ae005c196865d2ade5cc4525956d13f2269c23a8cc9139e0b92365c4cd0cbb0f3401084dd241647cc1b397d3261a28ec045808502ae0cb432f981b08c217a432e465f8042005c50e91cb182217a409184610346501226ed2ef079b005c1e685c709ba1f8434286830d561b7c36792e12bdd13761e684dd100a1bdc35b86090cbd13761e683230b8e008400b86cb2d3e1b5c30486ad083e195451188fd0ec21be47ab95690162137236bc6cb06ce3bec045808502aa5a7c1e6831f0646171c01080170d6e5f7c26b87d70dc2375436b957117da4b84af78ccd18220b94094816f28091b5e211865509ae0d9c77d837301160214b4f83230b8e1b7401080170df2610c511840f0dad1b8686e8dfc8daf05540ab83530c82005c6ea8bd705f2116423087c31c062b2217cd6c905ca0be4b418f2b27ee062c77c46cb879a0c8c21686090d5a288c3b0838f28150f3633283cc8be32fac5f384f317c50f362f8808b010a05540ab802124160cb400b83cd0bd202c42308e110f8600acc3d80d88bd3482c00b82c505ca287c4eb43cd8be20d9c3308655011602140aa81572d3e0084905832d002e0f3405889cf08c23844ab684d1201e33321e6c5f106e60d9c3308655011602140ab8efb0042482c00b898f0bd24eac6ea83cd08aa423420f8a0b0cbb529466945e9865a5cc418a83111446182469f85e88caf2d145a184f3169117c621685f102921aac35685bf002e4f8c5458b008be310b40108367084a182435585bf0d5a195cb4f93d725be1974bc3931d063a00446e98a6f1216115421c85a31cf217c232ec0170cba55a475a8ec32995197675f87311a55195e9f18de28c5f49b465e45f1a89645e226ec2e519990f360d3920b09a237542d182e517650c6605b8ef885f3412ca85427ba2d641fc12c912a847b00ac0dac08513d505f6334817c804319c4010414f8ac2091a077d12d0ace44aa057c129037a0572035c02306320ac2010c65701de005c11e802100d602bc4d686d1064902be307823504f901ae0108249047a197405786570cd203bc2e382b3002e053c04881b504f6503c3878bed044a1b2cb548007048e562c035806726a6205c26e973901e21544228845928d6469473c414f8cae54a2010c23d0cba02bc32b866901de190400b862f0042053c228845b08be0b54a94981b05f226b448386cf0d96205c97083cd24b2390a17cc1a72a520b5414a848d0b2e2fb49a192e52cea28e42cf86e0829f008400b80ef0cd202bc32e862f0cae171c17c86f3120e3a5c2f890168043005c0778669015e1974317823d0cae171c010845108b6117c1ff814f0e661c7c4838a730baa404c36b8085034e4b9470185a3162e1b8673c91688daf07f455b907f22d62a1c7c3414f8e1e2fb4ab894710d96053c120925925c2606c721462f8c5e1bcc4f0462f97da4dc2010c657047a0acc33482f91ea6005c07785c70cba1c7c53980af0c5e008491594988c5f3d4c00b98412456551492c8c7685f308f4057865701de171cc1f423d8cae) (ReplayFast.packedGroup 6 0x13cc4d28447176a4a645d845e18bc24c5a073c5e101ce4c5c5dc40e786de2eb40cc810d09420e0c2f08b0f175e078c5dd83532e86233442288c9114e1ffc27580e70bda1e7491689a5088e036c0db8bb1078e0becc0f8877045a1bc48fc877f19c117861a985e106f62ef22f0c7d10d4e06645d784a117761ffc0868b0f09d617b427989a50bc22ed2250c611094218d2308d69f155112861be8199175e13ac0868b0f01ce2704b4f8bb910021e7491689a501b614845d884a1177a4ddc67098370dfa1994308927089432ee427984a117690df60cc8baf15560d6c5de4199833219141be9417177213cca488bb48c8b1914a188bbe8d5f0534ab180ec8c8b0f04275810d161e039c4e086452d3e2aa44098bb909e607945da81492d4a4c9451183370d5e2eac3098b0101ba1dec0818bb724362484a894645972607cc275810d161e2eeca548bb903ca17b4c4e84f317622ed4bca9299175a22445d544eb97661a9c03984eb176a13ccc208bbc8bdb159455444eb89d652dc3ec8bb30292191473485ed17765a7c5dc8aa9264a01cc0ad815f03e62ebc1a980e7138248b42908ce10ede4fea275c5ed17765a7c5dc8aa909d62ef45d98149264a5a94039810d161e10142068bb102b6057c0f98353175e0ddc5c98f3b245a2334290884511ea51b4b0480b1085e288c23445ed89d62ef45d980730ff21cbc5d6952d0fee05240868b0f038207cc0fa8baf17720d5c19a88cd119623d42f693b3176117b64a9810d161e5724bfe840507f617b23fcc14900e604345879301296e2ec420295c911ee233c0ad815f03e60d4c19a8bae8d4f60f45dc44eb97660524039810d161e5f9c3538723308e10145df94c517622edc2758bbb2b9223c448e8f3f1a962ee2275cbb302924c94b5280e709d51a9e3918d568c6b5b4c5c945e1a92e2ec2256c42f14b504ce36181170265111e90a8baa8303187421540e79382039c5dd8181177a39245d94181830204340738bbb2d3e4fdc5dc8bb1088e2c3a073c7d301ce4dfc5dc40e78d2a039c0c08bb1021a2c3c24b844781be079442086350201039e5de8bb317761f4c0868b0f03022ec424b937f01cd06063f09497088d039e0868b0f01be2ee45dd87fd0cea27043fc85210302253c2fa85e10c2a1a9c0738957016223d423d842f095a22144f6494f8fa61f841bd875e8ff35ac45c98bb90ffa043458781e50cea608cac0942d0bea37fc5d54181ad6204345dc87e113ea3384a8d83fb0301111e5da86850d221a3434487f9177213cc72a8bbd17762eac4e080dd2d622e4c7a98baf255e2ecc5d6844706de39aa3fcc7d326fd18d60f280b101be1fe43ed87d30cea1f844e084f3176a2ecc97094b72d4a129c202847d11e623c4670894f07f64e9470d8635236d210606f86750fc22104478847d080a13cca5b8bb49c3719d470d86410cca1a945dd49f58fb61f4c2908ce113ea2eca554cbb91c522aa45dd84991cab04345874e2987f62eca554cbb9021a4fdc3428e290c322ef472a841f2c36122421d8aa89c531a1408689c1085a108c048840d1c522ef4c04818127152aa64e086190c262ef472a808b083e2aa47144e55884a1034714c4f31769388e21c8465293e404c1fe87769c3f53dc2164e17933a123a702c62905251d563aa89e29bf739acb604de39f5e39ea548ca91286d36b6b9a83929b47200c51086591f85363e3fa8798973f17dc37249b993722e8c6478c7b094e195a4dcc9b90a52149464084a7191126e65cf8ba9094e29523d7c80529be1eba2b9c52b094e26e42b987d92cfd360e04192da93e709dc0af42af80665652156c2090b420abc15681f913e535b61678377110e35a608683189acf153c0d34d2b88b62caa07ad58b28d2091a02fc05f01e9339e88e8f7f04b641ca32fc1c90cbd330e0e4839c997716048324cad9f6a3d7412d8fde900f201c2a1866b28a532ae15682a90c76590229fc53f0f69329631387de98ef117c22e87b497d728546c783b517d5224e01183111ca91626828889320a21622609d6bb197d2bce3c78af322fd2fc68bb878d22f12f966558cc297c716cc2d5917c8afb16142be864e97af17641174b8d828605723dfc7bf0e8d2d8e1a491e927e92d0e02a8a7296273edc5d34b078622413a56dd12b22d6094c8624acd866630ea1f5c3eb12c52b2671192c080df081c037802a953b385c54e91ed0b6647aa54ec5ab0b5a47ba4fcd23d13f11f7e2d987de951340a483b913514b2444a543c14902b929ee01a9521269929ce9a68035257929be292948694d74c64aee4a4baa0644c2522c5b92b8d28c63ec87cf146128e66f48e3693af275c8484a159e4a0ec41d78c1694173a9c84385ab210908a6314822893f33eec2c94481802e0e74b46848093af42a412590e8935b1a5cb38492ba2a245fc88f892b207125e68a89409210d1f168a990f1222a3ac48a8465f839e04a407646578a4e14a464143a1a27e45e48bb911b1d6243e21bfd16d227643d415e8fc681c30a7416b40c5902a3cb2016c9792f9500964cb865f0c26182418c801701c2615c012841f010a022ca5b8f210056119c0508e5a804b03141b9837706ce133432f86130c12005c070837f0c420524c26969f0d2a0c649eb92df084a4ecc43b80251ce60cb4ab694410ca200b496c8e590742195c331ca3d1b45)) (q (ReplayFast.packedGroup 6 0x1cfc487882b20720084905490f8b5a4e6a41cc6b316e91b8e1f785f50dba043480680411ca2237443995d9204e0c6481c9037207616cc03188392056107481690310bae4e2434e873f0bfe24f449d8939121e24cc4a292e90dc640cc81a84c1097655348124839a01a40ec0208e5111ba21cc93a9028905715ec3c69028817308645cc4079805e04ac426884b107220ac03f80790492002444382b3017108a62db82289c5300f456f9553297e21c26f6c1192b2237b2305c871007a5e922d2c59d0b4917862ed860a8823005c2f0401f803e1042119c2d304650df6191837c9c47050c715479d80c61e726f1c3ef1bc5386e0bb8fa89a87019c6a1412382464362700c2450b2e081c2c5927d047d37fe0f3810d2165272e0f289ca95ab220456a4dfd9cce57ca105c20b1e9d169eb6385a69337010c4cd4413840e104a6cfc207237d3586279939c8db303dc6b046a99cd21aa22d2c5a50db1104600884109b07005c9444d6d802e539269ec20920e133868eb89d89447171c94e47e78d0a4d0c7a5840d292e1274734843b0fce1f9451186132a5531460868b20981f16d4aff8a729817150cbe84bf18b2610fc7414bbf8dfa5fa2494c9290e8d2ef62df9696832306447f78ff10316411a349c117222119fe335867f1c4918b631686928e974434233471fa24633cc8a0450383d20682219c1a725910756342880b0a820c64330865508a2117c22d871f2026075471184330a061d2a081c10326c2211a380c7010c2a1d725ddc033007a3dca5dcc7ff27992ede0c785670d3a303a5dacc0708c2356a4cac54b180d250e2e380210ce504b601b83f711ba214ca47800d025923e61b3832a91c34a544ca44718d3a11c493284071285071604b802f01fa0714b27449ba5ce4becb0944078bae238440e88f9080e17fc279849a976715740af43ed88de0fb25d8c7b12c2117b62f686b295ef03f457b44eb834e13aa5d7c1a701cd071646f881b00ae11c40e28408975b302cbd84bab9c022e4e5bb8b7528f63322579ce7115e62fc2587c45d227d18ae345862a86974ccc6ec834a960b28747e34b018bb61ad257ec00707860f141e08eab1d6a0cccbc18c3c8ed74cac75a430388be0c620b5c76b060605aa11bc23728312ab60c7936c9553005ca494a7b86f627ca0b7c1e9002e374ca7a91df25bd027e0f480170346069c96f809f02de010c51a49f3802e07a44f9815c93eb005c6088ab693e7500c4d749ed83d20dec0ae89c126c5013e1ff804e93af1eec4e0c01728050bce24482f309152296314926b12f9218e849869d211d003e3618203001e218c4528f02930b09142cb811e9303518c4c2497b804217724aac0b105bd1ab63ff83b906ae1c5ca9e83348d574b94855920e8183495c438883d10d2237c01c8627012e10dc9df80c109fa578a2edc61b0d5a2a2c08680210bb6221c30489550d5a1aac2df80171d7e164a2edc609021a00844aa86ad0d560c640af96111446176c3b0832692ab043447b8319129f10849f148f783a2070c0ae48f180160852449c18b01cd22460c7812e8dc71a742d5878b18a21b8a420c3672be9201e12d8057055d0da61b48d9e81d30814110821f052e03a483847f9a6a229ea3d8c10d00411e761398367047d1dfe924812e8ee302549118839128a3c2406083ad1c8d1dbe3b383ad27a11cc62da869d30a518ae3b894008bd35a9c2f4862a89931f4426446f180420b7a373c7a70f421bfc350861e8d4f005c4bd8c6e8ca7035c6b346358ff61d1a07fc1e301fd052e39884b90295184602a824d055d17b613a89f28bc30fec342840d08461224b5186130c12393a2c3c1b301f20652275c2e50b46039a252d09120d2275a250c8050b821e7c32986ab15fa4df2223c69d13010096086802487d341cc55690b887cf482c0af42358b96005c11a8dfd0fa61f6c3cb83e90dee1ec422d8319046a37f434385cb07d2005c3cb86f70fb61f4c3d8854908b61a3c403941304661e0c37b83290db62874189d14b22de40147ec4235846a01140af85cb063a35b437342358b96005cbc382350fb61e5c1f48313259e0ddc6c190dc846b172c9f79787134e224c2e593ef0c66269c0bb92cf1a7a007400b90dd0b0e135a119c5cb002e4c74024844707ce5dc431980a10eea08cc08684f508c22bbc2504233846608d4a428592888f012498e85cb07d25854086845f09ea118422384a1934e2c1417d43e98d0e5b2a1f3c10d08c2172c00b83e70f2e1bdc1f4444784d209ac21643e780925854914946f160a13d21bec95502bd0666137834481cf2ecc0868b0f09422eec07384990d4d039e2f68199175e039c5de835b0c69039e073837d1726187430840e789422eec2f08199175e1ffc0868b0f09d6039c4d28bb081cf04345878199175e078c2508bbb2e86233442284eb0bc2111c464887d01ce12945c99413044a0f9c13144a5821a2c3c2758199175e12845dd87ff0bc25fcc0db81e32e86233442284471192229cbf88bad0c2217d425287c70c8b0cfc11294128c23039c7a445ed81ce44aa2f0c10d161e1264bdd8bb881cf04345878199175e12845dd81e309d60d4cba188c910fa17845de838306de039c5c98bad0bea5fec1318bb1044a089ca098baa8bc304345878199175e078c2508bbb06a65d0c46688450ffe13ac2f08bb90bda) (q (ReplayFast.packedGroup 6 0x10942e292b1009208140648ae32d4e1174c14861905f32bcc51741098646024e1fd8024801f0dcc007821d05f220843ce83fb064635ec50b82b304e6001418e8093089e20aa049c1a70b462bcc602400f90420be450b85c504ea09cc10e8005063a0c8c1fd859b09921ed46b38c0b0a6e4b3c353844f1bb22a8c30f93332cfa1754b6182db0212509472194e10562024c007818b148d042608492048b370dcc2cd400f9fae3d747f18fe11f9a3f041f18627006216cc08b800e8b370be4139810907f609d44108a17009a171418e82050b36215422781a71a7e50942d18b1890ab081418e827304ea171417c804d142e20842cd83fb056620ac002459b87f635b495194891142187c2d0971f209e4f5c2cd482b9ba634fca128fd1222644e408b8ac4904309cc96f479d843a0c74a6f839c8e6316cc2dc91c885f31094139d8450f3a09cc17c821d000a0c7419187308fbb48dc6cc47c583be389a398c221056602143e290b70e62062c8de87dd125625244b087b68f8b011410292b3019200ac08887bf94e21efa3cec27302ae0dec17c8221008a087418e8323040a10843e2879d256631dc04283fb0cde34fc41047b78f1a16cc52e479d85f209cc0ab87c5008a1074210815506f604341108367043a0c8c102808507f61e74227981b0f6a0b6c35980ad0c7a205c01586a9160e56849018d3f143a38223cec3fb05f209cc0ab87c5083a10841bd810d05660d9c10e800506460b6c359882110561edc3ce885503163f847eb8fdf1fb211c47ea4855973a5e34601873f21911ede14a87b71a7e354c605873f143a45aa415d16522fe45748be847122dd2086bdf86b3104111c62d584709043274c6e547c5808a035c92747bf8f8a44d2321c11100550be6047864304e60114111858f110e001418e8323040a0554042815710422bec3df94c705f22654603818303de115c29c84b91e965a2c50e90989043529c75d47bf95f641240ec464386460c741398045110e190cb088005010a055c4c780e728ea062c398cfe329823f32321c21d064658441398887153a001418e936928ea27c4538818b022e3f32300ca452c3d17e60c58eb48bdb45147e88af7217915f63d88886800b001481c821d86ee043418c8021110d05ce5cb8bdb17b10016191903b20521e3410e8173000a16cc375935d07e905ce0b98005800a3eaa1efd2f513b2612c707417387be40ac0b98005064640ec814878d0c82108422781a70f6a0dec81b85a30e7e305a1efcf6d205605cc0028323207640a43c68641089e1ed40849031034e03f42d18b1e843b0c8c81d831d0af905ce191903b043a40a43c68173205e189c36185b30bf2193a10ec31d2049001610e845d000a0c8c81d902902e60c741ef8601204a1e342d986c31432407c321901c87bf0c8c81d817320520f7c50c86410bda22d40248731203a0b343dcc10d0ca11cc6191903b02e640a400283df143219042f688b500921cc480f82cd1e1a1942398c6c30f1a16cc321d23f0bf320844a343df864640ec814878d02e60c741ef90428bdb0c8c81d902902e60c742f682cd2036286481245ed800a0c8c81d90290f1a05cc2d9831d0c86193c4a389330bda573482145ed82e60c8c81d90290f1a0c742f686c307bd17b62d9864f128e24cc51b8a330c8249a437285f90bee30bc2f68cea8c87190431086270c52416c82c901f0d3a0284c0e944519d604349b391fd09e90876002821d0c4e40ba10ec32320760c7410e857d8d86409210ec173064640ec2d990290f1a193c4a38933043a19043da82cd146e28cc00292690dca15f4231460184ea4ad22beca170d6633ac2fb9036843b0c8c002903b205205cc18e901b0f1a16cc3148e47128248d4087857d043a40fa2bec6c31cad087656783872049028e8688e46800b028c191903b20521e340b985b3063a115c229821d07be1b0c75886eb12b625744a285790afa193c34e857f20424174002905287bf40f43989040843b0c748128323207640a43c681730b661b0c75886eb12b625744a2857d0c9e15fc10e90612046415c002ca0f059a00146f8421d84ea4ad480d4173a0520acc0b9832320760b1c7d58e73256216a481b4173864640ec3c682c70c860acc18e824904ce09d410e8273204a3db481b8fab2032043410186c3014217646fb8aef07be40ac22e8c07281a0bec0b988ac87bf00d41ef86008c8740a415e901a87bf0f7c2d986432c46234c46c886512662e7a345cf97057a3df22e5caa50b8a10b22c4c3bf10aa4a5a287cd5b0b1113a65dd901500623de210fc67905d9054e3dc87be8053005c27487e10d1652dc20a8153043e08848db80290b4a174c5b5415389d21a443f081c1021a054c17a823503d204346fb88870a1e4b820a9c37d09d21f84a5b84150d0e1a443ed87d303d207cc0fa81c3021a38d42e98f0706ce054c3ad85cb0b8a3a8c5d544e9838206fc17d922909d220ac443885f002201149c4928302be4adc2728e3690bf221c0f4810d1bee06fc9928c09257629e41b39255061658ea415d325002e088414c8d9f2d52164a371ce9705f5174e2cb96a90489071602b81c48b530ff481585a92736174c2e590390e7e20aa2e9c73f07fa40ac36e85f5201a174c72888d5103a217c80c8bbd121e40340208e5111ba21ccaec902704da1b8a487c269011e) (ReplayFast.packedGroup 6 0x93c020896303a321c446d97aa82fb02c470841598162381a085c10b0786070c0e583c71d6a3a540ac94232ab23b7c70a82c706fd056647b800502fa2554708410b860a0dc476c8edf02b20b4c0854159800a07440e1961102b10dc614381c30396384424380b1033e0b541b843058c820a1c0e181cb060a0b5c70891f701620dfe0cf837181ce0c762fc8e40860b00147208eb51d5e0c14755956f0dd20c847678f0b1dc90c1614386411d6a3b3475d85b5000e0f0c1e283870666045c64f8305155a0b6c44f8ed32446115c2648ec48217042c010427381060224015421d800e0f0c1e282531599080e018930a8267123c58b40cd8f421e9c2b040bf8ffe3c9a04dc59d0b420ac44d382fb03923ce203cc0ed091501d614382da801f00fc3004005801e00141f78202800b026c0078273043a001418e832300ea01e405f8a9d23923e8c8c7878f031e033205fc079043a0c8c03a85210f6a026c002800f04e60c741fd80bf0f1e063c60297c3110e1acc1bc8dcd1b9e45ec7c6911f0bf603360188132817f01e410e914280f301d404d878b00f202fc1fd821d064614843da800f0d665efc6e640bf87f6026c3c5821d064614843da8005001e0d4c0c78c05034e5f0c22980cd110e33543598b8306e20de415e8dcd1af2373c3fb81e3066a533ca088d07091a366a03cc09b00ea1e2c2d98005001e09cc10e831d00f2063c05f81170d8604cc92080311f3e3e8434e859a817f0c7488a4079a38e460c361924112b6257408789452c6e0e143c585b30a424704231869d0a8a1924159862925ea441a03ac07900ea2c3c89a4075817e01e410e838908ba45dc22e831d2236117404d832318ee02c403a82b3059a286487c40758512087400786b3013609cc002888706e2043403a42898d3a45a203ac78d05122e446758d8d075e45a403a8f88817f01e405f800f229d02fe00780bb88ba45d203cc00f00f202ec8a08005001e062c7ef40bb80f2026c002831d0b5a02ec05f818b0f1a0e249a3844f06fe3fa47f3869d0c4e19244a3893328cd0dfe002809b031616b47ec869d074102fe03c80bb226a026c2d6800f04e6001418e80bf1fca3d847fd8ff7022e00c4227869d0b0a3fd42bf9262817f026c0078273000a0c7401b8585017e0dfc34e80370b5a44fc22785ec86ff476422791d0817f00dc2d6837f017e56648c3437f9f223e644808e3924c902fe34e80fd1e2902ee04d800f04e60874002831d07520dfc05d91c91ffe3e74227803711fa47542c280fd012e02f4375883a8177001410e818b1fc101e61c480bf001e01e47ef800f04e60874002831d01763e9c8f88623233902ee0028037001e026c18e838b017616cc3c6813281774664227919280f302fc04d8273000a0c742d686a7006e01e43c682c7071602ec3458133232e113c8c840bb87161e3401b85ad02663e542278f9280f301e4139821d1f1901e610e916d000a00dc10e831d01fa01e48cd844f232a025c05d883b109e04ba03cc0fd00f20012353c21d1fc209cc18e86e5089e3fac3538f688dcb026c05f878d0b5a09cc18e86e51ece3d947af869d0c4e19244a386eb92662402372cfd9013602fc3c685ad000a0c7434e86a71fce189c324894910a204ba353c005017e026c018878d0b5a04ca05fc00f04e60874002831d017e3f947b08fff1ffa3fec08b8031089e3fdc2c28ff524ca15fe4a48851249902fe0078273043a001418e80370afe47948c68f9d022e47742c280fd017d15fe2bf844f227d15fe002800f04e60c742bf91db23163e6c311c0fd00f3045c03c45eda84a3c5489c458584e6087419182b3110e099c7c197bf0bda44ea2bfc3fb013609cc002831d0e7e15fc159888706f20434a128b808aff2b844a489611202461c932918487170b1c31380972462516c6ac4389801e080a04dc00f0136080e139842c81370874191917f000a0c8c04d820303163f8c002809b0406063c191838884070c8c8a2409b86464514191820301360e2622e91788137026c002831d0646448408b8fe300f203f48b742038f22080c10e83230a421ed41fd800f0d66373434e917c84070c8c8b7409b864609cc7c74075822e00c409580fb0d86045c101869d0f1a00c42d68849109a212c428810f128a20744b096370c921b941dd838b070e0e242bf85850c4e188c39a873b1eaa24bc03a809b10311a2e34e894b1e35166e7cb895b12ba25142bc864905660b1c345857f0b0a3d8c0508df089930af41c380991c090ea61d4818f0316402a1d4cfff031a478a1d0c78d0d861bac4ad895d021e2514b1b83a90af10dfe8c6818b1fd9033e067818f031a3ff2067d00923c1003e0078005063a0c8c20d90b706e6003c20d8323019e024c10e8d7b0bca171413a8273063a08141d092b3256227e41bf8d3e8743024c6bd846d08ce0e84c2589f925fe4a8cb6f81bd0aea15421d0c0931af634fc82887ba86ff035c16d410997f20e9c5e940cf8b8a003c2f2827506f6187a007c10904ea171400792b10566032406780d725660124139821d063a0c8c10284c90b361a9c212845308ba0fec582837f07424ffc737459b840a0c7413982750b8a003c02492b10192042426492b3043a0014191861f0bc652dc9eb93bd02221efc63b845d07f60be2264c5a11a950426191821d04e609d400789590212)))) (q (q (ReplayFast.packedGroup 6 0x4a8c1d0c085157d0e66c228d3f010a0a4a1c7ca850736035c69f4389802e400a1bfd12f224a3f3c81391110b5e062c5164371932244ca19ec141008a092408686b300425e1a196c5a920750c7600b80852b9600aa179c9832ae504ae08b818b02550a4e0f4898e84bf31048704141aec2097c1498140825b0634096429384ba0944864425faec23dec7c5825302830014bc04003870e16dc3c88629076e22fc460923510de0a4c0018216827b1ec48f94137865a001419440c3a9ce2764179406b802e164c158877900d5025e047841d06310206b4f889d026e0164bdd951703de60f404b8c0318022f8460287ef092e078c5f7981b26fe4a64b02848d0a421f443e78bfb17fa10bc38a808107a60d6c85280c317390206602876517c20ee404088cd118a230c43393c527b61a640b28bd5284253249644097826e0164bdd951703de60f40ee80971af237346e787ff092e366cc0d937f2c0a123407986910a421f443e78dc3085e05a45468cd5027a233446193db27da355209ecd790ffe0f4c9d7835306ae34fcb778d36812f60f404b813d286e35d209ec097026e60f424b94371ac660f409b8097286e4dfc09e93091972149c3b2816900b207d4a8b81ef091a10bc9e38919122221744b792991ade0504a178d3e82831fc40ee85870f321a644e8837e827b025c09b983d027a125c0a09605286e35c204bc13703ba0164bdd81f5307a020446488cd118a2414453885b012e04f424b814129ce58142028d711b82606c94c83b9076614846d985870e2a27446978357027e0cf441184e30d92388408e816711450506c1e98711b2504f6c1e98711b7d025e463894d119a230c42d88c52f76043404081690eca149c9e2972d301a10bc24694830fde025c5688d751b2e0ee41d9844908e652f44338713158d025e24f852703ba125c5578d6326fe0ecc55087d107ba50742c3803702324b840d58097027a364209bd51703de60f40868b1917062dfcc388b7b113a2d94a2b80e5021a2e0c58c810d06390396293876502d2077c46688c710b6230c4a68aa1032a4f142858d8f0232191c5624059aa2e07bcc1e810d026e2c645c18b7f13522d341b8867901ca2274c0d8b6528ae148429681df286e2dec46688c503560f74a0e885b2556191c55082eb05da00dc0898059106904debdd951703de60f4040889d30364dfc290852d0fda0e2409b8c0318022f845e08c0517fa125c0f186790eca2fbc356855b179a2fecaa88715173a219c1ad8504826f0e249bf87d10fda5eec04081dd026e35e46e68d071b9e370c24b8141275e0f4c69f83571e0e34da0a0cd9b0ab636ec38a8169151a19e406e81dd119a231446181bb2556219c96b876d104a136493d413783ba0e249bf87cf0fa21fb4bdd8081026e36fc6b88cff1b82125ca1b80dd0cf2364c46488c50ab6229c9558db325ae1c5414395411a9a3c1c6978357027e0cf441182ff2db104de0ee838926fe1fb40fa81690eca05045688d031aea03741d983dd286e507454681ab01fa232446688c7026e21f4461894d1a9605749e2850b089202441a98ddd158e31cc12f85d904c90e261dc83bf19e1050624b876503ba4dfc3e887ed2f7602040a08d0519ee33c42ad83b3286e507467e88c50d3211fa0a0c76502d2077406e8679028234fc1d98f071ac634942ad85591add050606e816903ba05046cc8ad71aee156c9d783dd283a22a40d58db9119a02d4089813d1186025c9e241418cf203743b2816903ba07d40a088c5286e358c2ad89d11ade0dfe2ac8d24828319e406e876525562444411886725ae209c9e2850b0e2a1c5cacf8059023623b40a04371aa2e60f40868b71170658145bd876506e2156c5bc4371b07a04345bf8b4d0cf20efca8b8b832f762e043f781ef1632020438a8867118a227418ed43716c90c165d280b71855054e0a9879485c72e046e587dd1aed0b165208c751a6a3524682421d877e24b210ac295073207244c04213a2d6175c8aa41cb8b6e16c48bd41c383d255220acc0dd1135042e2dd8e28812f0f8c04b881e800f05647578005000e397c085824f03963b62085ceb503863b940858e5f1c820564757831f1d5600f41098ed912c621c442885b1022e0854448831d1da6117470a4213929e042a0e8c42102b5070e72f8e410b76070c76c81cb15be182c767956f1d56045caa941cb821610841c741c39cbe390401e8007049e258c437860b12663b3c480956f1d5505f608686f082b30d4c47b410b800e0f0c0e181cb078a0f04085817d1d5e07443748e151c223aac0ac83331c823a54109893f1dca3ad41c38d1f0432327c76683af07622f2469087ab0345084e109807303a238540ac8e95000e05f475786e91d560ccc08582531c2217d43f487d7078a0f1c1e0808f263a087461e8c31164a1ac41c382e317723112109c17d1bdd0746003817d1d5e07441828ee506420b14058810b04a6070c0e5819f0426086457e43059d7600ec0be8eaf021616bc00387292ab624f2162c2b3058a0744058817d1d5e001c1e181c303960f141e083211d56067c75a831d06662f2c1d18bc8858b02c40be8eaf021617d41e181c303960f0477287590e82067c3b542138162070c0e5837e83a33aec01d80b10216001c0be8eaf04a6397c16281d1042505f675d810b000a05f470a80071cbe) (q (ReplayFast.packedGroup 6 0xade0d291630d66043415b846f19920c76227981a856f072c01e95d11c9a239a096c25f017a43ec8648029028204b48a7841d22b25e140d2845122c504b60149259021a0fbc18c40bd856e0504086802924b201cc162825f063a3be483d865d063200dc1fb88d7128a236448688dd107e234c91a832d012a48248e7812d2c4225f405e80dd0bfa271c27d42b7867a00a418e8ef9058a0d44870818d0282107412f832d012a00dcbc284511ff20adc127956121824cfc861435188b60cf6014831d04be0b648e792092f0a1acc34e83fb19a10c7600380290282496419e907b058a197457d804306390cf622f800702820434014925915f6097c16b94c708ba027a196d0b1049e41b212fc029067a5dec04d832d067a16b401481410e7e097c02182c5021a0d4483d939913e21e340c191cf05a219421a8c09b065a00a419e873f04be0b1422f91cf0f1a15ec4b0885111221174870433d8052026c0a0825f24b205540ab833d22f65e241628029210a00f404d832d058649d4437886d126625143db433d800e010cbb8813706730e542b189ce84bf00a4162809b065a3be412f90852f120bce0c5877f06a1097e04d832d0b5a0b140148ef9006e1cfca0d9785026e5e24179818b025e212c427890910de13ec27c83510ace134c12f9080865b00a4844921722f90bce0148ef9058a5e240c5809b20f60ce44f842e388ae41f204dc2c5013600f4171409b800e026c01497890282496450f82c502ae4214196833d111a0bcc77c850f0316261c073433d800e05040149259013642141968a1f0f620b7c179c141008600a484282c5002e0214015811105e64cbc83d42f3828202140218029239e5e24162925902ae005c22e82f321c25e142b786b3176d0cb608685ab06e2421a171c00705c6026c01497890282043492c8a1f049e0cf419681cb06e300846ea433d85660b0c446917a865b0b8c12780292f120b140a0821710d221c440d885111b62244870832d083a113c8ac91632bce5e12196c0291ca241ea171c007013600a4bc4814124b2287c1629063219200f42d8832d042e21c442882e3022e0c7c85c432d85660b0c44690ca85c70b140148e4b20c5026e014925906f600a4bc4814124b20b140aa8157063e026c870818f065a0bec17181c9180e011c4d397850ade04a42b384c517fd0cb6a0980170659026ea09801701360cb634392d50fa600a4086978526fe287204dc0070052496418f8141143e005c17d81c9065a1adc3e787a7073a0b8c02385cd098e026c38742e385f600a41719788865b0bec0e4802924b20c7cbc4832d25460b8c2e684c703990cb6003814118ae0bec014925906e6504cbc4810d143e055c00b82e3008e1734263845b08ba0bcc04d870f05be261cbc29517167e2fa2171c02902820b1483d865d265e27c4088818b03f2010c77c42c580523cdc81b4029800a00a215cc32d206d094e7e9818b226900a6129802921561b8a014c0290492050408680452c1e00841908253042a311cc2282b90dc60e3c56d86b313420e8a014c2b904a6504c124810d0052221c0108bf710722b6a014d5290282092412982b9282604340398371058a07044b880290d722fdc5ba92bf14820b8a162c141008a094c1628b8d1bd50b166238141008a094c0429529002e2f44b2282a1052e263c5fb932a8573094c9bf87d30dc5094e0a080450492005c0028253110e0ae4162833d03ea2e349bf91ff14690cf61248253110e0ae42e88141008a1074002810d002e2b6c0428abf29124a8c2c9848115820c841888daf17ee00acb0d8b74858b0b1435942b9858a1acc16282b92b4209240028c470282094cc228887083a043456d920d07f60e3c50e8adb04920434bdd95170ea22d7460a8de7092e44bc1ad8bde858b09242be825285730924129888705b6050412986b3000a2b6c124810d188e1744c228887008a107400b82b908ba0e24229981b07461c2c37b92b914390ae61248141000a311c1299845110e01143ae8bf7071231dc3a842538492050415c83a9000a0dfca948c47008a088c2c7875d17ee094c99581e9171a1d5a129c249000a0cf41bf82b902820114bc382230752094c5428bf70eba54a42c7810d06220c2ca2c82c509a2133425f8483150e06f40ce97c5073e13d456d8b930fb660b2129cbf70eba0924a948c47021a26bc995838506160f0414383c31d963b8c196825329162f3a1e1d397193a33045a494cf19d10f0676e939707f10ea6002837f06e10e665c08dcb0932371a15cc37f000a0504124839906e20214a948045002e1d745fb80c900565cc415c82c487330e6408680211f910e66002824902820dfc3ae8bf706e254a4022830b058a133408680850042439416d438f808a0e221bfc33d000a050402282490b9e583cc22838f07320dfc1d443b782521474bea43a9988e2b6c08683a90e1e60f478883a287530434bdd89f30747305494d8b5c86ff0e3c1248141000a0c8462380452c1e61142e7833d021a005c38586ff08462b6ca8b837f019216840ae81c1143a0e869398fb086ff092499a8a4106fd0e661cc814104920c84022960f11420e3c2e7810d002e1f643ed877d0b2617cc032840f0cde008454285128733050400b8045074214621c7c249028200141908c47008a583cc2280170d9a1be437b838f0732) (ReplayFast.packedGroup 6 0x32c1a987530e9a48b48b785210f16154c683424180b206040b0810d2f7634045a68d030932021c159842104825e62123cf5300b1090602c8181102a5494677810d169a0584681861d18665eec6808499000a6114895835519e106060868b4d02c2340c02c97bb1a0212640c08c33048200a4aa2836f26961d74190827a848310acb2980288303164402c408780b2070c2a287e10e461c841b880f5269e091c120808703010dc62a287e10fb204345a681611a060164bdd8d01093211ec30e874d06e230ccb088ef688f701642a287d908fa200c0e1859108f5151623e8d5700b111f60868b4d02c2340c02c97bb1a02325c68393f914f62f0223dcc331e3e00a20b0c0590c321acc02c880b0c3204340658021038619542f08383186622dc014405982c233c4c4b805882c301640b0969f1a0105860868b4d00b23414065816100b21aac08696d31102233447a8845119225946198d050ff61a545a680cb245a14842798cfd26861f9c67b80df134a51b403980b108fa0acc0108469085e11ec23c87c70cf61014aaa94b90856238c12085f5128a1d1c2a2815f000a3e9223ec10d169a1aac44088cd108a032c02c8d0509e633f43f38cf728da02c43fd89a500e6037c91688f5192e057c4ed8bc108fa176c0028aea88fb4d0c02c810d169a032c3f3842d085633dc1fe840501be50a423e8cff0cea148cc1b8d0682c3125467b87e709e633f202ccd05021a2d3468187f7308a33c402c8c970a8e0d4c1ad8357186633bc0489551028e2a9c6808bc1093258a49fc88cd1a0e248c32481608a8f016464b810d308a33c46818b4d0a8e340424c8d03308a33c40868059192e151c6808d05169a13cc67e83351196254c35689c30d46427467b85f518661034048842a8d5b340cc228cf1021a016464b85471a0234145a684f319fa0cd446689230fee19043238d070d5a17f46198b8f0c9304345a681bd03d22f044ed979101be33fc9e08cf68a8f04345a681e303ea151c9e5981b1a0e191c3244059b08a33c402c86b11a0a0d6c364809118651ac63698cf700b2035c0868b4d1a061ac46808499004261146788d05019648b4279852119fa11b4234949707fa10ec3f246d3821a2d3468186b11a02126402c984519e234142148c3301221b2491685212f851b260658353281d1ac60f780599a066114678810d169a1aac5e080211a0a5b4c61985fd0d5a341cc1283b31a02016489d46ad821a2d34681984519e20cd446689230d5a148494695171a011ab60868b4d1a066114678958519ee0cd446589531192259468287f72636340424c884709e61f1c67e8747292e1b7499846abb08a33c4682835306b6359461946a7ad5232dc4d98f068a8f0ec41d78d070a8e2f0205ec5f501791a860478b8a8a2f114c28b44b5805612d4574468ba592198a33fc3c92eea0ebc5fa46498a4214b4a0e8cfe8c47001416f4513843e4ab405f43df86ee188c1ef87a10f4e25642894639a9d2371a317c62f1679188e332855a87bf0fec20d83232a2e11a43a9831f28ba0f7c16f860ba96e33321efc2b307be48222fdc5b71cd917e6a7f90da8be7039c0ef81dd167917b63428f30800f001c33f45a9800e2bea2cdc00715f1047e003811e8b0b001c4c240a5800e02922bfc0070ea9128600384a08afb001c3734563800e1aaa2a9c0070aa5157600394548ab7001ca694513800e39d2287c0070da5066e003819a8a17001c5d04507800e3bc2282c007146113d60038e1c89c7001c31c44d9800e28a2264c0071c49129e0038a6c8327001c0c94487800e287a240c007148511fe00388e888e7001c3f54449800e1f0a1fcc0070ec10fbe00386a0824b001c09243eb800e15721f1c0070a0d08b6003822c83b3001c0ec43c782d229ba1e2d4c5094e5e3a1e1ca7123890b466df8dcd1aea0f7460042ad8de60d1a104cd3f227d026e0af80a10412010c2d09321055a0b3419280430142026c10486d1010a00ac1a3831105a10d1e003820926590b460508043041202140158127013604341e18073055a54a416880b125ca42acc0483c515d20eac1a38d5d16ba487c60a4347868e0f162a8845724b50d1e57483ab227d026e0af8091055a0f0c5f682cd15e217342e080a101aa057c1929529078a026c9868063068e210a1e2c0a1059a0824042802b062234fc8574339800e0ce21e1c0d705590eae73c94fb1b8614a46de42ad821a028415694c702bd0ab61d58e0d288a028406982ad2dbe0c4438785cf06490eae10483ab03d20f06a01815c8757043405094c730810ea617f86dd026d0c36806902d206e3db40e5880683a7001c0e941c39ea65aa49a5830d2a4a0ea40e185e7102a0eacb08836f065d0eae00380170e06241c04586ed1b05070e3928f07028e4d2c1b783310e66357c3ae832103860e8c891914120521c7c83b835f007a0faa1d1c3ab07450ea61b7815e8747039c65a8be4871f4214161917a86ff16342e285bf284e3ada1b8c00717650b16a40909f2a764722009c01305890d4637b87090b250cf600380a517a10cb600381e915e90b160118b6a84bf051c92e41a58a521f8a096ceb70b462eba014c25f017a04b401490852e9a0694abf907a856f1a54086846f010233220d2c0bd028210748ac825f005204b4ba6908521f643241629785034a458c15b845305b1))) (q (ReplayFast.packedGroup 6 0x514409483211c86287413d423b80c6174c0659229040e262c43582a1054a202c2c9823b08e60c92405c0453075158e4068562900f448c0c7912c8fd710840af472f819648a2138c4391e9502366e58d7506b65974639808d2aa23712046d65d1b9635d40a3835b18e60d4c5bf81e30ff61fac6db96890e5e4b74b368d5100b2089413880dd260a30041d281672fba023446287c10dcd1fae2798dca8fd313cc6db47e39b7e05a454647dd920e0dec3ebc75d0fab107c0af47cd80823daa295c03f007a3dda1e2c52b07891f1e0a4943e8f1f220c1f7412d85be04b23afc03d24f201f233fc05d150626d22bac8910f1e42d22a3d25322e913b601e82c32b050fe633f8f1c867b14143d283f908f901b6036810d0a8d01b6b4f95170ebe2ef4c0d846108aa01b400b857480db0434c0d852d00421d7c5de806d2fa607bc276875d002e07d4048808b17ee0cf40148ba71922321c59b8c2d2612325219ed6bd06791d7e036938d021a008433986312bba005cc0d84610aeb07d4045891702b913b62e3801700da545c3e397df2fda60a42ba88112fde2a2c3af868308b654240df84ed2bdd1f1ea8b810d00423a34bdd983d1e2519465f58cda80db0434c0d845b0632176ca8b80212f7647cc0368091157501b6a8b85bf0bb60084b6586730c6221e4c0d845b063247cc0fa806d01224b6a036c0212fa60764048806c8073151c010866106320ffc111845b07f6117c2ed86950ca200a47ee91752106431c2d880391b611dfe581962e8ca300a428a45478632116cc0d4327a70e2d643bf42f9821a0fec00b84210836012c2e1845308be151c17c973307b252dc9a194b91cb637dc328900115c60c9c1bb861e85f3108422e981b18ee117c17c47c386ce057a17cc15f06f60be23dfd4e729dd1ede43a810f12ce530a3ced1512056445483c87999d823f4a17dc6870bb60bec3cb86090c26005c372800505ae0a642c98c5710d61e6418ac315026d1e6634386090c26005c2c98e8f1e72072442086b88f2f010c02282de85f71a1c62b84210dca3a3c2ed96f5021a005c002879724ee5a7c40286130c12022c3cc879d063e0bec3ea8eed28dd0bee04580230f6e5424094884105f51ede04f80d902591e760128ccc8f330434b7a85db0d0e315cc4b86e5000a1e5cb4f841f29ce022c93b87ed084201cc74780170f3202c4b0a80d900560cb406d811106a626541149205157a29c451f914a8f33001475b47978dca1a1c74785db15c6552a372c15f0f2e1f447e589990bce1a1c62b80170c26022c37247978bb649da081c1e502051e56b8a92fc8f230ecc52442c9816e0b2499c888e8eff2cdc5b6835516b51de6aa988710016289a3b5c7a5045908de00b858b0b2a08da303c2050c32181a17dc1c905f51d862ed86b68eb32c0435b46e5ad523a5c4218593054a4e42153c227104e1f1c19f417b874605ec9518593054e5102326d47f0dc90a362a0947702be1784045828d171a00aa0a9c7f10c9a25940a9874712ee1f1cb9f464d8fe225444ba864c8eaf06f44d14755800a205403180e924511616b08815e865721aca3782fb05424cf42c2832a8b5b16b412d8e288e9b1cfc01e8adf2b2e21bc2c0893324dd1cee1fd8e0a8e6b45ac12e8f868e53480c11f47259c0200a238fc3a31e551aee00b86ba8cf72d8409b403380663dc2329c2292a1503068ee909b1fee2bac06091d08ae710fc572455d8142531a29dc43b2571136600b86de81970b840658796894316dc08b819e869f1e7c3d284a10ab908a68069039058640a2001cd670ae61bdc38f8003064a08a42a781e928ba4c4c6039311262a112408f80431086018c1a742298e3e000c19281e90ae61c2437b867b002e1eac9898c0726224c5408f92190cb2288a001cd670d420c0c2b9831f29a20d9c29d81e91ace1c2c38f867b0ca6060c11487a72626301cc3d8449097a000ca22940d0b2a4c343dd42298ae60c7ca68853b03d2359c385871f0ca6060c2a7974728ba301c26c8eef000747dc1148725210244f48b99119000643da392d1f70e6a1c9483b906d0e5241ca39ad143223e43f4394c387195d1c962db8725204a40a4001901a8e4b04640cf4229a10645c48bb90f9227e08a488d471f8cf6194c2b993491acd020e98a9313180e020a145c31f04f90876145821c8b130a2c2c44713851624a2378c28b13591bb614595408dd70a2cab546e985165182373c28b29291b96145886083770a2c0dd46d3851620ca364c28b0f991ac614589308d5b0a2c43346ab8dee1c2445c46a38d463aa483c46a3808200f4815467b8a9e22ea2b9c54f117615ca324c9991d1515ce6b3854f0ae61ed435083028ae70cbc98e88b48aa74bd49044547a8061eea2a2c18f033d00662ed8547002e006437985448a8f0434181454588be18640868135063226ea267c5c107f2164a23ec5c70f4a19640c98592878b15cc3e887cf078911ee2dc961f264623542c0893686e3022c576436f8bde437a123c24927024c748b642418f16299a0dac011003606d20cfc03d2fb2085a0c0c1e32fb505c600b81f9052e06020b7cdd302e205ba044c1e9099d020e00b808901060cb20c0c5a103b1058696f81e91552067a043c6550bc101660868087004205846818059169a5eec68084990302183430a824719e209040af916d00b2) (q (ReplayFast.packedGroup 6 0x80c8b781210836455402b9031064641fc86292a127261d7c8b682b30bb6156c2bf4121a06208d42108f87040645bc191907f0ea60924137861b218a01543af8a7f27260acc414916d10360c3c282827f22aa49fc33f84d322ce1b3c26289b729ba12ec25c817902420eda11ad14b048e41fc101916f206208d418f827c846b091c83f820322de09dc11a9031229600fc141884f0262570c08b9167222e44ec4489169098612ec20f94b92812266477b428391b23942123c203048e45ba13bd031229600fc101916f22d6526c46e88530576452c818907f04ee09f652c911684ef0a0c101831f22dd08d6101916f046a091e1238321222d091e8a597e3206108d68188f872296080c8b7907f14b2445c18f8a952255080e818820320fe16ec11a914b048e09f413b8f8714ca4a844f897992d424cbc0c182b3222e002c53e8a730022006c57380f701b109de1238235206201cc183916b04ee108a183c247046a452c101907f0b7640c436e8e512d4257e499788d3222e459c088881b15021b6c862841f22aa49fc179c4d30f2909f611a82032471091e1018246846b080c11a82478dba0cba11ac2351f0e091c89d4235840641fc818823504922b7c43789330dba10848b5873f0af60c1c89d4235840641fc2dd9031007a1b7411a91172276091c7c3842106ce45ac0ab873f1476506c2ba928122ce31048b44247a062080c83f86dd0b5a45ac17c82f31fb108d6101907f0b7640c436e8117046a213c428886f12c22b7c4b5954d12021ccc8b5842105f2170c9508aeb0bb64cca11ad0310406392c83f4203846a080c8a54235a27640c4002912b0e8615d48b4845b046a45b2101d03104063e1c018800522561d0c2dc97a713e24e64ad288dd001620c403e913b0f1a062c1238fd88407080c8629031000a44ac3a1826904fa452c77d85b913e249449cc833111ba22c489d83b306b909f610190c504d20434443802122da44ec818800522561d0c2ba878d22d215ec4b08851025e09460c582a4840740c4002912b0e86080c01f803722963f6489d857508ba45a2101c2031f0e0894002912b0e8640c489d8251005210845d8831322950946818800522561d0c89d857522d2080c7c38251025e062c7ec845d229609f48b58ab50627613c8b64251a0620014895874304063e1c425884f103a23649288a5f229610848b54203a0620014895874300aa094489d8313115e25841b0857b0766080a189ca2720610c3e22c8ae6860f3a7c3c6946485770c840988117222d0a9622e8fd885430fe4bba428384f648e213ed14b206216bca04907f000a44ac13e916f06424d6c88b427d8e8211ea13bcf87229609dc13692b72d42445a13bd14b007e17d486280290bb21cfca464235889e11748af838b1fb103360668bec845f0d4c0af41d3a22e045c124833303a63e1c01880550f6e29820e9d117044a0d4c12481d304fa41fc2108333022e452c53a886910e221d40878851060e1604000822e83a709dc8b59117066609243a2835f115622bc43a885100022f5a061c66b002e030c37b92b908a20c62061c8090dee030c00187a50f5619ac32c80171172164c95c85f903a6288c22c87210e1608d42d190a4846b44ac15d91ca83a71e7c3b5414f810a022c55f40f5802e03d472993d50cd619643d180170f5203d43d585610b260c3c09b40f59012116c23084550a92150c29b86650cd6196408681d3002e1ea43d187ab0f06053c23f84c91442143c1898a1d091a404c43c848901ea2aec20f809117ee00a4152414f88b611842a485370f561e0c0a78fd922de452c01d87bd22ce5c6488b86c30c01053e33888090a9e116c22a85430cca04340e987a90f56053c9a189fd1e962dd431683cd04762fdc1ad90af054208d20a7c6751012116c22a85430cca19ac08681d30f561484320814f050635946fd42a1a67642bc11d848d01e25bca141c2a106560244141842724ce562a195c73330625d5c9ca8326854309241ad802909220f320a7c80908aa150c332866b0cb204340e980170f521e8c3d582a1240e053c5ba8249092200a2150c5490a861994335810d0f560a820a7d20716ea1234078814f05060a968719756854337ecb58839883a719c40e9846108b610b4048920b1d7108ee58b8cc9075e0f3211cc6c1001d074e33281d283f337fc2a68be683a71ea43d183ef03a635949b841d38f521e8c1f785bf002e1eac30e8e6b0df61b54319863102be4c3420f8ef481d308e4074414b839207e479c83148027004cc22814a8027005c74b808500261f4c37185d3008e545cc0d856b0e1e27445e88b8d0655052e210841d0026205c00180850fa61b8c2e98e9724521f44a5b94e7008e074c0a587a7065e0a8440582950549074e0e98c09065d052e3718e972452043420e84211c86052c13d880b256603a42cf8ad92255052e09983cd16ea0d6c4039026802710741fd83fd008e10849bf93730026052c01486e30fc252dc7214013a6fe1074a73808507f60ff408680470842004c4438bf716ea09ec51d93891c85004e04280170476174c0098df5005508ee086802126ae3a5c00b9017019608ec9f6802306e20a84152cbf71aa50a86bdf8da51b95052e74b823b0eae018c011814326fe174c065922929ce4e24086870f05424c3497f8843071a052a150c5ef082e) (ReplayFast.packedGroup 6 0x1dd47a043b7829e4b6a1cdc72d0d4d0e5e0868b37092a490c6344371821a2cdc0a28ba7185a02dc1b88c87078e50c462e438f8a6e17b20a2c38f1922043459b814518e90e3e2b286a121c6015a1c5cc6910260c4a1c4c0d702f90516503814503d2152c3cd815d00e6022c042989706a60cb42818c5d01b602c44008abc853b3234400810d166e07941c4829d0ad248b448e892106a64aac90d93a318d24bb40398003174e0ebc1d28c2d189e4b6c97b92d1050e289461b429d8cca20140868b37140e1254634802d0d0a4c1c3d98ed107de153c2678ba708760ebc1d2863f185a0a746274389900a32340868b37274212541898c6881f3043459b83dd07664e8424a80f918d20dac63a841118fd05fe646810d166e0dc464a83b327421254634868508724ddc24481c9081a390cab1817e86e3199429b87731e790d865278c68868b0d141afc1f5295231d21a2cc91192a31745d38c8d304a043459b4333937e2cda165c3af016e0b2a195cfbd00510ca605096f886271a143b09242818f031c576430f808a057a09cc13925190c1e1438a508577187421642a18c6e18ec1f5428b931a15245df428387fa108a13fc6091e6909f647095fa84f70a741cd4079802e01e2116c803144208b213bc46508ce03d42a8426f900628844de40379f5e3ee401b901084db078c12840ab814e02ac0ec4141828227d402b42678ff61fdc65f42518fea13c454c424f99923ef401491aa846b036c0dd4213aca617ac24741d3871e4502099c521031a2eba090c1c13031004e1fd80128183448c043c7452281004e210801308be114c20e82130566450489b8057228611c489c4013810e023c00980210405004e04380c1083a023c21081d304260864009875d0c0e368419097e52156069c00b8e9726963d4c70b8121234606440994121834e28748ec859f0a2a2f841aa8bcc8027021c109821903a6030420e808f0842048400998292a564a94c008e97296e4d0490286d9046a34ecabe83211b4a18e211ac1a70322291a009c0c103a6021c109821908d217440094121834e04842cf8c028027011c00b82db002602b40428757136256847a8802b0b420e5c9a1904e8427021c101c091110d074e04385d1083a113c0e9880b0405074e043844f046a545c44e80c103a6107421082b30432084cbdd957d1481084e10991a2848f37a42d34235802e011c20e80870ba2113c06081d30652081c04784210d66287489d4213a352469c8cf84712341082e0148ab700ad080e7e8913700ae450c89c8ab32179074e02380870ba2113c060841d011e108410583211b4a1d7489d86b32905021e81480c1083a023c2108047002e021c19785cd15e2545c0e9820308b6113c1038b151439080e20e80c1008e0cbc04385cd15e2005c101820708a25d1c1234207a572122c36786d10cbd080e21080c1010e0cbc103841d2052074c2e68af12a2e080a0e9c12103a5081e2e68f2315e1021e81480c1083a108400b87332156081cbf281d30426117c2288489010e08d2109c421083a0304814873303a6081cbf290ab3012084c22984890405074e8ed909b239a074c01e9672842742acc0497e50e66084c11a82479d2e123a11ac1a72052023c58b8fef1996033c12c8091156d084e8ed909b239a074c7229672840f030421090ab08b6602422e82072f7e0b7c6684207883a030421090ab089e122422d980908ba023c5758081143903061bd80c100da001421086b32f7e606c22e82df1d6e3342060c091040e108409b85cd01821acc22f845b0cca1144ab881068183081c09b808506ce001420e808f0842030489d80290e522872060c5cd002e390cb9994b72ae21b3c3e887d90fca196429d87b3156e117422780c0840f0c7c023808f06ce02440428207083a5ccc2108e43227600a439489d30c71081e00b8ab1024e121c0154203811e28720e9d1db213609648d141bf82be005c1b84121a3461d148ed4057a062080c8b7823500ae45ac09081d3009a0df4191912b22761d140df8207098e1c148b4818f07122e9a103cc751dc23d4c53d9100837f08d4090805703a60134101916f064644ac39a841d22aa0df401483891d2e018c2e99389308a45ac3a28321222e44ec2519167098a13d44db81bf160e34fc7708d5283a7080c8b781d3063e08d4103841d22aa40c483f803d00ae45ac895827b0e8a59ca103c1d3040645bc18f815e83a7445c109812120fe074c862820322de08d488b8247083a018c8aa8047040e40c408b805722d616c401e95471c9609ec424884f068a23fc4379601042e459c15986cf250a264c1bd820322de1b3c11a85cd2ae207341b98003054244ea123d03120fe045c11a820322de13148b38213083a4554b0089031c95084e83f805722d640c4a39954683a7445c818805722d6093caa3412180ae45ac818824903a641fc0909547222d0486101916f00ae048414581d382424314101916f20620014895832103a50486090826704d208bc89541218492015c8b58235206241fc01e85b102423e1c89d896310e221444178891136a45a412888f0824340c401e824900ae45ac11a841d04da084c89587452b2d015e02b87eb0469015e11a820322de40c41918753084241fc274812100ae4dec18f85db222e45b408b85b717ba085c43888511c95015e11a84211f0e))))) (q (q (q (ReplayFast.packedGroup 6 0xcee0738ceb067632fc19fc1f306e62a1a12ac33f06a609541b98cbe867f07a4543433b8a52095215dc71919a1095619d8cd7021a2d1c12a8ca7027e33442798ce903ce20042b283d3245a23244628cc9114e4aac1fd82bb1856480c1538c9a8677159400b810d029233449168cc90633103435793b286230434664425589e6070c674421f84ba095419f411b823618c4010821d13c6108a10ec45102371224344802102361724695411b8d1a008400b83190236164c44282828237163c74680f5165503c634a83fb0042046c44e8ab7027603c46418499166103c692f80210a1a046c44e8311174605a47188b330d2a2adc00b8c8f0fe21d9407883ad189650ac2258c3518860efc33c80dd0ab231ec2068ee7093e5cb448a89191186225c10e40f1913a323c3f887650a1a2e8c1fd813b0cae05a4078842f278e245448c89111186225c42e88bd12de0d8497186dd026e0bfc9458c4b2856112c61a8c43077e087610e821f06761b4a078c50d17460fec09d865702d2296c24680b1019203540788195088a312c42b86dd11663d0c09b43118d2a046c44e8ab7004214341fd8499161a497c59c831114b610bc21d93c71232244446188bd12de2ce43b28b0d0a4a1ff41c08a63164e4b8c1d495148703005ca15844b16462c9410e87110e3a1c5c59780752d9e611c25489e109cd0c461fd80210a1a2c3492f8b390eca227471887fd002e02c406480d503aa298ca15844b16462c94078842f08ae4f1c461821d0e2e491403a40f181e2404c0158abf1c360c44a44806b0e1a04da0eac169088a543c36e885712225cb424f84cc8237075492f811a83ab008428683fb09320e04217971708c631645d1853103aa320a1c0c4990042143434a83fb01022adc62c8ba30276320c146925f191d0a36a1b9665278d07561fd8a5b08c602c42a483dd191d04ee298984882370084286811b010210bc5948b0d03be1a5455b843916622ca45868b3927e24f1c48c88cf2759046e59480210a1a2c341fd8a5b08c602c42a4853116720f7459840f798d650ec5cd40b5816a14c461140b59846152461380e71852279c61785510fe61d9405a8c2518a203dc09d89c9278e12649e189191856233c08d943709e6307c03a81f3051904ee0738c2f18a203dc05a8c251852279c217813b09324f0c615890b1d2e046e0ea811a827710bc6288c290fe6078429085691242486c09d8101299a0374610848d183104ee21780b10a4230a40f087f30ad2249c4679437183e02d46128a5b0c821dbc60e844b18360e0408dc4f300e902d62908c51016a037406f8c192532308205acc29016a50cc94693c3082230aa05ac169185207844f289e9123a2484488921b2e5a4f1c24f842f2496306c1de8a01023604ec7a58c21278610c4a6692ed016a3a821c0c521021a2c8409f83bd0eca30a43f9816903c2279c23f8a010356247460f9433251a0e040f993c3051a30aa23fc0dd01be30646108691091a10bc22a980923122722239c0170ae511965109330888f06f40bd442783de027c2a58d72878307a400b83c088330924392405f821a005c2d0808500be0cb21ebc36710850e7e1b38d28860f19e444b895325ae0c1cba042c78b2a106213dc42505f210aa119c02917ee01d2027c08b04f6013c04589d6836b479c09b417b802e06d209ac1750f8d047621e846681830b1c44940838106109c024810d0d66507c26b86b7026a08cc4088805000a536408e80d91b3a11841cf94ab074644fc0608c0c823b01240028017018d020e21396db084e0474359931d000a1184041411d8d061f4c2138049021a005c06c83d70b9e4d2419084d912be4ff4367817b227a444c8149141226a0474b0e43d7821a5b843ed86872d8a01246ce839f0fa6109c34a800507ae0e8c8149141228a44d48918741007e32ec2ab44278c3639ca1cdc39b1e0d0aee04882ba826702c40994159893205621bfc2b306fd0d162c58344861f1c9c2d2427b800a0c3a01bcde3006d01063be827a80670104019436d800a161200fc65b0c55007600e801e846f0db411b4417802e2fc2100c2011149001e32c8006869737441a542d585aa13aa1fcc5af088d0af615e877087d726e428a43978a0228e21c7c69b0de10e2e1e48ad486c307742c340e9800a03a21afc14716c50d2600b866e868b165ca7143339456378214ec0df1b2d06ce185834882ff10e47de41458ba61c3a07cc863212901d603a835f191901d60a2829d00ea03e209cca03286606cc4f7891e80eb0a7464a8145174e01d41c78c91021a2cdc61680b7299a0e2a03ac145174e0a7464a8565296604e4627817f19220ccc3b38167075a4a9c9c284990162190403a929282ff05fc0a28ba70272313c14e8c95056628245028695102619a41cb867c82ff0a740a280f998ba0d140a28565053a52cc64a80f9174d04e60a28565053a52cc64a8ba7027231741a280f981f205fc6434139940a28240a28565053a52cc1598361186e26fc59b8139192251340de8a0700425a2c4b992a30dbd0d8614e8c95028a1594a598ba728560a5462e83b3021a2cdc9c78360853b0a74648838f8aca015c08690e286e3126402b429d828a2e9c2b2810d166e0dc4333989718ba31d41f58c4f074a1524a6a829d119a2c4c4228773071e31a4a3680b114350fae63a83710cce) (ReplayFast.packedGroup 6 0x7d45e8410381be19dc081409398e607541b9809283ab024cc1e8c8b03aa01d40f984f3150e31f2049c0930412324c62d83b3307a322c29481d500ea043400b84f318fa05249d08319156d024e0498ba483db0fec09d41d583aa3d4c62d41d583aa0824649810d307a322c0f68ab700420fec286813b174a32141d98913045f216c4618f33278e02c425641ed83aa07b47888ba483db0824649983d0f22322a0eac209026a043459a983d1916324c0ea81391cc62e9209cc529027107560f68135307a322c1048c930fe6043459a81e5156e0fec09d8c851cc62e9418283b503a907b609a82091926043459a983d19160794320822f04a63214291827b283a316c40781ed07f635a41ed427b86ea58e2129c641045e0824a768673080635a4380422f826a60f4645820919261fcc0868b3503ca2e94182852913be53349f28c8518ce4edc62642158dfa200c145892507f635a46d142098a921c2cb6841d983be149473e41c59b8e0d6c638419d98c20d6c6cc419b97022d941ad8b2c83332904048822e829712643ff810500e6057a09ec08100ad034673f8e33041e415a034c2d70021017e0088669000a005c00882d705be066c343860900be204c18f8e8f00d25f0c008819b0d0e3a3c18f80170c12017c40982df05ae01a414c827f0df21b3c3e78215056608241d58517293101a600b829904fe1be410a82b308ba5264068814b0a15017e26780052ed1004600285db00d2017c2fa8011033204f4012969f0f5e015c086939f20a906662ed8619000a01a420d83fb15c65a7c30540118bb62b8c30c800500d2004420d845d07f660a43054011821a017c09985db0bea066400841338b52531a008c61b0022043402f80e3279e00142ed80690bea625c0998f2b004a4b220cdc6650bea066618987ae80bf005c02f940320a1017e3dd81e902de112430c816f0086004400285db00d2017c049c54b013d017e0f78017199a1f9c02f40118d0e0beca7080110d0e0bec74787ba8023024c0868225000a176c034861b00ae537c5718317033218bc34386b50fda004417d96f506a617d42f983d3119221f409680b504c255fc129841b07f6182a049c6870bb61ad440280050c36539c9c79413091a106c95b863d0339004634382fb29c21a1c17d80110126066a008c68705f600440cdd3d7245106662ed83368023176c04180170022066a049c2ef021a0284baa8343010618cc31d863d054601a447d848d00ae2b8c19b83170126142c23183fb20a9024e194871e8023043405097550bce005ca22801114fa066430180930652067609b96f50bce01a400b85c10b261b3c0e24093a3fa133c09b4011821a004457f80e280d304341598eb723ee01a4af994450d0e3a3c0498395033a0bbc53e81d903d2038a0ced1f71d6e0acc034801703370b8c13f4093a3ee3adc1598069288a57cc3438e8f021a537c35a839d23fa06f42ae815a80d347dc75b82b30c3604342ca858d0b3a0a84340863d11f6024c03483430d6a3ef44098d430452066c0718329048a4a7c231833113120e8c889913520ee3944469810f1d3a58c489e95092289066e75b91f701420acc655850b05f6118c20d83fb0e1e09ea049c2b31d6e47dc2ca861b021a066c071855d1dfe024a0cdd1f71d6e0c7c31e82f908c63adc0ce810d002e47dc05080d30b420acc3dd817b083e0bec19c82a90335024e34086b5102647dc0348eb7056623ec18f810d0652024c345406985663adc34091f711f618f4050810d074e32ac194855d08c601a409b43a785f61a04a7042e38b3a57cca2286b903924a8a034d1f71d6e0acc18f80690b3a1b34af9944519861ae2034ceb723ee170426c82b3063e17043a9950901422b8c30492e1084a01a496f9854826704f434a8133074e1a8c171907922a23e149c990be85c755fc84394070c4e0b8a1d3c313063e186c09983a7215e51ac1d4944f0ca625e40c79442875342bc00b861b013e1dfc5cc80e104fe1be488043a787d228f40b184b727064aa408b8aad2afe16d484343138266256209ec13312b204cc2e08753000a04b4a8482df1d6e0c7c09e859d038b1be40e242539d6e41e48158fd304a645447c292572abe3c6a0e2cf2b29be2b8c02b810d19aa071493b83132c5a4154657889d074e32e20e2c81125c2333209ec005006e3adc18f80170d2a09fc310879d2afe1b82099cd6908b604f40e2810d0042001422f8fdf21aa04cc81b41c58ea604342ed80210e76117c1ef413da2ea10847c480570836455c00b8451027a45840e2845f1fb904f63a98249069e176c09e42f78386057c04283a921560bdc74b8e008753057c0e18999075239ac17b43a98c1a057c0e180171d2e26ac48343a186be5512154d1f9055102ae0558466870346e419fc75d00e90cee2db976a861f0ffc187971e826b3344c1e813485770e8486d413599c62aac674813509e6335a09accd107f604345a3813519c607bc07381dd19a215c41e28ceb19ba149c15d8cbf1826094436e910e857704d415d8ce284ab05246a5413599a204d42a481350676095433587b484ab052412a84ef026a005cc2186590f690cee385813484ab04d400b87d10fb21f843958007260504d667582550a4214a429180e719a204d466e42558aca0524086825506760d4c19f8cbf18264e846648e972765)) (q (ReplayFast.packedGroup 6 0x162083d845000e37340698c011aea0ecc0468093012e372c1ad8d3306ce448a054c0d318021484294981b1b89001e04b94311aea372c0698c01011a024c1ad87c5119a23d40868b7f002e001ca8b8dc503b248b46df84f30a421dcc6db814904e252ac0bb8d970342037c0838141082a12d204bc0971ea635d204bd7bb1b8a034c60080a91b9a025c3c840a98dfe005c0e384651aad02360698c01021a2dfc0468135016e05e4054880d06f204e430e8ee12d020b4209cc0a903f605e2054c17906f204e46e680d3180204345bf808d026a02dc6e280a91aea0f1c6df8179002e1bfc30e826f1abd02a605481399b8a05e40698c01021a2dfc04681350f0604e404b816c81ff04345bf8d7514a62334422878301a6300405b80fe82f302340bc8dcb03460694a0b8d74834b02346e5817903461e0c0698c01021a2dfc09a80b703ba0f2452982d1119a21140409605053a04020d1c0d3180204d41da810d16fe371409c81b3036e35d442c88c714a505e66e580d3180204345bf808d026a02dc00b8dcd06ee50c46ba83af0ff65f74466892310b621140d18dc503b251b46df8d970ee6069429093c1295605e413992da834b37140868b7f01a630040ee81b70ad1068e98d80d3180204345bf85210a5e1f8a054d7a91b99023604694f31ae902360548591011902a61e4810d16fe06946db85911b961c540d188c9114e07cc0de80dd015201620f9c4f31b8906f62c88dcb0346232445388cd034a36dc1dc810d16fe034c60081dd2aa234cc09f94af03760bfc0b381691aa2612c6df41a5837a0e0c39181f3034a0f3c6e241a59b9a034c6008097034907ce1c1861d1e8d06f60868b7f01a630040ee8dcb0ff6068c466892311ea2e3c0de81f51b8a07646df81a7034a15a46e685210ee614740bb81a083b33714491810d01a630040ec852502d207cc50e41a381a61f1460040d381a605ba0b6d8451ae9034e0f78dc5000637343f9816d0a7236fc290810d16fe07940c180170162118406994030a16117406b80db026a05d40d98a1d1aea03b408883b120520944398936d226905d60f284e082db05b49798d7482db07bc6e281e90006068c0018dcd03de371408681e9143a05d453d8dbf02da4c446a8416d8a46372c0868b7f02da07cc466847682eb07a40ba41a3846236fc0bac175034508c66e6810d16fe0794a898927119e0f44be18cd0843b0bfc09b40979b9a1fcc0868b7f0766025c46697dc812f14a40868b7f0aca287400b821b06f636dc4ce821d1b7e3a5c04b421d8766216c1b0836a84370524c2340079b960434a8b8a1d038e371427980071e9636da0e3c003180250c46ba95171b8a20040868b7f0a4214dc6df8169151a334402b8a1d038e372c0f988cd1e76024c046888083e7230c2798db7081a3d2cb99842f093e14220e3c10d2a2e000c6008b7f286235d46e288010a4214dc6df8169151a0a8c66841b3836630040868081143a07cc00b935906e61f4c1e094f513aa022c60841b3810237142b38135038e02046e28f531b9606cc0db41c7876a50c46e641b7821a2dfc6e292eb1b7e069c3f441b390ae24440868565143a3d4c6e584f31b6e103477381a71e96127c98f8dbe834f04341388a1c828305040868b7f01161eec600852913b63734668867101aa11aa0d0c10d16fe09c46cb80df085e11e420281a1011610920d0c14909de1f642208017096a02142124177a686052400b83ff07fa50a43bb8c01295612d4294830f082a373421f8106811b043404640a9821a2dfc0db80df0152365c69981990c89050640087fb1b8a5f946e54007887610f400b84f31b6e05249a193b3081a0c3c980849d0d52121421187d9000e17043d641078a6e4d0c1c681c709de1f443f0800728b903fe6ba82d101fe581414e40a981ba037c02c82311b2d023603d8c0107920d4c6e5808d2cba1fec10d814716fe01640838dcd02824cd40d982ff015105066e69437118a4aac06e822505ce0a1c6e68cb71aa22a4417f957c820f086406e96a9046e078c00b839b0cda35441d281672fba2334462885b25560a0411282e705da0a1c3e082dd0dce02c4a2e85211e5d02a65488d50812f043490882e280f70d4c4f9406f851a5cb427f941c8073030c10e401b86ee006a010ced7215d006e0368057021a006c2ed8d69083600842bf855b043a0fec50e401b803635a422f845b034d006e01c810d004235a42e48005002e117c1ff845108b601bc12782e51baa2234535801b00460d040148141156e22e43688b2a80df04340108d69000a116c22f86650caa00e422883fb00de0eac9da82ab05a901be0378d6908b6117c01c800505aa043401080051baa377a037cd690cca116c1fd810d0042145489f98970efd00e66b4800508be116c16a82ef012e5afc6b4810d0042117c228865508b60ffc1fd84d7000a069c01c807b01523a040bb93b500de0eac693407b8a3a0eac1b3887700f5025e6b4845b1ad20fec04b9845010a022c0ab82ef021a00846b480170606114433281a10072174c9c484d71c7e10cc08342ef821a35a422883fb091a2872171d7bb14390aa624b92ec85471ec42cc42a18d321e14358423fa406019a109c1430251019e11f806704250a2e3d880c908d109ee44290aa84a73c1402b41bf83d24ca40df42098b6e1de4ba841d58116) (q (ReplayFast.packedGroup 6 0x129c05c404d840617440028421009a0fec20e808f1d2e1d5c009819b02e61c6c0ce805f040a539c10381a1868a33820cec005012261140df8321010a0814a8b81d5028a228405cc029017105cec2281a102e60fec10185d1009a00141908085069206fc009808f1d2e10742108205303634fcc0086f721b628720b9c04d0ba20244042820306420d240cd8005037e004c3d8841d084206748d991ad230246d488290270b56175c314838707ca46bc0d7980102e606840c791b0833b0fec10187b1064206740cd98450331068610187b108ba0b6a0cec5d11c6e0e5cabe844f28b9066e1018005037e004c3ab808f0f62108485592e52f763b847a998090a32357460a837116b904862b681210add05de1bb8e42819f033c830412d802e1aac19e80c2814b00ac0528dea80df200c03741298eba08ca07fc033042d025e04b97d281531a2443c40719a5a0d546b54041833603fc0544015802a17043a9804106ee15f4551870f098e0014094807101164ec2038c31f002a17043a9804106ee15f4a84801b000a04a4c1382d705be2a8c38784c70c3e17941b98b09021a005c2d0853d0a62115c03888170f1e4ae40428157029e0a542404129802a17043a9804106ee15f4551870f098e0c7c002810d003604a42a58133154904a6544816f1d6e1e74073957f201a062c7da40158252005436795ea802b027c0bb8015025217043a98041000a006c18f837706e61c2c1fd861f2d82132c2f19343033a0b5cc13812d0036118a0cec10d280a606c25f8a89102e4a1c1d1412d8082005c3a985c108a656ac97f80d52442183c0158085154900560bb8015038204a42e080d90d9e132c20d964a81b3005c15d409d9962403200ac5c10252005c04e801501161004ab1952d25be0d1413e409d8b821d4c0208b0908de04a4002810d002e006c1bb809f0c3e5b0409685d50bca02741fd8c1101b2194c3518111056604c453894b11092451c40d805d081105de002801b025904a609481770836108496f837730361d4c2e0831f00822c24002810d002e006c5518dd9025a405c0e690db2b5e0b5c8fb8cc900ad05de3a985c1008205dc0ab8377154905de00d8463025205ec1bb8041002e1d4c2e08aa31bb22a9415d808b089a166a094c7530b820c7c0208005021a006c0e481c1039e4f5c74381d1083e2a8c2b7846d013e073409982d70f7e017e50e8056808318240209829032e00143a9801b0b8201a4008817d304e017ca6f80d50252383438782b11bfa111c95141298df20fec70c4071a5be4f5c9d8801700e2168409440418022068437c84c72d3e065c2e087532a12186c002801b15c605f4c13805f25c203540628057063e043400b827f00820acc310969f033a065cc4b8695000a1d4c00d85c10346107c9eb82bb0dae0b14325817683475a7c0868017084a14ec04286430dae40a453888e483435a7c0ce8197000a1d4c00d85c11c1a1c3c2a880690022609c02f9479056106760cb831f000a005c3a9801b0b8207a404f95091c46013c0bd93bb0021065e00b880512be1d620cac63512d2389a0bcc1e303ce2d120bbcf97212e4e4c869416d8b3a10ec23a4141800a006c16f41398036188c008410783c6077c58e41058a56404207fca3f092a0712054c19d1ac501a600d8068812f37441a7407794f63d4c6b9800700ee353c5be8bff29d6231445988cd10b6059c6a281e3002e025c6e4951505fe02a49e483dd032a36546de8521087204dc38186f31172527c9ff840f0eed02a65ff80771a9e3d4c6b9800729d6025c6e488c7129a351405483f3031a40a2054d449199e02c45ff80771a9e3d4c6b9800729d6231445980971b9250f496940979ea635cc00380771a9e2df45ff94eb118a22cc0b38d450ffe005c37f8097199e512454693c90a42365405497e90c8208b4444869100b102a60038763035a4be4a5a8058812f1bfc0b3867118de1d8c10e839080ef2df47a98d7303c6005c003807705c627b45ff837b29fa2674698809700b2037405480d39d2e21e2054c21b1b6a04fc21c8dbd02d216442c48c70812f539c246840f08761f7203bc9ed17fe001c7a98d730ffe2df400b807700b20dec1db808d2992333c08280733081023673b92e480ef35cc3ff89ed17fe2df406e89db199e005c1bd897b076e37248e19489254650dc9f989e1119602c43ae92e50a320c1a037ce6b0eb61e4c1169330800f023404980d3180204345bf80971b96001c6e687ef020e1c5c1ac81391b6e04fc0a0816d1aea0ecca1b88c9119a02a4453896510b652bc03780b701fe5d140cb8077043e4b1c3a3406f820e04e46db813f012e372c046809306b2001c6e6816d01a630046ba94371192229c0868b7f118a4aac15380592a0a08aca5788c7129a22cc05483b30fde2b4c668806f2c2e35443b392d307e60c04947820080df02340498107012e372c1ac81391b6e001c6e6816d01a630046ba94371192229ca82822b119a230c08680a907662dfc0ee8ad11b7e4f1cb96806f158e09420b6c89d028304e46db809703e6372a09cd84501a630040038dcd0272371429480971b960234049810706b235d4a1b922d119a069c0ec8dbe8273025c6e5808d0126041c1ac8331000e37343f780d3180204345bf81f5113a35d4a1b88cd108a0204940952d00e6269448d8d972826) (ReplayFast.packedGroup 6 0x6c0b680f508aa3a3413d80d282db006400d816d00df1d7403787d5023505b600c85c70a0a030c1d486cf0c6205b471f43b5803219ccb658ea481870064377879f078e030a086c10d206d054620a83cf02a22dbc63c431b802a0be218ad4e7068109fe3a184f8803b4e8c1da827f0039004600c80110d6500760af801d07b60c54216401d80321504b4f801d199a09ac9eb890b085e625c3428a2f0636291c58580b724220f941f992eb27d24f1a1f9d5df1b810f96a1c8d7286371eec027843d05ed0c5600a8024803b031c13f815f002a09fc00e861327ae036200ec685003a09fc1f2800527620c5435d427f8d0a022c063841f26824d9418d8e97002a10ec18a827e87cb0f6c1efc421018d0f6e9eb83db26810f76c16830287b7106c06343d99e5635741bc8a57173104369238056820b078c11940338f9a00cc0824017802e477a04dc10d013505e60868178820f0434083412d821a04b21e8c0170a35029600b80a4879f005c2f4416d802e05b202fc10d00bd09ee00b827a80ef043403b42e3821a0b8a1dbc017076d023600b808c84a704341294215802e0852037c01700dd04ce0868132861f005c1874351802e0d4208dc10d023503c608680f0848f005c123424f821a093a103c017040d09fe00b827e879b005c29d41f9821a07e20a7c017029d030e08680c2879304342f943c7802e11f21e2c10d0c710e660868398865b005c19643bd802e4f721dac0170fcd0eb608696f8875304344a143a7802e385a1d1c10d20a90e8608683cc873b0434a41439b821a472a18dc01706350e5e00b899a81db005c0764395802e1f921c8c10d28090c9e0868326871b005c3834387802e3bca1c1c0172571038e08680e286f304345ae4375821a2dda1b7c01721b50dae086922486d3043490e4359802e38f21aac10d162d0d3e0868a1c82a3005c0a8434d802e37a21a4c01717a10d1600b8e98868704346fb4341821a2ada19fc01715d90cf60868d9c8677005c4f54339821a271219bc10d0a990ca60868480864b005cb8f4319802e1dda18bc0170f950c4e00b8982860f005c4424305821a535a181c10d298d0c060868b7485ef005c2d042f5821a2cba177c10d16190bb60868b2885bb04345a042d1821a2cf2167c10d16910b160868b5e857704345a742b1821a2c42155c10d16750a9e0868b56853b04345a8429b821a2d2a145c10d16e50a060868b8684fb04345964273821a2e0a138c10d16f509be0868b6484d704349024267821a2e1212bc10d166508ee0868b54846f043459c4233821a2c6a118c10d16a508b60868b66845704345b4421f821a2db210ec10d1661082e09289b6840b318c5cd8c6b07ba314a101d6791cc108067948ce4834f069c6448a55190507ee892907904ae3e120f9d14104ba3e0a0efcdd11bb24ccc9bc41d9a24a43b49f0913083ab189c46988d711be251421b923f09fa3c620e8c3fb000d073e19082f8832f031c049418d923a2772016c017003200b40cb8ed0818303040c693a0839b16ac017849a838f1a74c1c40398032043401c41a19b4a0cfa0aecf0100e301c41ac835b1a45032e00c93e6818f0064359406586da179c13585c51d2e4f4c03189990ba6032c3aa4041821a006401c80568033176c334801b00320f9c0ae80910859006600d815d038e19540d080190082005c2f080652ca638bc43b4065805201d43a284dc80831a8c32e9075225e44947e783f711ba21ccaed91228033071c0d084d702ba19543328661002e1a5400d845908c210b4036801900ca010c74b9075225e44948968e03018e242c6a383ab082642ea00cc46108b20064334805709ae057432a8661021a005c00d842d00da611403280431d2e380c063890b280a0104c2195fa838f006c0488ec68343108c0aec01b0bb63c3c0ae83fb0cd21994330801b110e2bc20aec01b1ac9026e6388c61092a2cb201cc3fb0136057401c841d023d00e63d8803882bb026ca8b8a1c823f006c0af409b8f621724b6584510036026c2448879083a2aea04dc3fb00da2872030d15b2ba2432a015c37b00564d2c0de97e5021a005c4f9817b0b2205740af81430292011c02684210eba42ac97289b715d2018408f805707f627d477083ab094a5514986836f05ee026c234411f80c2057c02381bd002e0a2c5e8406182be011c0de8421002e3a5c20e90ab091e2f44026802b08a6114405682d902be1644bf2810d05ee0e84105402b86f6068436885cd30ee06f4bf2810d002e05740af8e9700c2050c023811f005627b47a9808d00260aec987823b00ad06861bd81a102bd07162dd833a837b0dec3f5875d02be01340de84c7089e4b943ab851f083a0f6425d8324837b1d74263845b13e65eec2ee8550836f0f8c99b41b38dea3a320d6cc290c8e323a0d3c4fd2f5e29542928ba8834b421c8bf917b0e9a40e20d1c7ff04ce33020d0c4210eb90676142807483375f94c14937a82e716dc10b40b9869a3a6c1b4945d1c19023e74b82f50e5e5aa44cc405f879a41ac55b404d8406086421085d1000a01343ae87b1011e107402f82050d66021474b81290ba6380486d81472642094a02fc3fb00be10840028203059e1acc0868057083a3a5c3ab8205143a539c0d0848a80bf02440028757040606fca94801308420814a8b932103aa07d40a382970536)))) (q (q (ReplayFast.packedGroup 6 0x45fc0d2873f0052506c1b39173047e0c041ce84c13035017681c917b210e456c2eb801d2262015c038805d22e65ccc26a80830022022414085fd04cd022600881d1093217f46ed40838022024c17a849918f501c60f7889d3036545c22e819105be450c05e877e80bb173402b86cf098a06bc18f89cd00760e0c3df8453089e0b5201dc011069d007601e8745288d006600c804d22a1006681c83212fc6447a008c0c701061facc4b801d00320044233969f0c3201c4065869503661b94062815f27aa107c042808b011252dc8988fcf224e449485d826b148e0fd401d80b307c201740ff80b711a64f8440c90ed022202b463c401db12e00640088467003a3f14ad580cb0d2a06cc37280c521ae4f5404482bf03b10226b4f861900ae00740658d3b064e12540ae4083802204e2038c0c7009e27ca016c3271242249c90d88cf25da01c407b40258bde4f4a008ce3b0022031c02b86090c26108401289f32d3e00740218073005a032c00c8085312e06c43728083150a02843dc8dfd002e0acc070811107b2026a041c0cb00220074012969f13e6031c2108057312e1b9406281b327aa00b403980b10032022404180c9002e0444034809b801244c4add90268113032c00c91f705ae4e5c837406983320c9c69d9221092a01c41024025818e00540028011003a00641b382fb00d202140ab8155026e048c1944011ad3e03d40af80c7002a07cc01286090c26007402b8005005a032c21292df002236a404d808907a20eac25b408988ae0222008c1f3084a5a7c07a815f018e00540128619003a001406580111c3e4d3c25d80e3032e390a008c0f5005a5a7c0af80c7002a07cc01281f90aa21094304861309ca12cc08d80a102a2035400841f983e61094b4f80f502be031c00a8025000a0064564801d00ae032c04d81f909a610547448163096e0fc42b38b8883f3387c9a784bb032e038a07ac0f502bd07ce063831b02bd07c684390770f1a42220f2c45721e5065e159950b219a058cb5083e88317109c5f341498582062c6ac800d033d00268928f81009a3e040cb8057029200220ebc73705410526048814908ba0f7cc0d84530842075c1fd834f065631b20ebc453083a1084a5c94b70fa21f643f0855f091207c20a4c3df03ae0c740f28149083a13bc39394b924c21084192843b03e300a41a041e587f60d3c636841d29ce108401493d31d2e60aa0ebd075225237747e741918b9a131c0a24009832e3e0400491290322007421097df26be5a7c1fd83c4832307940f8844f03ae606c0c8835483e31074210806d15ba48ec09a844f087248bc09081d7175a44b20f2c45322520026210806d0c4e079407c90930b5610742178e2d2116175c20385ff11d624d421a881b001225b20f2c1e5083a10848978471224d07961618012832f01b4898416b850a07f40cb409586f63d2203ec67901ba1ff40f295c911e614a43c3402f8c520254017807d1d4220a4416923510ca0af40b58e0483934d0c1c6965082871bfc03681f08057055c01540af828602ba08dc019023506e60f9912283471a540d141b780362b0a0d7c5cd035d03ae2c680ea8367006457141b18032537a072c3b301c905be037939e825b0774164406b804601aa08dc319082d0416aa2947c81d716741e640c38f7627040b7404f86f600541a981ef03d20d9c1bb80c30c12007402b804f020a108417c81610f920cec9b180eb0006265c1d1809b03621b64135410580ae0074002806f004a03d49b182df08ce154c1d140f581ae0042061c0c306ee2a8c6ec8005002a07bc03781e902f6013c18980f5020a166c02b8997014e31e4a7a80d72be647dc1cd4105954603d402781ef03d205843e4833b004614d4666837f154903d60f784210836170c9eb805706de4f7c1a740c386ee0d9c0f48649018610842e196c129c1030e0f48367002a1924a0981ef00ae4dd41a7406980d21aca04bc3371bfe04140fc406d80da01beb69806f0f62006400d80c30366025c08d8f4901e9046e00c85c70e165b2a07ac7b10186006403781b3012e171c07a97d30ce6577439d831700ae093c08d87b10186006403781b3012e108c02b85c70036057c4f9808b010a0c0c1ee83911d2e360c16383411b4e106208dc01906fa171caee82e481eb030c385806e812f00642828307036e0f8c04b40c38f62006c1f3801b065d02a61a7832b06d102261c3855080df006402b834f00ae1ec400c801b00de022405480c307322fdc2df80f51d1a046c82297cd081a38fa07ac01b0f6201bc061801900ae0e645fb85bf0bea6114003816d07361904001865906d60cdc0dc83af081a0e54b9b86752fed030e00c80c2815301bc02b87b10032006c07a84551c16046c3d880191c16006c1cc8bf713c602a420f8aba81135b9c037984500ae1ec400c801b0732001c1cd812d17ee16fc0b681b906d6000c04483b4837317d400c80070c820cdcb1483af118e5cdc445867900b24e3c14382cb04d505b613784991ae504b600c87b1018704b4705406fb08a015c01c87b1003219040b681c9000e01dc1cd849904de079c03786dd0b8e030c1d497d304e611cc1d881b90eca09c2037c019003601ba0e4c7b10032006c07a84551d1a09ec24487d708aa006c3d8801901ea3a3413d887903925f4c23085c7070e2ed413b416d8032) (q (ReplayFast.packedGroup 6 0x4455140cb80220d02063c011062103160088c14816f0044b8540b380225b02058c01114ed02be0088304815b004430f40a98022205a052c01119f5028e008828a8137004468540998022362a03cc0111b0901de0088d1880e30044118406b8022344a034c011178901060088d7e8073004468d403180223442016cfdf003600042d5802d1fc63194018804d1f6a00f401c8fcd022e5534ab38960807300b40188fdf0022013400d8057036e00e475b81348063006c7e980051f6a3adcabf402d9fbe3d740168fb5195a16b474995471fc63f3c18f8fcc805b00440168fdb1eba3f7c0208031098a001c01c8fd880633d747098fd3006200147e740318062526c46a881d11b2243446e88310b5e1d1412e860509f626d403f8a8f0ffa0784028805309321ba40c3817480833f7c0188fe318ca00147e7801904ba11ec7e9402d80d201040168005003101a608c8fdf1f6a32b4ac440419fa63f7c08c961c805b01047ee80691eba00b47ef841b00ae3f542b3840a805b00440164069802210847ef802d805a015a020c011098e01040008007054a1a747ef8421002a057a032c07901d6539c809806a80bb004402b805d0032006c22e8c7715e6606c1ba405d88ba004402b8019000a006c00083fb08a6017400380a900720924842917d0422450202ec56f1d7a15b2015c2590e9900660088e9717ee1d7400c841d1aca021402b828307f601d401485d301b20e7200cc019041a1d745fb802a807300e401fc69d000100660088057003200b601c80010d3a0742015c1fd03390066842804d02bd003616b800b8016497c00c400b84320174016806900160b4c00082cd0566003481d878d00ed0036016806900160b4c0008019059a0acc268800d21fe454c2da803f27c24b2c46988d7246a237c4a280d708ae14f402b91652b3e124c24b8df30465003600882b305a60b3400c802d00d2002c26880010f1a0034878862908ae14f49188057229225041f68374801b0b4c000802d00d2002c3c682b3059a006426887df0c52189c0f2400b85a6000416682b3205245148778629005645040e7913500162bcc3ef400b800a43bc814800b083e019422b8f168017148489a8eb301623e0c2d9897f2b4a27c4469800d0016044c08a9235052229cc06e81dd0c9900ae2fa802b009a00140dc81a080570b4c00082cd21de18a481482b3226a00fc0154069826e00b60088019059a012416980b10b9e0c8c19087050df2035c0648071013201cc02682f7002e4c8408892211d2e02bc04b872f01b212ac1af809b15b234ec034802d051e50ccbc88de509e6375a04cc32302bd01c6191952880c3004460a8d5d09320de202ec04d003900ae1fc8056803300ac169800100320184038805d01ae115c008832100ae0d3c21c83ab229a40d488d80898b6a4d6a02ec01100e2018402e802b05a6000416682b30f06000c22b805706d601dc0c7914d21f200fcb234077a056406c2da80a280e30044030800700560b4c00080190b9e0b3402482b300ae0d3c34e820701ae118c038810d21f6458c8a78099007e07549654071800a1f52030c01100ba001c01580190b9e0124169845301ae117402b836b069e081c20d810d031e151a02ec011000e00ac00c85cf00920b4c02e845300ae5efc1a7841b040d017600882d300020b348778629205200ac15991350b6a00fc96580d711a6235c46f89450c9e1e0c02e913f075613f4abc913908720d3c02b405d8aa2115c27e9579227100ae00c804903ea0c8c0648348803b00140af4019827a0b4c00c87b52d86004422b8057069e0014069401981ae0b4c16682b30162007457984570031007600880072586035c16680b1180a09cc6e481dd09320074080817524360eac46594591aaa53acc228d78803b09cc06e80df00b24e3c6cd40198022001c00080570d3e14842a8834f28b2006400283d4803300441a7846f06d6001c0b68d3f2e8a44e441290ee80030074002908700024544abf8eb7003a00ac8bd8005210e00647c690390002454400a917f28120934865957f05662b244f896a10306447c0718a7c805700048a8802b210e006485394088057001400e4001803a001400c90870056439c8bd90391f1a00c44b1887110a220bc00089b4805700440159177003a005475385c300323e3454b90cb037a2c22015c0112072007400a917f1d4e170c00c8f8d0a42042c54b80570492432c2b3933303360fec03b401d82be006600880910056024c00e91512072006420f805711a202044698339062a206c40a80608033007401589790056024400c8005070100ae042808b0122007481c802b02aa055c02e802900e200148434071a2a2296488f92b7084501768a88005002a421c8bf8ac914b255fcad289f1223e0acc0888183150204cc052874a8057004481c801d22a2021404891310056107c46897e311ba447c439805d210e16f41258e3314e257e486582b3022245cc4cc85e727121b6c0e193370f29017681c801d22a2234446c890d11a6206c89897e3223e107c00c806522fe29a413f81270db60bca015d131207200748a88085012200fc8bd802914963ab4a4d87450032237446c917f10a62434a0d827f0ba604c48b984d302221e5200ec011084245ec81c8091010a107402b804d22b6421c2eb803d03960074898802b00ba) (ReplayFast.packedGroup 6 0x1db40b6850709961b7401387131b12018434c8152819f04f406783fb1ae5033e00181012705032e0658c59019e14f462a40cf8196606c62c40cb81260dc417640c18ef6072205cc7fd0cf203740ac8181108a1d144ab8846816319e448e8921124e4aac90d8953119e209c48d83930d4a07341e940af8c4a1d943b49268815710340a68017084902860108f808113032408e4087a86e233c1d987ff0772149ca0e81d704d9003600682da80570084005806d00065df40008a0b0032021cabf9153229e00ac81540878d46000c8068e5d210a422483c97532c3e4e644f885830b021af446c878b07f24194486838f031a13ea010c07300120084022c0032afd008683a800b8142002c0558323204e1a4c065400b8042002c05085cf064601b404487330156086474b804501ee49540df87572f460d7c99a8ab9028e4fd41a291f501d207d41a68443002e084c05880b928ba12bc0578d5d010d02be39980af06b608f43a280cf0be102c60139508815f1ccc3a284f317e642848a083a5189102b624c8745020501362118efb252101160108219008a028419180890e66002c026806d308a0b6c0568d3b2642597c17b40ad8e660c9c1b880b081570c84050408981420c84c2280a101120114010800b0b9e0c8c026806d037e1d5c055835f2696051c99a96a91a7a3a6c9fa91f52642091c2218017042602b4013945c815b04443878751205212bc33d8c0d078502ae044804d1df6028401080890646002c03680ab0de6020c014834705b502ae05080890646008474b800b0b9e0134036807500520b6c20f805701a60dbc742805e81130864010c0a10006046c1909611009a01b40008057021a00840448f5a81430284002961117ee028402280ad0446162c00296110eba01d4055804d00da01cc00180290002046c16784d114f25af492e82b90a425e8c99080e7198202bc67280c1243d02b605080052c221d7403982690006046c16780ad03523394bd490ad01ce080441b8dab193902b605080052c221d7400180ab009a01b40568ce52f8a046c66082cf19da60949ba80e6815b01b4a78853f0006046c32897be8157028400296110eba000c66940a9810200ea050c04d00160284002821901523a5c1108057010200ec085982b015a2fda054ca7b0546015cbdd816f0261028609b804d03d65cc426684d1014201140488085002e4394243829f052e5e8c0a38da71cca4c841108511023206d41ac853301510286005806d05b5027e06480aa8043015c00180210235012e001803f0235012601080568047000c08d4021807e453a00ec11b05ba125c662400f80460cfc1c84003803a0acc0248eb723ee0284007800302be008400a842c8007015c007801d00923adc8fb80a100020acc181800313e600540e9869d012229ec04f80930a9600a45f68840801f00740248eb723ee0284159811f001e008602583ad03d20cea007c04900020074ba786a3023e015c11480210586397483c81f121123dd4bd695a513e21fe49cc800f11ba044c0c480fb0e7a160c429813b0d324c9a010c04900020074ba7811f02be08a475b82b3226a0084544866313e229f40c180e2823f00740248eb723ee0284114800105660c0c0c1811f0d4604bc42788d9259641e41619134823f108402e4049825a541c037401d8246047c00e82b3000a3b8c774804926921ee405080910779007608f8123056600740399611000a00248dd902713e2060c77183431dd1047e159811f0122482a091c12d06a60acc0a8815d2efa1d741e08e971aca038c1a192b1025201d420c824313a24e3c0fa812282bb0d4c096804905663594b07415185660db20a1c04f02bd04b60a182b306da00140af820d056601cc022804d000a0244036837d0252088c3ae8bf7153a4cf412f97a30572435c19882b326d23b8c76e813713e20fdc14382ff061634e446e932b11624514096835d27322a44162414b85f201720a1c06d1d6d00be46288b3119a211448d9435005e4faa09fc11b0556126464c413b830a1e3430086d30d7e1af435841399f1e3db49288f84819701cc8138a710011020e0a189f32f76020c290851507f64912046ce9701b1020e0418c5f13e62ea406597bb0272024c11b814b185e283450887fd012e15a49d08b9913960edc04694c91871032e04197bb019604e60a18c8e8197024c24c8143046d020e4f9809300da5eec02b808318b2126417640838772025c04987f10f06032c10d808302720ecc9d788cd118a4aac09d825702a205fc9dc84392a4a30d462180010cf20374175813f0e3a06b437681bb050e1ab40788c4b02ca1d8c101415184ae0ecc04993af119a230c42d88cf07721fc432b8c8306c20944a0e81ab2e5a137c150413b8766024cc12827d07f604ec117821c8273024c5d1849905dd04663829714804f046437b870908ae1eac8e987ab0f4e1e842a18457004e113c09c41198f56115c22787a70f42150c01381190273064c21141198dee1c2409c40278dee1c2437f83ef0232009c09cc35125fe10ec76e80c700ad00460088314826b00440ef41078022041a02fc01100bd001e00880068263004417140938022024a091c01104a5046e00881348233004499b410b80220e62080c0110b9503de008834a81eb00441d040eb80220e6a070c0110715037e008836881a7))) (q (ReplayFast.packedGroup 6 0xe4112800300c60a4c02b8059004e016c16f804302360f24a8b97bb00961ffc565835b0ca1016e1248027000608940398025020a0b7c02581c30236068c07383c9074a2b2c783835b1965016620e806d113a010cbd181048087000c16f80ae80730074014400f801e01cc0508249007204cc1b980668073003c03980a100b600a40aa984500724c9442040398492003c02d8029004e01ac0138073014216a400b8111003600e4c0d805900e20034bda80032afe0d9c815887707f6010a02cc0730142006c0e585a9002e04440098058807300e422b904c80e300f400d81cb0002000c0cf821706ce063c1d9886d10ee251401c82890af101ae00780730142006c02d81cb005208942d480170222000c81b826310fe232c06b806b2afe067c8a7818f017501ae1e59577020d016e0078073014216a400b811100b501a6b98813680b7007400d820d002a2b2402cc20d0d46000c10b92132a15010e978803b00ad003e1248085001e096412590c90086016caa282450d1e585417b805880b7051c02cc24906a60214007825904964324001957f0ba6453c02d845d07f6015cc0d803a801f092c1a980430492083400e841f00da023c0018057001e032417b8059026a170419740598006007477d94ac801f0d4c1e080850086003c181833d072e029c06381f5113a2ae46504055850e0a5496b8030805f008cc228031005e01ec0f487b1004e024c0b0817b00e6002c04580210626166c06d805513ee09f202ac7ff299e4f6455e402f827a0154011984500ea009c0498031005e016411b82ef04fa03c43c8405989e6025c04980270ffe126405c80b1251a14840d383eb2a3a2e64bee855500b22ea2017d845012e015401187b1000201d40138093000600c40358c8f13f627fc5d183b3005e03c4034406b84ae07d4a54827c80ab01ac011402f81ba1ffc6d697dd0e8a16ac2fb94cf0a265fcc02a802e80d7497ca8b806981be015a011c003004601a4a8b96d318a20dc46144069b08a5b4c0118003004e31446178c2300ce039cc12983d1851019e53d807880b3024c24c928d09e614841f58c812d9a5ccc635840500f9010639c86970d5900c601896d3019500c61248030807311742114031b08a000c09e803100b2010401c8057093204fc78882b08073010401c8059042a009c018813d00de019c1b882a680cf1e44c1294370766124c466822f053607b415d40418072016410a83fb004e00c409e800319320a7468b81e31e222f0ca1b83b3119a231c4658845118623d44a68953008233e424b82a92b92030c039951e808301bc0f68d0f0a4e010201cc031027a01bc0138003019601641fd803919320a7468a81e30bfa0d6cac28cf91e2207b404480571786343c0558d090e2a065404386dd309a345a01cc059004e00c40018039047632747888bc7304a497c68e4039804e079c065835b1c4e00c4214805907f604f4037800300ae033c24c813f05363c440f6808900ce0ac415d80ab0a9203942798d0c806304f403780270006032c038806b0236038c03b8f3b06b62334491805907f63c440348031092a033c05280d900ce152401c406787f603bc00a84d0806320043c8979109e600e401880670135038e001811b027a01ac038806f004e015c24a80a501c629ec03440e381b20a8c01c40d9a86e0ecc4668059045e07b401840cf9dfa00a2065c0570126032c07880588197000c60c40c38cee23ba060c7810211023e0af808f00160cba047c15f083e002c0018615003a1d3c3a49345055a138c04790ea803b00743f540b7872a13ba00ec0b7002a007417c81b6816f005409b401d803a015c00183fb01d5007620d8003016e0fec00e40b78242113c2458a13091102bea7380c681470b9cace82e901ba19e4051409986b63b52046cced19820a3466f401d803a015a03cc07b00f2013c010814280f301ec03c802102bd01e60f7806f00f2012c02b407983de01bc0008183000640dc03c831f06464474250908480f340dc03d80030236068c01381ef02f20f4c466806f0002060c1dc8be3000a030c842808b010a05540cf832d022a044c11a4027827a009c07a8056804f009c1bd815f06f6022c03c81c1171a03b203cc37b074e107cc35875d0de60362033c3fb018101063b2972d25c6127c36e8576804f015c013813d013203d409e80790006046c037800707f6022405584f30081009e0138499043e000c168813d01ea01bc13783fb011202ac279822c80c3051cb54805b2f2a057c046870d257e002c47c4027827a03d406580031b0e009c1a98d3b2f2a051c6be96ab00b635843a1815f011a1c34005949c80b70ff474880d8804f04f407a805b282604f407a823f004e01cc3e1405b827a08ac01380fb084e025c0c58d87016e032c2fe8a9f153603d4037800319ea00041df867900b60894033817f104e5e546c088951132225c6be816910fa1c540dd82610d92136c2db85df015d016e09e8cf50cf208ac01380fd00e6000c65e80f500c23f0441380c9112a229c0b683fb0156016cb7f4061819604f467a802700e6089c6948d7300b7032c1fd810106ce016a013c13d0456032c6c385fd0142033c0138cf500c2089c1cf40618cf23b5443d8826804f055c0458427016e03d49dc929929ce123407983331b0235f420e859b024a1c540a78d410776) (q (ReplayFast.packedGroup 6 0x1c0278015003a015c040809702aa1ec40ab809f002e09e4013841f00e60d4c2fa800900a201a40544009805e0384464887d0095001e00380110f62003430b860f04ea005400e8365026e40040228049006e002411c8022800f004400a801d000a009c1a987b105660d9c09b800d02fa0a1c0128007008a00040248041002600dc6f68c0f0046533c01c402589a2115c01680450002012401b80091949007e9eb81f504aa141c8334011b08a00442c8801f0eba057c74b80830016021401485d30ac60254381802500ce016c02b823f0075007e1bd8011803e00441a99701005e00cc012c0292e021ec40fe80850116009402c982707ad007e00f801100f61ec41a98033009a014c3a28d530025007e008970100f60d4c3d8815f006600ac029870b003e004a008c031002200ce005815e80630014008c389007a00d43d8982702fa0d9cb80805d0022015c01887b100ae1e5c006841d07f6114c2e68065007500463d8800d02fa0d9cb80842d08560fec0098877005200bc01980111a7d01761b3805d085a3bec02b8017005204dcb9880de806b1ec401a802100d605aa01ad81b2e021ec41b3979f085a015c018cefb000200d402686a3009200a40e34011802200c201cc039006100be170802e804b0b840124009801207c2035c00901f1019e397803080c70b84258405b9a7a00c202cc2e12a890156a09803080a75cac0184051a9ce00c2026c0092109012e00482648093002483c404780120982022c0092019010e0049082808300247ba403d801241d201bc009211100d6004906280670a54018402d801241f2011c0092101007e0138a931731006601a8a0f0f16160cb244013801241da008c0c901aa0bdc229801f061e05da004c06d002600042db8003002200241068019003a005402040198046000c004820d2942008c01680190002000c08d8009041a11742298057021a377c02591fb09da458a016c20d004600b40088009003200546738cad1dae000c7ac800102e621c4428811b02560432016c001005a00740018011041a55fca858799222900b60018009041a3d64000802302e621c446d802d0066096c09c402d804600440048019041a339c52680031eb200040b9886f1266046c1208ddf089e00da011c023003300b40088137002a00a400c803d06c621dc004842a807b00b40088009026e00541068ce700520894873800d050e000c00c802700860e14b9580312ca60c3401e811702e621a408783090b061b143638df90ffe1baa021c019004e0834004802d002204dc00a8ed70052003414382df01ae609c1a982f100860de406281e3066a1ffca6788cd119600c4422895303ee0304a73836710ed010e00c8027005a00440048137002a083467390e70b6e3b5c014800d050e0b7c06b83530006545c37f925f0e121bdc04b80e1118a4aac02182991a7a0d4443b80cd061a377c08b854480870894018965305ce028c06d848e808303fc438885111b604e4abf950b2cc64452019c0032eb900b610682df06f60d9c1b980d5304e0bdc1a980030022002409b8015008200cc0688871105e056c0ed81f50032009c10682df01ae0034049800300120384a0488c51f0a00b4955805500fd010600c80930006117408697bf041e21c442888910a8e45a2016c20d2146006401380930ffe01d41dc8009012e038446488c5114e010c7c18fa31f4200b402040438c220ee400c8075055e5574028805303c653e45008c3b02ce2e52016c6250f1217ea00cc37700250046016801102960064016c31f00250066008801d0032000c008801d0012083400d81c51eb2085c438883d0022000c00d820d05be046c00e81c52f7e04340a4802c8023000c004820d00860924008801b063e2b2407f887111b639440b192b70849010e0018009041a004c00d803300020ad4104809c8073049c25e96172ad9004e004815e8023000cabf8009041a07ea004c00900460024a04801306ee0dec01780850126055400d8011009210741fe83fb007205dcc0d845d028100e69c4899f016d00de02b801b038a000c086803f007a00b47a29162802700240118011005600dc2e680470026545c00483fb03ea120c6b280850eae3a5c9bf97bb005e2e340a2820b0fa651c40b882fc806f004c0d48011001207d42418d65011602143ab8e97171a2744041802f02e20132009c07301420024009841d07f60244a9480930106009c03a802f06ae539c01b83271a7602b461f403781220024a5c8e4280270024a04801100da0244024809280230024048800f80ae107c007802f01020042007c37b011d002601b80030026003c0398009007201b405082592946205420f805729ce011201cc06d001200dc01c80030026003c039820d00b2010ca51405984920b64013800300e6266440a805708da119c0e1938f085e01e406380e70142545c296835b0119002601b8008808b1b2c0544037801e083400d82df0036092400080390006046c007820d002600dc0ab8353004e01cc1b3837b02e601e4434887101ce206c46d80bf119221f44538045005202f420f805704c60adc96595d1228d011608d8249044a4a0404c8cd92a0a32a201cc01300e60dcc01c8043008a453cbd1899880870964050403986e60026022801300e608347f980088027011c124841d00da003c039820d0026) (ReplayFast.packedGroup 4 0x6114004801d2da6001c0028049002a00dc00580010aca003402097a711b2243427b8367000600bc0138353006a00acba188c9114e034c022801f2d4252bc008400dada6000c0178027000e0d4c00580350056003a005c37b000f002401680012da6000c01e800b0046051c9904001801200742fa96d3000600bc013806f006600040068353000a0054ba18049159200dc46488cd10fa248c00b80350036010400c80430062011c112836716864a34ac2800700aa004a00dd6d3000600bc0138033001a0d4c007d743119221f400485f500e6012c007401786f6003600496d3000600b40af803d011e008c20f80572972005c03080208017023c004c003005e002c002804d00360022005c00d2a2e5b4c013815f03de002c026803d0e8a00a403a802519e500a6b69815f1db62034972855f0052020a006c003005e01bc01c815f000a003201cc003005e01bc005800c800f001c0314035800e01e2019c00702f100c600380b4805f001c08d402d800e0db2015c007079100960038a148047001c9cb4021800e333200bc007018d004e0038cc68023001c651400d809a002601f8056800f611400480910012004402b800d0b82001c010841f011e02cc74b848f027a017a006c0090016001c197400982be001e1b9837b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38142 : (runProg 6 (evenMask 217) (s38142,get4 s38142 0) p38142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h44 h74 h76 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3274 63),Z6992,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4240,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1753 100),(R Z5175 u42 42),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2670 u36 36),Z5998,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3517,(R (R Z7209 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z1020,Z4498,Z1020,Z1020⟩,⟨Z2015,Z5302,Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6228,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3703,(R Z7412 u94 94),(R Z377 u24 24)⟩,⟨Z1248,Z4718,Z1248,Z1248⟩,⟨Z2303,(R Z5490 u42 42),Z2303,Z2303⟩,⟨Z3005,(R Z6512 u94 94),Z3005,Z3005⟩⟩,⟨⟨Z669,Z3882,(R Z7571 u104 104),Z669⟩,⟨(R u76 Z1439 76),(R Z4887 u42 42),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2515 49),Z5743,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3175,(R (R Z6794 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3324,(R (R Z7075 u74 74) u104 104),(R u65 Z27 65)⟩,⟨(R u90 Z908 90),(R Z4288 u42 42),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1860 100),Z5200,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2700,Z6062,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3559,Z7254,(R u65 Z226 65)⟩,⟨Z1063,Z4540,Z1063,Z1063⟩,⟨(R Z2105 u42 42),Z5341,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2881 u24 24),Z6314,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,(R (R Z7500 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),Z4768,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2348,Z5597,Z2348,Z2348⟩,⟨(R u127 Z3049 127),Z6594,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4006,(R Z7635 u94 94),(R Z719 u74 74)⟩,⟨Z1499,Z5068,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5825,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R (R Z7100 u74 74) u104 104),(R u1 Z45 1)⟩,⟨Z965,Z4338,Z965,Z965⟩,⟨(R u102 Z1906 102),(R Z5240 u42 42),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3602,(R (R Z7311 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1093,Z4644,Z1093,Z1093⟩,⟨Z2167,Z5371,Z2167,Z2167⟩,⟨(R u49 Z2920 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3810,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z536 u12 12)⟩,⟨Z1369,(R Z4792 u42 42),Z1369,Z1369⟩,⟨Z2387,Z5659,Z2387,Z2387⟩,⟨Z3086,(R Z6646 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z744 79),Z4126,(R (R Z7690 u94 94) u104 104),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5095 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5845 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3238 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z7167 u74 74),(R u65 Z116 65)⟩,⟨(R Z992 u24 24),Z4428,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1970 102),(R Z5285 u42 42),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2791 102),(R (R Z6180 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3644,Z7373,(R u15 Z315 15)⟩,⟨Z1129,Z4678,Z1129,Z1129⟩,⟨Z2209,Z5411,Z2209,Z2209⟩,⟨Z2976,(R (R Z6395 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3848,(R (R Z7542 u24 24) u88 88),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1420 u12 12) u26 26),Z4848,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5707,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3123 u108 108),(R Z6720 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z762 15),Z4184,(R Z7727 u94 94),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5141 u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z5864,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3257 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3294 127),Z7031,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4247,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5179,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2679 100),Z6008,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u76 Z181 76),Z3527,(R (R Z7214 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1025,Z4510,Z1025,Z1025⟩,⟨(R Z2024 u104 104),Z5306,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6240 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3726,(R Z7436 u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z4728,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2317,Z5495,Z2317,Z2317⟩,⟨(R u90 Z3009 90),Z6538,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z683,Z3886,(R Z7584 u94 94),Z683⟩,⟨Z1453,Z4894,Z1453,Z1453⟩,⟨(R u49 Z2524 49),Z5749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3186,(R (R Z6802 u24 24) u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u65 Z31 65)⟩,⟨Z925,Z4298,Z925,Z925⟩,⟨(R (R u100 Z1868 100) u108 108),Z5204,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2707 49),Z6072,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3578,Z7287,(R u65 Z237 65)⟩,⟨Z1070,Z4548,Z1070,Z1070⟩,⟨Z2112,Z5350,Z2112,Z2112⟩,⟨(R Z2885 u24 24),Z6348,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z455 u74 74),Z3765,(R (R Z7504 u24 24) u88 88),(R Z455 u74 74)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u94 94),Z4773,(R (R u90 (R Z1337 u74 74) 90) u94 94),(R (R u90 (R Z1337 u74 74) 90) u94 94)⟩,⟨Z2364,Z5604,Z2364,Z2364⟩,⟨(R u127 Z3057 127),(R Z6602 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4023 u42 42),(R Z7641 u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1508,Z5072,Z1508,Z1508⟩,⟨Z2541,Z5832,Z2541,Z2541⟩,⟨Z3217,(R Z6884 u74 74),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R (R Z7119 u74 74) u94 94),(R u65 Z67 65)⟩,⟨Z970,Z4346,Z970,Z970⟩,⟨Z1913,Z5252,Z1913,Z1913⟩,⟨(R Z2774 u38 38),(R Z6132 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3616,(R (R Z7317 u24 24) u88 88),(R u102 Z283 102)⟩,⟨(R Z1097 u24 24),(R Z4654 u42 42),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2183 u108 108),Z5394,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2932 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3816,(R (R Z7523 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,Z4797,Z1388,Z1388⟩,⟨(R u102 Z2391 102),Z5683,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3099,Z6660,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z748 79),Z4146,(R Z7695 u94 94),(R u79 Z748 79)⟩,⟨Z1606,Z5115,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z5849 u42 42),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3242 63),Z6937,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7184,(R u65 Z127 65)⟩,⟨Z999,Z4456,Z999,Z999⟩,⟨(R (R u102 Z1974 102) u104 104),Z5290,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2795 102),Z6194,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3661,Z7392,(R u79 Z335 79)⟩,⟨(R Z1151 u24 24),Z4688,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),Z5415,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6400 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z3864,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u15 Z622 15)⟩,⟨(R u90 Z1424 90),Z4855,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2478,Z5729,Z2478,Z2478⟩,⟨(R u63 Z3136 63),Z6727,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4191,(R Z7732 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z5870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3261 127),(R Z6964 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3298 127),(R Z7043 u74 74),(R u65 Z19 65)⟩,⟨(R Z886 u26 26),Z4251,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1798 100),Z5188,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2684,Z6042,Z2684,Z2684⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3536,Z7234,(R u100 (R u76 Z187 76) 100)⟩,⟨Z1046,(R Z4528 u42 42),Z1046,Z1046⟩,⟨Z2029,Z5310,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3733,(R (R Z7489 u24 24) u88 88),Z406⟩,⟨(R u90 Z1267 90),Z4753,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2327,Z5500,Z2327,Z2327⟩,⟨Z3018,Z6563,Z3018,Z3018⟩⟩,⟨⟨Z691,Z3980,(R Z7605 u104 104),Z691⟩,⟨Z1470,Z4902,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z5817 u42 42),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3197,(R Z6807 u94 94),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z948,Z4308,Z948,Z948⟩,⟨Z1886,Z5209,Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z6088,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3587,(R (R Z7293 u24 24) u88 88),Z247⟩,⟨Z1075,(R Z4624 u42 42),Z1075,Z1075⟩,⟨Z2119,Z5360,Z2119,Z2119⟩,⟨(R Z2907 u88 88),(R (R Z6356 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3774,(R (R Z7510 u24 24) u88 88),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1341,Z4779,Z1341,Z1341⟩,⟨(R u102 Z2379 102),(R Z5634 u42 42),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3068,Z6622,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z731 15),Z4034,(R Z7669 u104 104),(R u15 Z731 15)⟩,⟨Z1515,Z5080,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z5836,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3226 u94 94),(R (R Z6894 u74 74) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R Z7128 u74 74),(R u1 Z89 1)⟩,⟨Z978,Z4356,Z978,Z978⟩,⟨(R u102 Z1956 102),Z5257,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2779 u38 38),(R Z6162 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z290,Z3620,Z7339,Z290⟩,⟨Z1112,(R Z4661 u42 42),Z1112,Z1112⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5400 u42 42),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3828,(R (R Z7529 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1393,Z4809,Z1393,Z1393⟩,⟨Z2397,(R Z5690 u42 42),Z2397,Z2397⟩,⟨Z3110,Z6672,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z752 79),(R Z4164 u42 42),(R (R Z7705 u94 94) u104 104),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z5127,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),Z5853,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7195 u104 104),Z139⟩,⟨Z1006,Z4466,Z1006,Z1006⟩,⟨Z1978,(R Z5294 u42 42),Z1978,Z1978⟩,⟨(R u102 Z2799 102),Z6202,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3680,(R (R Z7401 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1168,Z4698,Z1168,Z1168⟩,⟨Z2241,(R Z5457 u42 42),Z2241,Z2241⟩,⟨Z2994,Z6420,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z646 79),Z3874,(R (R Z7553 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R u90 Z1431 90),(R Z4876 u42 42),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2503 u108 108),(R Z5733 u42 42),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6738 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4212,(R Z7830 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5166,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z5968,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3266 63),Z6978,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R Z7054 u24 24) u74 74) u88 88),(R u65 Z23 65)⟩,⟨(R u90 Z901 90),Z4270,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1817,Z5193,Z1817,Z1817⟩,⟨(R u100 Z2690 100),(R (R Z6048 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3542,(R Z7239 u94 94),(R u1 Z213 1)⟩,⟨Z1053,Z4536,Z1053,Z1053⟩,⟨Z2050,Z5323,Z2050,Z2050⟩,⟨Z2862,Z6300,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z415 1),Z3741,(R (R Z7495 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1280,(R Z4761 u42 42),Z1280,Z1280⟩,⟨Z2343,Z5506,Z2343,Z2343⟩,⟨(R u63 Z3031 63),Z6572,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z697,Z3992,Z7627,Z697⟩,⟨(R Z1494 u94 94),Z5062,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),(R Z5821 u42 42),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3201,(R (R Z6832 u94 94) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R (R (R Z7093 u24 24) u74 74) u88 88),(R u1 Z41 1)⟩,⟨Z960,Z4318,Z960,Z960⟩,⟨(R u102 Z1899 102),Z5221,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R Z6102 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z268,Z3594,(R (R Z7307 u24 24) u88 88),Z268⟩,⟨Z1083,Z4636,Z1083,Z1083⟩,⟨Z2130,(R Z5366 u42 42),Z2130,Z2130⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6360 u24 24) u88 88) u94 94),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3795,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u15 Z524 15)⟩,⟨Z1357,Z4783,Z1357,Z1357⟩,⟨(R u102 Z2383 102),Z5638,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u44 Z3079 44),(R Z6632 u104 104),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z739 15),Z4044,Z7685,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5084,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5841 u42 42),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3232 63),Z6907,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R (R Z7145 u74 74) u104 104),(R u1 Z102 1)⟩,⟨Z985,Z4364,Z985,Z985⟩,⟨(R u102 Z1960 102),Z5264,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2787 102),Z6175,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z294,Z3637,(R Z7349 u94 94),Z294⟩,⟨(R Z1125 u88 88),(R Z4668 u42 42),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u44 Z2193 44),Z5406,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2956 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3832,(R (R Z7536 u24 24) u88 88),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1403,Z4827,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5694,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3119,(R Z6713 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z757 79),Z4176,(R (R Z7714 u94 94) u104 104),(R u79 Z757 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5135,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2598 49),Z5857,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3506,(R (R Z7205 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1016,(R Z4486 u42 42),Z1016,Z1016⟩,⟨Z1999,Z5298,Z1999,Z1999⟩,⟨(R u63 Z2815 63),Z6220,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z357,Z3690,(R (R Z7407 u24 24) u88 88),Z357⟩,⟨(R Z1179 u88 88),Z4708,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),Z5484,(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44)⟩,⟨(R u90 Z3001 90),Z6448,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z657 79),Z3878,(R (R Z7563 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1435 90),(R Z4883 u42 42),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),(R Z5737 u42 42),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3163 127),(R Z6757 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4234,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5171,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2656,(R Z5986 u94 94),Z2656,Z2656⟩,⟨(R u63 Z3270 63),(R Z6986 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),Z6995,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4242,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1755 102),(R Z5176 u42 42),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2671 u36 36),Z5999,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u76 Z175 76),Z3521,(R (R Z7211 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R Z1021 u88 88),Z4500,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,Z5303,Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6232,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3704,(R Z7423 u94 94),(R Z378 u24 24)⟩,⟨Z1254,Z4720,Z1254,Z1254⟩,⟨Z2304,(R Z5491 u42 42),Z2304,Z2304⟩,⟨(R u90 Z3006 90),(R Z6520 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z671,Z3883,(R Z7578 u94 94),Z671⟩,⟨(R u76 Z1440 76),(R Z4888 u42 42),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2518 49),Z5746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3177,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7079 u74 74),(R u65 Z28 65)⟩,⟨Z913,Z4290,Z913,Z913⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5201 u42 42),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u49 Z2701 49),Z6066,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3560,Z7255,(R u65 Z227 65)⟩,⟨Z1064,Z4542,Z1064,Z1064⟩,⟨(R Z2107 u42 42),(R Z5345 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2882 u24 24),(R Z6322 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1329 90),Z4769,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2351,Z5600,Z2351,Z2351⟩,⟨(R u127 Z3050 127),Z6595,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4008,(R (R Z7636 u94 94) u104 104),(R (R Z720 u74 74) u94 94)⟩,⟨Z1502,Z5069,Z1502,Z1502⟩,⟨(R u113 Z2537 113),Z5828,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7104 u74 74),(R u65 Z62 65)⟩,⟨Z966,Z4340,Z966,Z966⟩,⟨(R u102 Z1907 102),Z5243,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2757,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u38 38),Z3613,(R (R Z7312 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1094,Z4646,Z1094,Z1094⟩,⟨Z2168,Z5372,Z2168,Z2168⟩,⟨(R u49 Z2921 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3811,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,Z4793,Z1375,Z1375⟩,⟨(R u102 Z2388 102),Z5660,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u44 Z3087 44),(R Z6648 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z745 79),Z4130,(R Z7691 u94 94),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5098,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5846 u42 42),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3239 63),(R Z6921 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R (R Z7174 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),Z4438,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5287,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2792,Z6184,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z318 15),Z3645,Z7375,(R u15 Z318 15)⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨Z2215,Z5412,Z2215,Z2215⟩,⟨(R Z2986 u42 42),(R (R Z6396 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3854,(R (R Z7543 u24 24) u88 88),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u90 Z1421 90),Z4851,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5725 u42 42),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3124,Z6721,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z766 15),Z4186,(R Z7728 u94 94),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z5867,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3258 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3295 127),Z7032,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4248,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5184,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2680,Z6022,Z2680,Z2680⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3528,Z7229,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1026,Z4522,Z1026,Z1026⟩,⟨(R Z2025 u104 104),Z5307,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3727,(R (R Z7437 u94 94) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),Z4732,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,Z5496,Z2318,Z2318⟩,⟨(R u90 Z3010 90),(R Z6542 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z688,Z3907,(R Z7585 u94 94),Z688⟩,⟨Z1454,Z4899,Z1454,Z1454⟩,⟨(R u113 Z2525 113),Z5750,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3194,(R (R Z6803 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R (R Z7085 u24 24) u74 74) u88 88),(R u65 Z34 65)⟩,⟨Z926,Z4300,Z926,Z926⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5205,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R Z6074 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3581,Z7290,(R u65 Z238 65)⟩,⟨Z1071,Z4550,Z1071,Z1071⟩,⟨Z2113,Z5352,Z2113,Z2113⟩,⟨Z2886,(R (R Z6350 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3769,(R (R (R Z7505 u24 24) u88 88) u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 (R Z1338 u74 74) 90),Z4776,(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨Z2375,Z5605,Z2375,Z2375⟩,⟨(R u127 Z3061 127),(R Z6604 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4024 u42 42),(R Z7642 u94 94),(R u15 Z726 15)⟩,⟨Z1509,Z5073,Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z5833,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3220,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R (R (R Z7121 u74 74) u94 94) u104 104),(R u65 Z68 65)⟩,⟨Z972,Z4348,Z972,Z972⟩,⟨Z1917,Z5254,Z1917,Z1917⟩,⟨(R Z2776 u38 38),(R Z6136 u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z287,Z3617,(R (R Z7318 u24 24) u88 88),Z287⟩,⟨(R Z1100 u24 24),(R Z4656 u42 42),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5396,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2940 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3817,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1389,Z4805,Z1389,Z1389⟩,⟨(R u102 Z2392 102),Z5686,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3101,Z6663,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z749 79),Z4148,(R Z7697 u94 94),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5116,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2574 113),(R Z5850 u42 42),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3244 63),Z6940,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7186,(R u65 Z128 65)⟩,⟨Z1000,Z4458,Z1000,Z1000⟩,⟨(R u102 Z1975 102),Z5291,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2796 102),Z6196,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3663,Z7393,(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),Z4692,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),Z5416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6408 u94 94),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z3866,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z630 15)⟩,⟨(R u76 Z1426 76),Z4856,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2496,Z5730,Z2496,Z2496⟩,⟨(R u63 Z3137 63),(R Z6731 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4202,Z7766,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z5871,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3263 127),Z6967,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3299 127),(R Z7044 u74 74),(R u65 Z20 65)⟩,⟨Z887,Z4254,Z887,Z887⟩,⟨(R u100 Z1799 100),Z5189,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2685 100),(R (R Z6045 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z194,Z3538,Z7235,Z194⟩,⟨Z1048,Z4530,Z1048,Z1048⟩,⟨Z2038,Z5311,Z2038,Z2038⟩,⟨Z2855,Z6292,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z4756,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2329,Z5503,Z2329,Z2329⟩,⟨(R u63 Z3023 63),Z6566,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z694,Z3982,Z7609,Z694⟩,⟨Z1471,Z5057,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z5818 u42 42),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3198,Z6810,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3363,(R (R (R Z7089 u24 24) u74 74) u88 88),(R u1 Z38 1)⟩,⟨Z949,Z4309,Z949,Z949⟩,⟨(R Z1893 u38 38),(R Z5215 u42 42),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),Z6094,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3589,(R Z7296 u94 94),Z249⟩,⟨Z1076,Z4628,Z1076,Z1076⟩,⟨Z2121,Z5361,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6357 u24 24) u88 88) u94 94),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3787,(R (R Z7511 u24 24) u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨Z1343,Z4780,Z1343,Z1343⟩,⟨Z2380,(R Z5635 u42 42),Z2380,Z2380⟩,⟨Z3071,Z6624,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z732 15),Z4036,(R Z7670 u104 104),(R u15 Z732 15)⟩,⟨Z1516,(R Z5081 u42 42),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z5838 u42 42),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3227 u94 94),Z6902,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,(R (R Z7130 u74 74) u104 104),(R u1 Z90 1)⟩,⟨Z979,Z4358,Z979,Z979⟩,⟨(R u102 Z1957 102),Z5260,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2781,(R Z6164 u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3632,(R Z7343 u94 94),(R u102 Z291 102)⟩,⟨Z1121,(R Z4663 u42 42),Z1121,Z1121⟩,⟨Z2189,(R Z5401 u42 42),Z2189,Z2189⟩,⟨(R u113 Z2952 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R (R Z7530 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1394,Z4810,Z1394,Z1394⟩,⟨Z2401,(R Z5691 u42 42),Z2401,Z2401⟩,⟨Z3112,Z6696,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z753 79),Z4168,(R Z7706 u94 94),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),Z5130,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2593,Z5854,Z2593,Z2593⟩,⟨(R u127 Z3250 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R (R Z7202 u24 24) u88 88),Z141⟩,⟨Z1010,Z4470,Z1010,Z1010⟩,⟨Z1980,(R Z5295 u42 42),Z1980,Z1980⟩,⟨Z2801,Z6204,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z346 79),Z3684,(R (R Z7403 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1171,Z4700,Z1171,Z1171⟩,⟨(R u44 Z2248 44),Z5458,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u90 Z2995 90),(R Z6424 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z647 79),Z3875,(R (R Z7555 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z4880,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2504 u104 104),(R Z5734 u42 42),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3153 127),(R (R Z6741 u74 74) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4221,Z7852,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5167,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2645,Z5970,Z2645,Z2645⟩,⟨(R u63 Z3267 63),(R Z6983 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R (R Z7068 u24 24) u74 74) u88 88),(R u65 Z24 65)⟩,⟨(R u90 Z904 90),Z4272,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u100 Z1847 100),Z5195,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2692 100),Z6052,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z218,Z3543,(R (R Z7241 u94 94) u104 104),Z218⟩,⟨Z1057,Z4537,Z1057,Z1057⟩,⟨(R (R Z2051 u36 36) u38 38),Z5324,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2870,Z6304,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z421 1),Z3756,(R (R Z7497 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1287,Z4764,Z1287,Z1287⟩,⟨Z2344,Z5507,Z2344,Z2344⟩,⟨(R u63 Z3036 63),(R Z6574 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z706,Z3998,Z7628,Z706⟩,⟨(R Z1495 u94 94),Z5065,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R Z5822 u42 42),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3202,(R Z6836 u94 94),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3376,(R (R (R Z7094 u24 24) u74 74) u88 88),(R u1 Z42 1)⟩,⟨Z961,Z4322,Z961,Z961⟩,⟨(R u102 Z1900 102),Z5235,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R Z6104 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3595,(R (R Z7308 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1084,Z4637,Z1084,Z1084⟩,⟨Z2133,Z5367,Z2133,Z2133⟩,⟨Z2912,(R (R Z6362 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z529 15),Z3797,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u15 Z529 15)⟩,⟨Z1361,Z4784,Z1361,Z1361⟩,⟨Z2384,Z5648,Z2384,Z2384⟩,⟨Z3082,(R Z6638 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z741 15),Z4046,Z7686,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5085,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5842 u42 42),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3234 63),Z6908,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R Z7149 u74 74),(R u1 Z103 1)⟩,⟨Z986,Z4366,Z986,Z986⟩,⟨(R u102 Z1967 102),Z5265,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2788,Z6176,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3639,(R Z7351 u94 94),Z300⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4672 u42 42),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u44 Z2198 44),Z5407,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2958 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3842,(R (R Z7537 u24 24) u88 88),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1412,Z4836,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5701,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3120 u108 108),Z6714,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z758,Z4178,(R (R Z7715 u94 94) u104 104),Z758⟩,⟨(R Z1657 u88 88),Z5136,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2609 49),Z5858,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3254 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3508,(R (R Z7206 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z1017 u88 88),(R Z4488 u42 42),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,Z5299,Z2001,Z2001⟩,⟨(R u63 Z2823 63),Z6222,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z360,Z3691,(R (R Z7408 u24 24) u88 88),Z360⟩,⟨(R Z1180 u88 88),Z4710,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),Z5485,(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44)⟩,⟨Z3002,Z6454,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),Z3879,(R (R Z7564 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z4884 u42 42),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 Z2511 49),Z5738,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3164 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4237,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z5172 u42 42),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2658,Z5990,Z2658,Z2658⟩,⟨(R u63 Z3271 63),(R Z6988 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),(R Z7018 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4245,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5177 u42 42),Z1765,Z1765⟩,⟨(R Z2673 u36 36),Z6000,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3522,(R (R Z7212 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1022 u88 88),Z4502,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2019,Z5304,Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6236,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3719,(R Z7427 u104 104),(R Z379 u24 24)⟩,⟨(R Z1256 u26 26),Z4724,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2312,(R Z5492 u42 42),Z2312,Z2312⟩,⟨(R u90 Z3007 90),Z6534,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z677,Z3884,(R Z7580 u94 94),Z677⟩,⟨Z1447,Z4891,Z1447,Z1447⟩,⟨(R u49 Z2519 49),Z5747,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3182,(R (R Z6796 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,(R (R (R Z7082 u24 24) u74 74) u88 88),(R u65 Z29 65)⟩,⟨Z917,Z4292,Z917,Z917⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5202,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2705 49),Z6068,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3561,Z7256,(R u65 Z232 65)⟩,⟨Z1065,Z4544,Z1065,Z1065⟩,⟨(R Z2108 u42 42),Z5348,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2883 u24 24),Z6328,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R (R Z7502 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u94 94),Z4771,(R (R u90 (R Z1335 u74 74) 90) u94 94),(R (R u90 (R Z1335 u74 74) 90) u94 94)⟩,⟨Z2352,(R Z5601 u42 42),Z2352,Z2352⟩,⟨(R u127 Z3051 127),Z6596,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4018,(R Z7639 u94 94),(R Z721 u94 94)⟩,⟨Z1503,Z5070,Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z5830,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3214,(R Z6867 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,(R (R Z7107 u74 74) u94 94),(R u65 Z64 65)⟩,⟨Z967,(R Z4342 u42 42),Z967,Z967⟩,⟨Z1911,Z5244,Z1911,Z1911⟩,⟨Z2764,(R (R Z6128 u74 74) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z281,Z3614,(R (R (R Z7313 u24 24) u88 88) u104 104),Z281⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨Z2170,(R Z5390 u42 42),Z2170,Z2170⟩,⟨(R u49 Z2927 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3813,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,Z4795,Z1376,Z1376⟩,⟨(R u102 Z2389 102),Z5661,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u44 Z3091 44),(R Z6650 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4138,(R Z7693 u94 94),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),(R Z5847 u42 42),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3240 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z7177 u94 94),(R u65 Z118 65)⟩,⟨(R Z996 u24 24),Z4450,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5288,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2793 102),(R Z6191 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3647,Z7376,(R u15 Z320 15)⟩,⟨Z1142,Z4682,Z1142,Z1142⟩,⟨Z2229,Z5413,Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R (R Z6398 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z618,Z3860,(R (R Z7545 u24 24) u88 88),Z618⟩,⟨(R u90 Z1422 90),(R Z4852 u42 42),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2454,Z5727,Z2454,Z2454⟩,⟨(R u63 Z3127 63),Z6723,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4189,(R Z7730 u94 94),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z5868,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3259 127),(R Z6960 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3296 127),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u1 Z12 1)⟩,⟨Z864,Z4249,Z864,Z864⟩,⟨(R u100 Z1796 100),Z5185,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z6034,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u76 Z184 76),Z3531,Z7230,(R u76 Z184 76)⟩,⟨Z1027,Z4524,Z1027,Z1027⟩,⟨(R Z2027 u104 104),Z5308,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6260,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3729,(R Z7440 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4751,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,Z5498,Z2319,Z2319⟩,⟨(R u90 Z3011 90),Z6548,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z689,Z3958,(R Z7586 u94 94),Z689⟩,⟨Z1464,Z4900,Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z5751,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3195,(R (R Z6804 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R (R (R Z7086 u24 24) u74 74) u88 88),Z35⟩,⟨Z940,Z4302,Z940,Z940⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5206,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),(R Z6076 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3582,Z7291,(R u65 Z239 65)⟩,⟨Z1072,Z4552,Z1072,Z1072⟩,⟨Z2115,Z5355,Z2115,Z2115⟩,⟨Z2896,(R (R Z6352 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3771,(R (R Z7508 u24 24) u88 88),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),(R Z4777 u42 42),(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R u102 Z2376 102),Z5630,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3062 127),Z6608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4028,(R Z7653 u104 104),(R u15 Z728 15)⟩,⟨Z1510,Z5075,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z5834,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3224,(R Z6889 u74 74),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R (R Z7122 u74 74) u94 94),(R u65 Z71 65)⟩,⟨Z973,Z4350,Z973,Z973⟩,⟨Z1923,Z5255,Z1923,Z1923⟩,⟨(R Z2777 u38 38),(R (R Z6142 u74 74) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3618,(R (R Z7319 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1108,(R Z4658 u42 42),Z1108,Z1108⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5397 u42 42),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2943 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R (R Z7527 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1390,(R Z4806 u42 42),Z1390,Z1390⟩,⟨Z2393,(R Z5688 u42 42),Z2393,Z2393⟩,⟨Z3106,Z6668,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z750 79),Z4158,(R (R Z7698 u94 94) u104 104),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R Z5120 u42 42),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),(R Z5851 u42 42),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3247 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R (R Z7188 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1004,Z4460,Z1004,Z1004⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5292 u42 42),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2797,Z6198,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z341 79),Z3665,(R (R Z7399 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),Z4694,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),Z5417,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6412,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z3868,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z634 15)⟩,⟨(R u76 Z1428 76),Z4857,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5731,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4206,Z7767,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3264,Z6969,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R (R Z7046 u74 74) u104 104),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4262,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u100 Z1800 100),Z5191,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2687 100),(R (R Z6046 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3539,Z7236,(R u1 Z200 1)⟩,⟨Z1051,Z4532,Z1051,Z1051⟩,⟨Z2039,Z5312,Z2039,Z2039⟩,⟨Z2859,(R (R Z6294 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),Z3738,(R (R Z7491 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),Z4757,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2331,Z5504,Z2331,Z2331⟩,⟨(R u63 Z3024 63),Z6570,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,Z3986,Z7610,Z695⟩,⟨Z1490,Z5060,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z5819 u42 42),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3199,Z6814,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R (R (R Z7091 u24 24) u74 74) u88 88),(R u1 Z39 1)⟩,⟨Z950,Z4310,Z950,Z950⟩,⟨(R Z1894 u38 38),Z5218,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),Z6096,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z258,Z3591,Z7299,Z258⟩,⟨Z1081,Z4630,Z1081,Z1081⟩,⟨Z2122,Z5362,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z3793,(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1355,Z4781,Z1355,Z1355⟩,⟨Z2381,(R Z5636 u42 42),Z2381,Z2381⟩,⟨Z3073,Z6628,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z734 15),Z4038,(R Z7671 u104 104),(R u15 Z734 15)⟩,⟨Z1520,Z5082,Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R Z5839 u42 42),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3228 u94 94),(R (R Z6903 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3425,(R Z7131 u74 74),(R u1 Z91 1)⟩,⟨Z980,Z4360,Z980,Z980⟩,⟨(R u102 Z1958 102),(R Z5261 u42 42),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),Z6172,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3633,(R Z7345 u94 94),(R u102 Z292 102)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4664 u42 42),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u44 Z2191 44),(R Z5402 u42 42),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2953 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3830,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u76 Z599 76)⟩,⟨Z1399,Z4811,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5692 u42 42),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3115,Z6702,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z754 79),Z4170,(R Z7710 u94 94),(R u79 Z754 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5131 u42 42),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2594,Z5855,Z2594,Z2594⟩,⟨(R u127 Z3251 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z147,Z3498,(R (R Z7203 u24 24) u88 88),Z147⟩,⟨Z1011,Z4472,Z1011,Z1011⟩,⟨Z1981,(R Z5296 u42 42),Z1981,Z1981⟩,⟨Z2806,(R Z6208 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z349,Z3686,(R (R (R Z7404 u24 24) u88 88) u104 104),Z349⟩,⟨(R Z1176 u88 88),Z4704,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z5460,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z2997,Z6428,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),Z3876,(R (R Z7561 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1433 90),Z4881,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5735 u42 42),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4222,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5168,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,(R (R Z5974 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u63 Z3268 63),(R Z6984 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z7072 u74 74),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),Z4282,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u100 Z1848 100),Z5196,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2693 100),Z6054,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,(R Z7244 u94 94),(R u65 Z221 65)⟩,⟨Z1058,Z4538,Z1058,Z1058⟩,⟨(R (R Z2052 u36 36) u38 38),Z5325,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,(R Z6307 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R (R Z7498 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1316 90),Z4765,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2345,Z5508,Z2345,Z2345⟩,⟨(R u63 Z3037 63),(R Z6576 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z712,Z4000,Z7630,Z712⟩,⟨(R Z1496 u94 94),(R Z5066 u42 42),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),Z5823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3203,(R Z6837 u94 94),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R Z7097 u74 74),(R u1 Z43 1)⟩,⟨Z962,Z4326,Z962,Z962⟩,⟨(R u102 Z1901 102),Z5236,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6108 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3596,(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z270 u38 38)⟩,⟨Z1085,Z4638,Z1085,Z1085⟩,⟨Z2134,Z5369,Z2134,Z2134⟩,⟨(R u49 Z2914 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3799,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u15 Z530 15)⟩,⟨Z1364,Z4788,Z1364,Z1364⟩,⟨(R u102 Z2385 102),Z5655,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u44 Z3083 44),(R Z6639 u104 104),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4048,Z7687,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5086,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z5843 u42 42),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3235 63),(R Z6910 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R (R Z7154 u74 74) u104 104),(R u1 Z104 1)⟩,⟨Z990,Z4422,Z990,Z990⟩,⟨(R u102 Z1968 102),Z5266,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2789 102),(R (R Z6177 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3641,Z7360,(R u15 Z308 15)⟩,⟨(R Z1127 u94 94),Z4674,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u44 Z2199 44),Z5409,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2965,(R (R Z6392 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3845,(R (R Z7538 u24 24) u88 88),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R (R Z1417 u12 12) u26 26),Z4838,(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5704,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3121 u108 108),(R (R Z6717 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z760 15),Z4180,(R (R Z7716 u94 94) u104 104),(R u15 Z760 15)⟩,⟨Z1659,Z5137,Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z5859,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3255 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3510,(R (R Z7207 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1018 u88 88),Z4492,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2002,Z5300,Z2002,Z2002⟩,⟨(R u63 Z2824 63),Z6226,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z366,Z3692,(R (R Z7409 u24 24) u88 88),Z366⟩,⟨Z1181,Z4712,Z1181,Z1181⟩,⟨Z2295,(R Z5488 u42 42),Z2295,Z2295⟩,⟨Z3003,Z6488,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),Z3880,(R (R Z7565 u24 24) u88 88),(R u79 Z659 79)⟩,⟨(R u76 Z1437 76),(R Z4885 u42 42),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2512 49),Z5739,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3165 127),Z6783,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4238,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5173 u42 42),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩,⟨(R u63 Z3272 63),(R Z6989 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3293 127),(R Z7020 u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4246,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z5178,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6002 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u100 Z177 100),Z3524,(R (R Z7213 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨Z2022,Z5305,Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3725,(R Z7434 u94 94),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),Z4726,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2316,(R Z5493 u42 42),Z2316,Z2316⟩,⟨Z3008,Z6536,Z3008,Z3008⟩⟩,⟨⟨Z678,Z3885,(R (R Z7581 u94 94) u104 104),Z678⟩,⟨Z1452,Z4892,Z1452,Z1452⟩,⟨(R u49 Z2522 49),Z5748,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3185,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R (R (R Z7083 u24 24) u74 74) u88 88),(R u65 Z30 65)⟩,⟨Z922,Z4294,Z922,Z922⟩,⟨(R (R u100 Z1867 100) u104 104),Z5203,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2706 49),Z6070,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,(R Z7276 u104 104),(R u65 Z233 65)⟩,⟨Z1069,Z4546,Z1069,Z1069⟩,⟨Z2110,Z5349,Z2110,Z2110⟩,⟨(R Z2884 u24 24),Z6342,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3764,(R (R Z7503 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R (R u90 Z1336 90) u94 94),Z4772,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2358,Z5602,Z2358,Z2358⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4020,(R Z7640 u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1504,Z5071,Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z5831,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3215,Z6881,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R Z7114 u74 74),(R u65 Z65 65)⟩,⟨Z969,(R Z4344 u42 42),Z969,Z969⟩,⟨Z1912,Z5247,Z1912,Z1912⟩,⟨Z2768,(R Z6130 u74 74),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z282 102),Z3615,(R (R Z7316 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1096,(R Z4652 u42 42),Z1096,Z1096⟩,⟨Z2179,Z5393,Z2179,Z2179⟩,⟨(R u49 Z2930 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3814,(R (R Z7522 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,Z4796,Z1382,Z1382⟩,⟨Z2390,Z5662,Z2390,Z2390⟩,⟨Z3093,(R Z6652 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z747 79),Z4142,(R Z7694 u94 94),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5848 u42 42),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3241 63),(R Z6935 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7180,(R u65 Z126 65)⟩,⟨Z998,Z4454,Z998,Z998⟩,⟨(R (R u102 Z1973 102) u104 104),Z5289,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2794,(R Z6192 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z334 79),Z3651,(R Z7381 u104 104),(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),Z4684,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,Z5414,Z2230,Z2230⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6399 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3861,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u15 Z621 15)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z4853,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u44 Z2465 44),Z5728,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3128 63),(R Z6724 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4190,(R Z7731 u94 94),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z5869,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3260 127),Z6963,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3297 127),(R (R Z7042 u74 74) u94 94),(R u1 Z18 1)⟩,⟨(R Z885 u26 26),Z4250,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1797 100),Z5187,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2683 100),Z6036,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3533,(R Z7231 u104 104),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1038,(R Z4526 u42 42),Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z5309,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3730,(R Z7442 u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z4752,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z5499,Z2326,Z2326⟩,⟨Z3012,Z6562,Z3012,Z3012⟩⟩,⟨⟨Z690,Z3978,Z7595,Z690⟩,⟨Z1465,Z4901,Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z5752,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3196,(R (R Z6805 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R (R (R Z7087 u24 24) u74 74) u88 88),(R u1 Z36 1)⟩,⟨Z941,Z4306,Z941,Z941⟩,⟨Z1871,Z5207,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6080,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3586,Z7292,Z244⟩,⟨Z1074,(R Z4621 u42 42),Z1074,Z1074⟩,⟨Z2116,(R Z5356 u42 42),Z2116,Z2116⟩,⟨(R Z2906 u104 104),(R (R Z6354 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z3773,(R (R Z7509 u24 24) u88 88),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u94 94),Z4778,(R (R u90 (R Z1340 u74 74) 90) u94 94),(R (R u90 (R Z1340 u74 74) 90) u94 94)⟩,⟨Z2377,(R Z5633 u42 42),Z2377,Z2377⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4032,(R Z7667 u104 104),(R u15 Z730 15)⟩,⟨Z1514,Z5077,Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z5835,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3225 u94 94),(R Z6891 u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3417,(R (R Z7126 u74 74) u94 94),(R Z87 u74 74)⟩,⟨Z974,Z4354,Z974,Z974⟩,⟨(R u102 Z1955 102),Z5256,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2778 u38 38),(R Z6159 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3619,Z7324,(R u102 Z289 102)⟩,⟨Z1109,(R Z4660 u42 42),Z1109,Z1109⟩,⟨(R Z2187 u74 74),(R Z5399 u42 42),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2946 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R (R Z7528 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1392,Z4808,Z1392,Z1392⟩,⟨(R u102 Z2394 102),(R Z5689 u42 42),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3108,Z6670,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z751 79),(R Z4162 u42 42),(R Z7699 u94 94),(R u79 Z751 79)⟩,⟨Z1629,Z5125,Z1629,Z1629⟩,⟨(R u113 Z2576 113),(R Z5852 u42 42),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3248 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7191 u94 94),(R u65 Z130 65)⟩,⟨Z1005,Z4464,Z1005,Z1005⟩,⟨Z1977,(R Z5293 u42 42),Z1977,Z1977⟩,⟨(R u102 Z2798 102),Z6200,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3668,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z343 79)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R Z5436 u42 42),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2992,Z6416,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z645 79),Z3873,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),Z4858,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5732 u42 42),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6737 u74 74) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4210,Z7768,(R u79 Z788 79)⟩,⟨Z1712,(R Z5165 u42 42),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z5962,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3265 63),(R Z6971 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,(R Z7047 u74 74),(R u65 Z22 65)⟩,⟨(R Z889 u26 26),Z4266,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R u100 Z2689 100),(R (R Z6047 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3540,(R Z7238 u94 94),(R u1 Z201 1)⟩,⟨Z1052,Z4534,Z1052,Z1052⟩,⟨Z2040,(R Z5320 u42 42),Z2040,Z2040⟩,⟨Z2860,(R (R Z6296 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨Z1277,Z4760,Z1277,Z1277⟩,⟨Z2342,Z5505,Z2342,Z2342⟩,⟨(R u63 Z3025 63),Z6571,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z696,Z3990,(R Z7614 u104 104),Z696⟩,⟨Z1491,Z5061,Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z5820 u42 42),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3200,(R Z6829 u94 94),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R (R (R Z7092 u24 24) u74 74) u88 88),(R u1 Z40 1)⟩,⟨Z952,Z4311,Z952,Z952⟩,⟨(R Z1896 u38 38),Z5220,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3593,Z7305,Z261⟩,⟨Z1082,Z4634,Z1082,Z1082⟩,⟨Z2125,Z5365,Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z6359 u24 24) u88 88) u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z3794,(R (R (R Z7513 u24 24) u88 88) u94 94),Z512⟩,⟨Z1356,Z4782,Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R Z5637 u42 42),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u44 Z3074 44),(R Z6630 u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4040,Z7682,(R u15 Z735 15)⟩,⟨(R Z1525 u26 26),Z5083,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2548 49),(R Z5840 u42 42),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3229 u94 94),(R Z6906 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R Z7134 u74 74),(R u1 Z92 1)⟩,⟨Z984,Z4362,Z984,Z984⟩,⟨(R u102 Z1959 102),Z5262,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2783,Z6174,Z2783,Z2783⟩⟩,⟨⟨(R u102 Z293 102),Z3635,(R (R Z7346 u94 94) u104 104),(R u102 Z293 102)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4665 u42 42),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u44 Z2192 44),Z5405,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2955 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z608 76),Z3831,(R (R Z7535 u24 24) u88 88),(R u76 Z608 76)⟩,⟨Z1401,Z4812,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5693,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3118 u108 108),Z6712,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z755 79),Z4174,(R (R Z7712 u94 94) u104 104),(R u79 Z755 79)⟩,⟨(R Z1655 u94 94),Z5134,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z5856,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3252 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z153,Z3501,(R (R (R Z7204 u24 24) u88 88) u94 94),Z153⟩,⟨Z1012,Z4482,Z1012,Z1012⟩,⟨Z1990,(R Z5297 u42 42),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6212,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3688,(R (R Z7405 u24 24) u88 88),Z353⟩,⟨(R Z1177 u88 88),Z4706,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),(R Z5481 u42 42),(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44)⟩,⟨(R u90 Z2998 90),Z6444,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z656 79),Z3877,(R (R Z7562 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z4882,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u49 Z2509 49),(R Z5736 u42 42),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3162 127),Z6754,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4232,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5169,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2652,Z5978,Z2652,Z2652⟩,⟨(R u63 Z3269 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R Z7074 u74 74),(R u65 Z26 65)⟩,⟨(R u90 Z907 90),Z4284,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1854 100),Z5197,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2695,Z6056,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z225 65),Z3557,(R Z7246 u94 94),(R u65 Z225 65)⟩,⟨Z1059,Z4539,Z1059,Z1059⟩,⟨Z2083,Z5340,Z2083,Z2083⟩,⟨Z2873,Z6310,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R (R Z7499 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R u90 Z1318 90),Z4767,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2347,Z5587,Z2347,Z2347⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4002,(R Z7634 u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1497 u94 94),Z5067,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),Z5824,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3208,(R Z6841 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,(R Z7099 u74 74),(R u1 Z44 1)⟩,⟨Z964,Z4328,Z964,Z964⟩,⟨(R u102 Z1905 102),Z5239,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,(R Z6112 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z271 u38 38),Z3598,(R (R Z7310 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1086,Z4640,Z1086,Z1086⟩,⟨Z2135,Z5370,Z2135,Z2135⟩,⟨(R u49 Z2917 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3800,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u15 Z531 15)⟩,⟨Z1366,Z4791,Z1366,Z1366⟩,⟨Z2386,(R Z5656 u42 42),Z2386,Z2386⟩,⟨(R u44 Z3085 44),(R Z6640 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z743 79),Z4122,(R Z7688 u94 94),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5087,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5844 u42 42),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3237 63),Z6911,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R (R Z7156 u74 74) u104 104),(R u65 Z115 65)⟩,⟨(R Z991 u24 24),Z4426,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1969 102),Z5267,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2790,(R (R Z6178 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3642,Z7371,(R u15 Z309 15)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4676,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2205,Z5410,Z2205,Z2205⟩,⟨Z2966,(R (R Z6394 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3847,(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R (R Z1418 u12 12) u26 26),Z4847,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3122 u108 108),Z6718,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z761 15),Z4182,(R (R Z7717 u94 94) u104 104),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2619,Z5863,Z2619,Z2619⟩,⟨(R u127 Z3256 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3512,(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1019 u88 88),Z4494,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2003,Z5301,Z2003,Z2003⟩,⟨(R u63 Z2826 63),Z6227,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3697,(R (R Z7410 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1235,Z4716,Z1235,Z1235⟩,⟨Z2300,(R Z5489 u42 42),Z2300,Z2300⟩,⟨(R u90 Z3004 90),(R Z6494 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z660 79),Z3881,(R (R Z7566 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1438,(R Z4886 u42 42),Z1438,Z1438⟩,⟨(R u49 Z2514 49),Z5740,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3166 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4239,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5174 u42 42),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2668 u36 36),Z5996,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3273 63),(R Z6990 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38142 ok38142)
