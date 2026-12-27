import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s28752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 57349) (lf 57349)) (node (lf 1319065) (lf 1134986279256424464) (lf 1319065) (lf 1319065)) (node (lf 16980091037) (lf 9150422830154240180278) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 8560036929110215540756) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3539287) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 6862999526919656341528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107553867) (lf 747672307484426248) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 846766897147379748) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 783715955024183312) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 9298059818845317169180) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 6936804508817045258248) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 990885383758381098) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 1008926169741606952) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 846767993437601804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 8560280149878373056580) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29139809902597) (lf 9298086833846011674640) (lf 29139809902597) (lf 29139809902597)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 8117414150532183326740) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033730061) (lf 6789068426640514777096) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 1098968476817391652) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339658901) (lf 837759151089598488) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325524299813) (lf 98959536521256) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443482309) (lf 7453367386077380771848) (lf 16443482309) (lf 16443482309)) (node (lf 136905775554793) (lf 882803390747803698) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537319477269) (lf 1135007172595253302) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 963869282075574316) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 846774590507466764) (lf 14832853149) (lf 14832853149)) (lf 2023663))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546759) (lf 8855139800492854706200) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023060679) (lf 9150593980134220103758) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 6789149506826970382372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973575) (lf 3178869) (lf 1140973575) (lf 1140973575)) (node (lf 16040452263) (lf 9298239960631389061144) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 7453223270889304653832) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 7453331373773036159014) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 100066497314856) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 2040023) (lf 8560280116893024223240) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 882806689282687032) (lf 8255135803) (lf 8255135803))) (node (node (lf 846764701413228692) (lf 7379382255796850196496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399583387) (lf 1008916274136809516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 1098981670956531724) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105585))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 819738698689380376) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028805) (lf 1099000913752653832) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 9002776810074652622884) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (node (lf 32439284424723) (lf 963856087935975452) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583948817) (lf 6936741458422261956616) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 8560090984400371990570) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428900450345582600) (lf 113260637044780) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730989123407757334) (lf 1008908577555300392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867253129368) (lf 1098959680723648524) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329366077) (lf 990895279363031100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 819734300642836496) (lf 1269903) (lf 1269903)) (node (lf 33539064438813) (lf 9150485876150976970798) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 127550597431308) (lf 1990819) (lf 1990819)) (lf 3457297)))) (node (node (node (node (lf 548875) (lf 3408159) (lf 548875) (lf 548875)) (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 516143) (lf 9150512902146787754038) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 8560054943508725055508) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3375457) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944579064422562) (lf 8855247886883911794712) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 882780298318807048) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 8560172045895129923620) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496403) (lf 900809545336029200) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661834773) (lf 9298086840443081441308) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810643) (lf 8117396129536604045320) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 6936804531906789441586) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 819754099167117364) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136297) (lf 1080987063388209192) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 91266713174028) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204125884) (lf 1098986069003436100) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 9298167898639304491024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 9298086864632337252424) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 8855337958876459368472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 761925) (lf 7453151213295266594824) (lf 761925) (lf 761925)) (node (lf 140753663541480) (lf 765703203366191142) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 113254932512808) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 882780301003620360) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130745) (lf 990889781804892210) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569869) (lf 1116994973108994106) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 900819985864507436) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 97863783038988) (lf 139103322218653) (lf 139103322218653)) (lf 8658067569))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 783709901133512728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093634) (lf 9298276019115222040654) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 8560036937906308562980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301723143) (lf 3342709) (lf 5301723143) (lf 5301723143)) (node (lf 131403384938639) (lf 810733698323644444) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998050958) (lf 9002749773083725561864) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 846767996659007526) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159239) (lf 117658683621416) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460757) (lf 963869282075574312) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255833) (lf 9003056017858387312648) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 990893080339775544) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873428) (lf 9297843639466133225488) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138001260109995) (lf 1008919572671741996) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 990899676335603724) (lf 942183) (lf 942183)) (lf 3195139))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999397) (lf 1008889885857513496) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512069) (lf 120952655151116) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 8560090981101837107236) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170760) (lf 3359103) (lf 87970662170760) (lf 87970662170760)) (node (lf 102816619602099) (lf 9150368772665060474908) (lf 102816619602099) (lf 102816619602099)) (node (lf 925793) (lf 8560054936911655288840) (lf 925793) (lf 925793)) (node (lf 16443547829) (lf 8560118005998136262698) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 131948911886371) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 927851479636181032) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 828752495148040204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 7453376426261984362564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999887088542466190) (lf 1080943082922639376) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570810925) (lf 7379517383576880857140) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 6272631656766815633428) (lf 7852597349) (lf 7852597349)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 7600959357463881646096) (lf 1351843) (lf 1351843)) (node (lf 1515681) (lf 9298276005921082507318) (lf 1515681) (lf 1515681)) (node (lf 7449927719) (lf 7231925398996240449556) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3490145) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124898341) (lf 7600878297068635340824) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053955576127045770) (lf 990866690986311688) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 891802893421166628) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931263069331474) (lf 1080953530431176720) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832787653) (lf 7231970428395444469768) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393785) (lf 7231970451485188653106) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 1135006073083625524) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 1135039055815114792) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 846770192460890124) (lf 8389402717) (lf 8389402717)) (node (lf 1007727) (lf 990902975944425546) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 702645107438092312) (lf 98967120789636) (lf 98967120789636)) (node (lf 15369543813) (lf 9298140907827865796680) (lf 15369543813) (lf 15369543813)) (node (lf 62129453998121) (lf 882786898073387028) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957888523) (lf 3211631) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810447) (lf 8855364980474223640600) (lf 61026049810447) (lf 61026049810447)) (node (lf 761869) (lf 9002677715489687502856) (lf 761869) (lf 761869)) (node (lf 7718199347) (lf 9002812839971183280166) (lf 7718199347) (lf 7718199347))) (node (node (lf 6641530511650192507012) (lf 900809546141335580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996995733) (lf 131948911886376) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 8560181037701221892104) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 7231970454783723536440) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663780156267462668) (lf 1080977171206242382) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67624059232299) (lf 1116992771199516716) (lf 67624059232299) (lf 67624059232299)) (node (lf 778331) (lf 990893079265738764) (lf 778331) (lf 778331)) (lf 8657969249))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 900803493189976088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465800) (lf 6789167521225479897124) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11745239183) (lf 3449251) (lf 11745239183) (lf 11745239183)) (node (lf 1974417) (lf 981870486713860124) (lf 1974417) (lf 1974417)) (node (lf 794703) (lf 6936723444023752441864) (lf 794703) (lf 794703)) (node (lf 13724918087124272316468) (lf 882796793678037030) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1253401) (lf 136350381572136) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 1135006070465789992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843353) (lf 765693303332175884) (lf 1843353) (lf 1843353)) (node (lf 16846250171) (lf 7305793462074738245692) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 6715317483540607893520) (lf 221207) (lf 221207)) (node (lf 1126003273486450858) (lf 1080987063388209196) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 1044943972181000204) (lf 1925349) (lf 1925349)) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440712) (lf 6641611576436974796824) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512009) (lf 1044926379995160614) (lf 13490512009) (lf 13490512009)) (node (lf 7584194605) (lf 7231952429390097743908) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570453523) (lf 3473791) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 9150404801462079504412) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510157841) (lf 6936777487219280986120) (lf 6510157841) (lf 6510157841)) (node (lf 8121147479) (lf 8560136020396645777450) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094446217) (lf 138549404860460) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418983) (lf 1117002666804314152) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 909817289648668684) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 891820485607211076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214797329) (lf 819734300642869264) (lf 2214797329) (lf 2214797329)) (node (lf 95509714816837451367415836) (lf 9150485879449511854132) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693637) (lf 7231862348601457147924) (lf 7315693637) (lf 7315693637)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9298059812248247402512) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9150512904345811009594) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 828743702544842772) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723179) (lf 9297978751853001097240) (lf 59927477723179) (lf 59927477723179)) (node (lf 893003) (lf 6051198663690790535176) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 990882085223497764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876947) (lf 107212584615960) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 9150666010240467468316) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810581) (lf 8560136001704948105224) (lf 1810581) (lf 1810581)) (node (lf 113643749955258445950943288) (lf 7305793456577180106802) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 981884785264377910) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107974297) (lf 819754091852234796) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305051) (lf 1044928579017981964) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 1044956067077619804) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 6715317487938654404632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687883271) (lf 9150666034429723279432) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751456828358694338600) (lf 1044916484659019796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020038157) (lf 3441009) (lf 3020038157) (lf 3020038157)) (node (lf 11745452199) (lf 8855446045267516456984) (lf 11745452199) (lf 11745452199)) (node (lf 7315431437) (lf 6789140484234552836104) (lf 7315431437) (lf 7315431437)) (node (lf 16577880275) (lf 8560118003799113007142) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 10939105320) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447589) (lf 900815587817930792) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 909801898767892488) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 9002857885863061717048) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730843) (lf 5756068777307456864272) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 1080966172666970156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 882808885621522444) (lf 1827031) (lf 1827031)) (lf 2105597))) (node (node (node (lf 11208302727) (lf 3178813) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1116976278524985368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 666607518017028104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 7748398213060121411620) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 30240126951443) (lf 1134992876326158364) (lf 30240126951443) (lf 30240126951443)) (node (lf 7583948873) (lf 747672312182259720) (lf 7583948873) (lf 7583948873)) (node (lf 16712114419) (lf 9003056034351061729318) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330320810210796666888) (lf 100066497314860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772796967) (lf 1080963973643681832) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950537) (lf 882786895388639244) (lf 16711950537) (lf 16711950537)) (node (lf 68727732084845) (lf 8560181066288524214332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 1135039055815114796) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 111057922768908) (lf 1990887) (lf 1990887)) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3293523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 8264925054926368129048) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 120953527591004) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 9002839860469435924516) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 95668450910254) (lf 14161191059) (lf 14161191059)) (node (lf 8929061900174174208146) (lf 8043681221830785957916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026216531) (lf 8117369107938839773192) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 8560172049193664806954) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 900815593925050414) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675685277846) (lf 1117005965339246632) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675210) (lf 90167201529868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 909834884116725828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813393) (lf 981863889644126224) (lf 10805813393) (lf 10805813393)) (node (lf 16980091067) (lf 8855446060660679245876) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 6567788569145960087572) (lf 6778560549) (lf 6778560549)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 7379508356586416799760) (lf 1319057) (lf 1319057)) (node (lf 1135011022429913244) (lf 8855337975369133785142) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15369543845) (lf 747678909252026388) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816082649227) (lf 7379508360984463310872) (lf 102816082649227) (lf 102816082649227)) (node (lf 7181393995) (lf 765686706262343688) (lf 7181393995) (lf 7181393995)) (node (lf 7449731119) (lf 9002857874867945439268) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 810737552788455440) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579221) (lf 8265069172313467502620) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309248211) (lf 7231952413996934955016) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 1044928579286925354) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1080959579020197934) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813337) (lf 1080983764853276712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 882796790993436684) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 990899677409542212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 8265105194513416765456) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 8265069196502723313736) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8560136008302017871892) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 9297996766251510611992) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315628107) (lf 6936642379230459625480) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 6789167522324991524902) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537345173) (lf 1116982327987077144) (lf 10537345173) (lf 10537345173)) (node (lf 64325524299797) (lf 100059182366760) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832672917) (lf 7748515291257270468616) (lf 14832672917) (lf 14832672917)) (node (lf 136905775554745) (lf 8560181060790966075442) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537050976269) (lf 963872585778118714) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622837) (lf 1008905279020367916) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766813) (lf 882803388063301644) (lf 139103053766813) (lf 139103053766813)) (lf 1958111))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 9150287705672744402968) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 9298167932724164952142) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 6936723459416915230756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154255887) (lf 3228021) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 9298275989428408090648) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 8117306057544056471560) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 7748479278952925855782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 102265520603176) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025301) (lf 837768490630152232) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761433) (lf 990866692060708872) (lf 1761433) (lf 1761433)) (node (lf 16980599027) (lf 9002893914660080746552) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084564) (lf 8264825971336519286800) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001394393259) (lf 1080973869248479276) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 891820483057057804) (lf 843877) (lf 843877)) (lf 2105569))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 837753097467297816) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899512329) (lf 107756703440908) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 1008892084880769052) (lf 63225878470707) (lf 63225878470707)) (node (lf 794697) (lf 7231889363602151653384) (lf 794697) (lf 794697)) (node (lf 16712114405) (lf 801734199408476202) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 117658683621420) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 1080966172666970152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 747687700647411724) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1044938474891575356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 900799095143464976) (lf 1826971) (lf 1826971)) (node (lf 68723570860077) (lf 9298059828740921819182) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 1099005860212703244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9150395787665754980368) (lf 319523) (lf 319523)) (node (lf 1548473) (lf 8265105215404137693238) (lf 1548473) (lf 1548473)) (node (lf 7986815079) (lf 765693307761541140) (lf 7986815079) (lf 7986815079))) (node (node (lf 684626317392527492) (lf 3408225) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 9297969744653746339864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 891787497707765768) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 882795694166409252) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496389) (lf 927831143100301328) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299827) (lf 8265105201110486532124) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728709) (lf 8560117987306438590472) (lf 1728709) (lf 1728709)) (node (lf 9150697582724241866934) (lf 8117396152626348228658) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136281) (lf 1117015860944044072) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 1098969576328445964) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 1044943972449714246) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 9150666003643397701648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 9298122893429356281928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 7453367392674450538516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 9150485864056349065240) (lf 1433647) (lf 1433647)) (node (lf 892997) (lf 8117233999950018412552) (lf 892997) (lf 892997)) (node (lf 1990771) (lf 9002776811174164250662) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 810737553593761820) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740181) (lf 117653515894824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9002893888271801679880) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044932977333436466) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85835946946058649289785356) (lf 1135009371618508858) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 927841584031383596) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 1098976173398310924) (lf 16980353181) (lf 16980353181)) (lf 8658067553))) (node (node (node (lf 2617319431) (lf 3277113) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 810731499300388888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 9150593986731289870426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465828) (lf 747687705345048612) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 1071952929991475342) (lf 819740897712603164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770998018190) (lf 6272640657369000624136) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 9002857875967457067046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 119857706909736) (lf 14429642887) (lf 14429642887)) (node (lf 6936804533563976614036) (lf 981883680853491752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868569) (lf 1098953083654602760) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 9003002001051137835064) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282853224596) (lf 702640709391581200) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 138001260109979) (lf 1080977167783411756) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1044942872669356044) (lf 942187) (lf 942187)) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 3162439) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112224777) (lf 1080947480969183256) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 122610311200780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 801730900873592868) (lf 7584194667) (lf 7584194667))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 100617462112403) (lf 7379508363183486566428) (lf 100617462112403) (lf 100617462112403)) (node (lf 794641) (lf 765686710691774472) (lf 794641) (lf 794641)) (node (lf 9298276040563618513076) (lf 828755797172748330) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416393367) (lf 131952334995500) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 981894675969933352) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 846766893925957644) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 7748524331441874059332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830105) (lf 1116971880478474256) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810909) (lf 7379535397975390371892) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 6567779561946705330196) (lf 7047258181) (lf 7047258181)) (lf 3293461)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 8265042144118633463824) (lf 1368227) (lf 1368227)) (node (lf 2105529) (lf 7600959380553625829434) (lf 2105529) (lf 2105529)) (node (lf 6912794663) (lf 8560090972305744085012) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609030) (lf 3514795) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173196812426) (lf 1044909887320064008) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 8560199067492894195748) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1134996725959720976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 8855446047466539712540) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443400341) (lf 7305757404690416893960) (lf 16443400341) (lf 16443400341)) (node (lf 66528440295481) (lf 8560136024794692288562) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 66524279021593) (lf 1135043453861691432) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 882798990016725004) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 1044946171472969802) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 702645107706527768) (lf 125356406513826) (lf 125356406513826)) (node (lf 1026930679425286276) (lf 8855446071655795523656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 9002893894868871446548) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1946263563) (lf 3285391) (lf 1946263563) (lf 1946263563)) (node (lf 61026049777679) (lf 9150512885654113337368) (lf 61026049777679) (lf 61026049777679)) (node (lf 892941) (lf 6125057697579801018376) (lf 892941) (lf 892941)) (node (lf 16577896691) (lf 6936804525309719674918) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 1237015) (lf 1237015)) (node (lf 134702859460787) (lf 136347495268392) (lf 134702859460787) (lf 134702859460787)) (node (lf 16577650887) (lf 891787500258377736) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 8117414170323392626744) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663781805736230924) (lf 1080987066810892384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67623924949035) (lf 1135007169977434156) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 1044936275599491084) (lf 778327) (lf 778327)) (lf 17249050873))) (node (node (node (lf 79187223900077411688054791) (lf 3473723) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1035927981531652258) (lf 927825091356852248) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 9298276029010826690656) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 6936741473815424745508) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13892722831) (lf 3506553) (lf 13892722831) (lf 13892722831)) (node (lf 16107552912) (lf 1008892084880736284) (lf 16107552912) (lf 16107552912)) (node (lf 925775) (lf 7231871349203642138632) (lf 925775) (lf 925775)) (node (lf 13724936101522781798452) (lf 8560181054193896308774) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13745439023113) (lf 138549404860456) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 900819985864507432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040009) (lf 801722100888010764) (lf 2040009) (lf 2040009)) (node (lf 16846119099) (lf 8560172059089269456956) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 7379400270195359711248) (lf 221199) (lf 221199)) (node (lf 1126003273486450842) (lf 1117015860944044076) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 108858899480588) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 103361341546556) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 8117396144929766834212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 7379535384781250838556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583899665) (lf 7231925392399170682888) (lf 7583899665) (lf 7583899665)) (node (lf 8121147447) (lf 846770195682263082) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 810743601377476654) (lf 10268876937) (lf 10268876937)) (node (lf 135801968320663) (lf 1135017065582231592) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 945846087204503564) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 9002902928456405270596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830169) (lf 900799095143497744) (lf 6509830169) (lf 6509830169)) (node (lf 11658900734476825231388) (lf 9298059832039456702516) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7315693605) (lf 8560027921910960783380) (lf 7315693605) (lf 7315693605)) (lf 3424537)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 8265069165716397735952) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9150566947541339553850) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 9002839851673342902292) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3228003) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 7379535382582227583000) (lf 59926403964941) (lf 59926403964941)) (node (lf 614413) (lf 6124985639985762959368) (lf 614413) (lf 614413)) (node (lf 1974385) (lf 9003001990056021557284) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 783715955561054232) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 9298239962830412316700) (lf 64325255864357) (lf 64325255864357)) (node (lf 2007237) (lf 846751503984590856) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 7748515314347014651954) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 837768490630152236) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218715) (lf 93465736462348) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 1098999263142969436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9298239987019668127816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 1098959680724369428) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3020136461) (lf 3457393) (lf 3020136461) (lf 3020136461)) (node (lf 11745452175) (lf 9150593950447406153752) (lf 11745452175) (lf 11745452175)) (node (lf 7315628045) (lf 6936714436824497684488) (lf 7315628045) (lf 7315628045)) (node (lf 16577880243) (lf 828753598149492774) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 4496654376) (lf 5838659591) (lf 5838659591)) (node (lf 103916265447573) (lf 1008901980485435432) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 9002920909869565952008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7305793459875714990136) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 684626310882066448) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648939) (lf 1116994970222805036) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 990895278289027084) (lf 1827023) (lf 1827023)) (lf 17249018097))) (node (node (node (lf 13355786375) (lf 3277117) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 1134990677302902808) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028807) (lf 1004384089891045384) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 8117333094534983532580) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225610018867) (lf 810733698323677212) (lf 63225610018867) (lf 63225610018867)) (node (lf 5302198289) (lf 9002758780282980319240) (lf 5302198289) (lf 5302198289)) (node (lf 16443662517) (lf 1098969576329019430) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428900450345598996) (lf 102265520603180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 30239992635415) (lf 1116992771199516712) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101141145) (lf 909808493555515404) (lf 15101141145) (lf 15101141145)) (node (lf 70926889558125) (lf 891816087560699964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319063) (lf 9297861653864642740240) (lf 1319063) (lf 1319063)) (node (lf 33539064504365) (lf 1135043453861691436) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 1098989367538040844) (lf 1892515) (lf 1892515)) (lf 3293449))) (node (node (node (lf 79791760605869319544422404) (lf 3342675) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32438747488267) (lf 8855220865286147522584) (lf 32438747488267) (lf 32438747488267)) (node (lf 15638012041) (lf 122610311331932) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 7231970443788607258660) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 734172510832263184) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8265042150715703230492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512451469747699730) (lf 8560090965708674318344) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 882798992701292586) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393353) (lf 927837191689322542) (lf 12416393353) (lf 12416393353)) (node (lf 1107986675685179542) (lf 1135020364117164072) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191345281055680184474) (lf 1098968476816801804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 9002920942854914785348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319069) (lf 1008885487811002384) (lf 1319069) (lf 1319069)) (node (lf 139100906021045) (lf 9150593965840568942644) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443580645) (lf 6789149498030877360148) (lf 16443580645) (lf 16443580645)) (lf 3375389))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 7600869285471334072336) (lf 15100813457) (lf 15100813457)) (node (lf 516155) (lf 9150485880549023481910) (lf 516155) (lf 516155)) (node (lf 1099005867796758692) (lf 6789167512429386874900) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167055019) (lf 7600869289869380583448) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107521035) (lf 828737101985054728) (lf 6107521035) (lf 6107521035)) (node (lf 110620845065368920025317422) (lf 7305793448880598712356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 8855364982673246896156) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698569875) (lf 7305739390291907379208) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 9003056036550084984874) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 1116988376039227438) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 1117012562409111592) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321755) (lf 945847186716147724) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606779068) (lf 1044942872938086468) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 8855446040869469945872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 8855365006862502707272) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 846758101054357524) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059428) (lf 7600959361861928157208) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6241738765) (lf 7231790284410349322248) (lf 6241738765) (lf 6241738765)) (node (lf 16175194345) (lf 6936741474914936373286) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876933) (lf 89620666974236) (lf 10268876933) (lf 10268876933)) (node (lf 64324987297813) (lf 102258474057768) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482261) (lf 8117450172732132589576) (lf 16443482261) (lf 16443482261)) (node (lf 16712130793) (lf 891810590002561074) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129237020685) (lf 1008908582051905594) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622809) (lf 1080962874132037676) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 945853783786012684) (lf 16980386013) (lf 16980386013)) (lf 1153058960071049438))) (node (node (node (lf 882795696851320965) (lf 3473719) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 56627600613383) (lf 9297861658262689251352) (lf 56627600613383) (lf 56627600613383)) (node (lf 118211393151111) (lf 9150666037728258162766) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 7231871364596804927524) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723147) (lf 3277173) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 85764860084252) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998051014) (lf 8560027915313891016712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 8117414160427787976742) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 109962102112296) (lf 12282159251) (lf 12282159251)) (node (lf 103915996881045) (lf 900818886352863272) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 9003001974662858768392) (lf 15101255881) (lf 15101255881)) (node (lf 16980599019) (lf 8560181064089500958776) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 8855121781696298680336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393243) (lf 1117002666804314156) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 909834881834975244) (lf 942181) (lf 942181)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 900803493190008856) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 107758515421196) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 6936777502612443775012) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3506557) (lf 9731956873) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 1080949679992438812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 925769) (lf 7305676339897124077576) (lf 925769) (lf 925769)) (node (lf 16712114357) (lf 6936804527508742930474) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094462613) (lf 119857706909740) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 1116994970222805032) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 765702099425329164) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 9003056046445689634876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 927820693310341136) (lf 1237135) (lf 1237135)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 134148204101644) (lf 1876069) (lf 1876069)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 1548449) (lf 9150593966940080570422) (lf 1548449) (lf 1548449)) (node (lf 7047274567) (lf 6789203541226405904404) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 6863008534118911098904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053962173398212802) (lf 909801896485683208) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 9002893903664964468772) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 1008885487810928656) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007251) (lf 828737105475076104) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 8560118010396182773810) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 963869287243235380) (lf 14698127515) (lf 14698127515)) (node (lf 31339638497305) (lf 1135030259721961512) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869853) (lf 801734195516096524) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 9003056051943247773766) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 9298239956233342550032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576645) (lf 8265123239698251857992) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 8117450179329202356244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 9298059816646293913624) (lf 25841409253391) (lf 25841409253391)) (node (lf 565261) (lf 8559955857719852957704) (lf 565261) (lf 565261)) (node (lf 7852679251) (lf 6789203551122010554406) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025331) (lf 119852807585832) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672278) (lf 7453376393276635529224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 9003056040948131495986) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280084) (lf 1135017068199903304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 1008906378532012076) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520860) (lf 846777889042399244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034801))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 819738698689347608) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486430125394151096454) (lf 9298167939321234718810) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 9002758795676143108132) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3375481) (lf 9731956875) (lf 9731956875)) (node (lf 1433745) (lf 837755296490520604) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 6567788562548890320904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 7453367402570055188518) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 123156241842216) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759972) (lf 1008905279020367912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843401) (lf 738671705165299724) (lf 1843401) (lf 1843401)) (node (lf 16846315707) (lf 1044936275868319800) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 702640709660016656) (lf 270363) (lf 270363)) (node (lf 138001260044443) (lf 1080981565829988396) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 107759387836428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 3211591) (lf 22541666164741) (lf 22541666164741)) (node (lf 57728185999369) (lf 1116976278525018136) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 7248535564) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533805) (lf 9002812838871671652388) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (node (lf 133602945179827) (lf 9297969746852769595420) (lf 133602945179827) (lf 133602945179827)) (node (lf 925713) (lf 9002776794681489833992) (lf 925713) (lf 925713)) (node (lf 2023543) (lf 9002839863767970807850) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 131948912074796) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669463) (lf 1008916274136809512) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139083) (lf 882795691481792524) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 8117459212916736180292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 1134986279256391696) (lf 2214830097) (lf 2214830097)) (node (lf 68723570745373) (lf 8265042163909842763828) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 6789140490831622602772) (lf 7047258149) (lf 7047258149)) (lf 3326229)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 8855337954478412857360) (lf 1400995) (lf 1400995)) (node (lf 2105505) (lf 8855337977568157040698) (lf 2105505) (lf 2105505)) (node (lf 16040927463) (lf 9002812830075578630164) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609028) (lf 3539297) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964965) (lf 8855256894083166552088) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 74774038544392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 945846088949710884) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 89620398538776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 9150593952646429409308) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810629) (lf 7748479262460251439112) (lf 1810629) (lf 1810629)) (node (lf 70926621122617) (lf 846774593728774194) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111115) (lf 900819991971561526) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 900815587817930796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057693) (lf 891806189405683724) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 1098989367538319434) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 6420169582758764707864) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 8560181044298291658772) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 9298086838244058185752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7315628101) (lf 6272631650169745866760) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 7231952430489609371686) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 1080953531236483100) (lf 1677910023) (lf 1677910023)) (node (lf 99517816152213) (lf 138546786959400) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430036119) (lf 9002902895471056437256) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185273) (lf 8560136028093227171896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186389) (lf 1135030262339436640) (lf 103914386186389) (lf 103914386186389)) (node (lf 94902964506261946789871642) (lf 900822184887795756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 101162317971468) (lf 1843423) (lf 1843423)) (lf 17249050865))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1008889885857480728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7231889378995314442276) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1080949679992406044) (lf 1466419) (lf 1466419)) (node (lf 647185) (lf 8117315064743311228936) (lf 647185) (lf 647185)) (node (lf 13724936103172250566708) (lf 8560280133385698639910) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31337759285257) (lf 95668450738220) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424645268) (lf 927841584031383592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1646745) (lf 828743699054886924) (lf 1646745) (lf 1646745)) (node (lf 9298289549712696230074) (lf 882808888305942588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516111) (lf 8264843985735028801552) (lf 516111) (lf 516111)) (node (lf 1126003273486385306) (lf 1135030259721961516) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 990902974870536204) (lf 1876131) (lf 1876131)) (lf 3457287))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 6862972505321892069400) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012101) (lf 107759388057668) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 8560118002699601379364) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 9150422815860589019164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7584096273) (lf 7305712368694143107080) (lf 7584096273) (lf 7584096273)) (node (lf 7986896983) (lf 9002857878166480322602) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416393365) (lf 819750800632234030) (lf 12416393365) (lf 12416393365)) (node (lf 828762948696850582) (lf 1008919572671741992) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855771) (lf 990882084149297164) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 8117477227315245695044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830161) (lf 927820693310373904) (lf 6509830161) (lf 6509830161)) (node (lf 12685107381) (lf 8265069185507607035956) (lf 12685107381) (lf 12685107381)) (node (lf 7852564549) (lf 738671709997269012) (lf 7852564549) (lf 7852564549)) (lf 3473689)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 24741763391493) (lf 8855364976076177129488) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 9150593969139103825978) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 7231970434992514236436) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3260771) (lf 5033271307) (lf 5033271307)) (node (lf 33538124849165) (lf 8264979098121896673304) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241738821) (lf 6272559592575707807752) (lf 6241738821) (lf 6241738821)) (node (lf 62129856946281) (lf 1044925280752042020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 810737553325326360) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 1613973) (lf 9002857859474782650376) (lf 1613973) (lf 1613973)) (node (lf 13872528070710259417144) (lf 8117450195821876772914) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944730714125) (lf 1080963977066709046) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 900818886352863276) (lf 12416639129) (lf 12416639129)) (node (lf 123709890977949) (lf 1098971775351734284) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 1099005860212736104) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 9298276015816687157320) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205353373736) (lf 6272640672762163413028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 9298167903037351002136) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 7231862342004387381256) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 9002839861568947552294) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 95668450738216) (lf 5838921751) (lf 5838921751)) (node (lf 134702859493557) (lf 1080959575597105192) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843415) (lf 945830695786921992) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 8117450199120411656248) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 684626311150501904) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399648923) (lf 927851479636181036) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1044938474622779404) (lf 1843297) (lf 1843297)) (lf 2105593))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 783709901133545496) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 846751503112175624) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 8560054952304818077732) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 32439150206995) (lf 900805692213264412) (lf 32439150206995) (lf 32439150206995)) (node (lf 7584096335) (lf 6567806576947399835656) (lf 7584096335) (lf 7584096335)) (node (lf 139104933028069) (lf 6789203553321033809962) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 109962102112300) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633258023) (lf 1135007169977434152) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950489) (lf 1044916484389896204) (lf 16711950489) (lf 16711950489)) (node (lf 70926889558077) (lf 945859283089244220) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1319055) (lf 79167790317584) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 7379517380278345973806) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 1044956066809085964) (lf 1990891) (lf 1990891)) (lf 3326217))) (node (node (node (lf 79791760605869320014209030) (lf 3359063) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58827831894059) (lf 9150368770466037219352) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044945627757707400) (lf 666607512983797768) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 8117414159328276348964) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 89619861667856) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 801715507710803976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 8560181056392919564330) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 963865988708352046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1107986125593821334) (lf 1008923970718318632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675162) (lf 765703198936973324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 8560235113882099269700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813469) (lf 1080943082922672144) (lf 15100813469) (lf 15100813469)) (node (lf 12685058205) (lf 9150666023434607001652) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 6936723450620822208532) (lf 15638241477) (lf 15638241477)) (lf 3391773))))) (node (node (node (node (node (lf 155659) (lf 3359007) (lf 155659) (lf 155659)) (node (lf 1843361) (lf 8264952072126085890064) (lf 1843361) (lf 1843361)) (node (lf 516151) (lf 9298059833138968330294) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 6936741465019331723284) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 837765199679471754) (lf 8264952076524132401176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829174300683) (lf 846751500762972168) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 7453367401470543560740) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 837759150552727568) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 9150512887853136592924) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 7748461248061741924360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1098971775352274986) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 10537361555) (lf 10537361555)) (node (lf 31339772715033) (lf 1135026961187029032) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 1044926379994693644) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 9003056050843736145988) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 9150593946049359642640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 9150512912042392404040) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 9002857866071852417044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 8265042148516679974936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7315480589) (lf 7305577260705321746440) (lf 7315480589) (lf 7315480589)) (node (lf 17248952553) (lf 8560054953404329705510) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147957909) (lf 89620667007004) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447603) (lf 109955994976296) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443285653) (lf 8560172030501967134728) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 945853785531105330) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 1116994424628740248) (lf 1135006070465789996) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101304989) (lf 1044932977064558604) (lf 15101304989) (lf 15101304989)) (lf 8658067577))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 56628003266567) (lf 83565836828696) (lf 56628003266567) (lf 56628003266567)) (node (lf 127007486173319) (lf 9298239990318203011150) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789388489) (lf 8117315080136474017828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154239495) (lf 3309941) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971407) (lf 783712100156768284) (lf 131403384971407) (lf 131403384971407)) (node (lf 999912930287337614) (lf 738665112927502344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 8560136018197622521894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 113260637044776) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 927840484519739432) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950551) (lf 1044909887589253128) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 8560280143281303289912) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224602) (lf 9150269686876188377104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 102816351084699) (lf 1135017065582231596) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 945863679390810124) (lf 876647) (lf 876647)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 927825091356885016) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028745) (lf 122608700391436) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 8117369123332002562084) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (node (lf 92487031319405306755432466) (lf 1116978477548273692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 598033) (lf 8117333079141820743688) (lf 598033) (lf 598033)) (node (lf 16980549813) (lf 7231952432688632627242) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 123156241842220) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669491) (lf 1135009369000722472) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 801730896981164044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1098981670956924988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826967) (lf 1008885487810969616) (lf 1826967) (lf 1826967)) (node (lf 33538661785629) (lf 9150666020136072118318) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437)) (lf 3227925)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 8264979093723850162192) (lf 417827) (lf 417827)) (node (lf 2105533) (lf 9150666024534118629430) (lf 2105533) (lf 2105533)) (node (lf 7047274535) (lf 6936777493816350752788) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3473761) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 7379517368183718068248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981897982089117834) (lf 945830694041518088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 8560181053094384680996) (lf 16040943823) (lf 16040943823))) (node (node (lf 83417800140907063963435012) (lf 1008895936393117712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 9150566931048665137180) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728661) (lf 9002839845076273135624) (lf 1728661) (lf 1728661)) (node (lf 66528440393833) (lf 9002839868166017318962) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 981883685752750132) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 1117024657037197352) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 828755793682972684) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1098987168515063878) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 9298275985030361579536) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495621) (lf 8855419050058031251528) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 8560172037099036901396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 909820593553129611) (lf 3260781) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026049810471) (lf 8265069170114444247064) (lf 61026049810471) (lf 61026049810471)) (node (lf 893021) (lf 666607518889443336) (lf 893021) (lf 893021)) (node (lf 7852679219) (lf 6936777503711955402790) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925125) (lf 837759151358033948) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995749) (lf 123151745122344) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856248573974) (lf 8117459179931387346952) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 1098976173398786098) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736280076) (lf 1008919577168183374) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064422427) (lf 1080963973643681836) (lf 33539064422427) (lf 33539064422427)) (node (lf 794719) (lf 882806686598234124) (lf 794719) (lf 794719)) (lf 8658034785))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 837753097467265048) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 9150666047623862812768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 6567806592340562624548) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 1974447) (lf 900805692213231644) (lf 1974447) (lf 1974447)) (node (lf 647241) (lf 6789149491433807593480) (lf 647241) (lf 647241)) (node (lf 13724936103172250681396) (lf 8560172046994641551398) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7896026202252887867526) (lf 131952334995496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 1080962874132037672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2040033) (lf 747678904554258444) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 1098979471933669432) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 6641530507245635469328) (lf 270359) (lf 270359)) (node (lf 846779546229620890) (lf 1080983764853276716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 1098986069003108364) (lf 1892581) (lf 1892581)) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 1134990677302935576) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15638012103) (lf 14966161420) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 6936804524210208047140) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 133603213615283) (lf 8264961085922410414108) (lf 133603213615283) (lf 133603213615283)) (node (lf 7584096329) (lf 6789203534629336137736) (lf 7584096329) (lf 7584096329)) (node (lf 8121147495) (lf 8117414162626811232298) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 136350381572140) (lf 10805780629) (lf 10805780629)) (node (lf 100617327796375) (lf 1080973869248479272) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 891802890870751244) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 8560181070686570725444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830173) (lf 810727101253910544) (lf 6509830173) (lf 6509830173)) (node (lf 11658900734477227950124) (lf 8855337974269622157364) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7852630117) (lf 6936714443421567451156) (lf 7852630117) (lf 7852630117)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 9150485859658302554128) (lf 1466531) (lf 1466531)) (node (lf 140750106329248) (lf 9298059835337991585850) (lf 140750106329248) (lf 140750106329248)) (node (lf 16577798375) (lf 6936804515414115024916) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 614469) (lf 1098953083653816328) (lf 614469) (lf 614469)) (node (lf 16040714415) (lf 8560280132286187012132) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331460) (lf 89620398571544) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325524332597) (lf 9298167905236374257692) (lf 64325524332597) (lf 64325524332597)) (node (lf 2007261) (lf 8117414143935113560072) (lf 2007261) (lf 2007261)) (node (lf 66528306077753) (lf 9002857882564526833714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 12416639157) (lf 1008901980485435436) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 990885382684229644) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 1098993765584830546) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 6641530511643681980440) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 9298167929425630068808) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 909808495837659156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946296333) (lf 3408241) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594852366) (lf 8855419023669752184856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241689613) (lf 6567779555349635563528) (lf 6241689613) (lf 6241689613)) (node (lf 16443662515) (lf 8117396146029278461990) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 810743593928343592) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 8117477194329896861704) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 846777892263657528) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 1008908577555300396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1098979471933243404) (lf 1827035) (lf 1827035)) (lf 17249050849))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1080947480969150488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 666607515869544456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 7305676355290286866468) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 1116978477548240924) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510207049) (lf 8560036922513145774088) (lf 6510207049) (lf 6510207049)) (node (lf 139104933028083) (lf 1044926380263669798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84626873552489231146975240) (lf 98966985670700) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 2039961) (lf 846758097832804364) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 9002893916859104002108) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 8855139796094808195088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1126002723126591642) (lf 1117024657037197356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 1044946171204288524) (lf 1925351) (lf 1925351)) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270539) (lf 7379481339386699038744) (lf 32438613270539) (lf 32438613270539)) (node (lf 13490495625) (lf 122608700719172) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630956) (lf 828752498637864996) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013707411) (lf 10939293740) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 7600959364060951412764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 7748434226463977652232) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7305793452179133595690) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780617) (lf 837765199141748782) (lf 10805780617) (lf 10805780617)) (node (lf 1107986675685277862) (lf 1080977167783411752) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407790235) (lf 1044925280483049484) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 8560199085085080240196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805813401) (lf 963849490866208784) (lf 10805813401) (lf 10805813401)) (node (lf 12685107357) (lf 8855364995867386429492) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 9002749779680795328532) (lf 7852564517) (lf 7852564517)) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 9150512881256066826256) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 9150666026733141884986) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 7453331363877431509012) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 8855274908481676066840) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315480645) (lf 6567707497755597504520) (lf 7315480645) (lf 7315480645)) (node (lf 70926084186217) (lf 9003056033251550101540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12147925139) (lf 819744752580083736) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 95660598984744) (lf 33538661720085) (lf 33538661720085)) (node (lf 2007189) (lf 7305793433487435923464) (lf 2007189) (lf 2007189)) (node (lf 13872528070710125199416) (lf 8560172053591711318066) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18143888187405) (lf 1116992774085738550) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 927840484519739436) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 828760191729549324) (lf 16980353243) (lf 16980353243)) (lf 2056431))) (node (node (node (lf 11074183301) (lf 3326259) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 8264843990133075312664) (lf 56628003282983) (lf 56628003282983)) (node (lf 113812943986823) (lf 8855446074954330406990) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 6567788577942053109796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 9150666008041444212760) (lf 11745419407) (lf 11745419407)) (node (lf 5302214727) (lf 7305649318299359805448) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 7231970444888118886438) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 98966985670696) (lf 10268893319) (lf 10268893319)) (node (lf 101716973625493) (lf 1116988373152940072) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761481) (lf 9002956938666584981512) (lf 1761481) (lf 1761481)) (node (lf 8389615675) (lf 8560172056890246201400) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 6641512492847125954576) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393267) (lf 981894675969933356) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 103361341259788) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248952545))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 810731499300421656) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 990866690986729480) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 765702103854563364) (lf 7181262891) (lf 7181262891))) (node (node (lf 18143082815497) (lf 3416479) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878454323) (lf 927827290380140572) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510206993) (lf 6789167505832317108232) (lf 6510206993) (lf 6510206993)) (node (lf 16980582645) (lf 6936777505910978658346) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598984) (lf 109964249595948) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407855638) (lf 900822184887795752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711753881) (lf 81371108376588) (lf 16711753881) (lf 16711753881)) (node (lf 68727329366109) (lf 8560280145480326545468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 810727101253877776) (lf 1269911) (lf 1269911)) (node (lf 68723570860085) (lf 8855337970971087274030) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 120953527566348) (lf 1925283) (lf 1925283)) (lf 3244301))) (node (node (node (lf 79791760605869320014209028) (lf 3424599) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 6715425574329711493144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 738665108095467528) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8560136017098110894116) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 89619861700624) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 9150485866255372320796) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698602707) (lf 9002812823478508863496) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 891806191956049962) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1080981565829988392) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 828753594659684364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 945863681135755332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805780625) (lf 1116971880478507024) (lf 10805780625) (lf 10805780625)) (node (lf 16980091061) (lf 7379535399074901999670) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 7231871355800711905300) (lf 15638241445) (lf 15638241445)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p28752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a80ec4252039407e360901e9ff717cc7fd4ff1842e3fc2809c40520253f661088fd8a02b16dc80a4fbd8b463ef2118c03f046108ce1088232899b16ec2664287842a0a1a145c21505150a2610a82888867108421945798b6e15e224ac4250929123e212848e891b10942464fb7842e3eda263c5bb098d13162dd84c4899716ec26542578426095a129c21304a509661098258851b08541464fb3814a3eca179c21705e50bde10b82f68a0f109c283425184260942227c423089d14ee2dc853a85f7085c17d42f5842e0bd217cc21705f10a3e10a828e88a3108c228444d88461132224c4230891112e211844a892310942484493884a124a2c0c5b70b0115f62db857c8af716dc2bd457f8b6e15fa7d6c4251f5917062da85c0a11f108c847504d842a413211bc211046d072e10b81caa0c700e48318130a15b03ac1729027022942ae0ad90a9911a1fce46887f29f6b07b405a8fb503a606aa404c80903ad429e01a842aa14b045481d842aa14703b4837482391a2208a421c8d1108542860c581c0a13f1b44215909d90ce231a84dc0eb20dd42661688a0aa12f0aec052828aa12b1fac46350938c46186c39c5091832a3f6a164c7a5059207a2847c0650c4a1142215c419085542360a08378a1171d1c2d18782a113173c11a5087830206b2842c195019a07a2402c85f1009420e0ff817ca1031d241e8507f8c36193a83ec6890d0e178a83dc14106e941e644688cf91a2233a83acd191926068c6564c7da0ea41e40d381a918f941e665581a3192141de30d864aa0eb328c64381a51a2d376e24f84b91bb540e63019038a0e720ec43050718f321e743bf506f883200d4089903b085541b655d8b8b00de289a835c1d903be05f2834c03b00b2022a415c85d1055419e6688c9b03463202832c38715e1418e00b808aa0c3016412b505f8c46187c3d242e5841e0b92807c7b5201d41763dc8416a0b71834026863900f622a645487db910e1f6a82cc03902e6024282bc2130c36094a82ac20120a70ffc20b50518e920f52827c18b038d413633480ad0519412e3d386cb0ed51a562f586388d231a5434885e2a093083404d82809bab289c05a8b148947290c4e380b514d912766ea849d1b92127c6ef449d9baa128c24e8dcca08f11942f5842a8947128c6eacdd91baa12d46e25045807e04c2821c4a509423e0a051c20d01460a02433c88710cd08de3018043046d41060768033064a3fb481fc7e902251fae44387eaa07b1a9c35287a490ef17dc104887710e622cc46b8817118208ac1c986d0a07721a43f6c85d0fd940e60218234a06f12d425b8c94a06b175c2ec8754a06717442e987549f7718947dd503183ca0b2a817c7c3040e105a816c7c30b8140ae3dc8784916f237446f88b6a05317cc32d820d01363fec13f88251021409e41d87e28e6b1d0c3d987a48e4f1c9c39a87a49077235c41d50258ce219b45ea502381a603a2810d0210bee17cc7c450219d1617bc746501f8206141a1afc40706bd40760c68189091d20c64758830a037222c3fec8df0ff91d0e3a287430bc5095610982549f77084c7dd50198e8e168c3c25017830615a2264c5bb01b2132280ac74b0a0615f2448c8931121404e3a08185076d40463a8900f8d0e1e92806c5b70ea61e92805c6df0f05072e360810305ed07260e481d90395402618880eb0229401e2f6822aa00b01e4801c8130fb323643ec500186420a7c1164fff8f6a1dfa7fec7c710c13fee104802f054208b27fcc3c103d122b646588ac9fef17542e8828a9feb0c847f9c7610da51f363e688c50da505b6384814d06f1058e0b6816303d13fc635f875305f13fbe07681149fdb17dc192822c9fd707bc0eb85bf100e23ac4444fe9883e1ab407684fc9fcf04543f4c8170e5722cc3f447218e421cac3d24fe582721bc40af8fe38e3a3f863fb889311a53f7e23d80929fbb101c09b86f306c21c7442088eb11993f6e3a3857c9fb317fc11940958422085465a4093812a00340494fd78e4a1ccc3d24fd5884a3f520b2c0f303d205940984fd58cd202b424840f381ea03cc0f444c98d2e13227d8c5bb0d2e13323c4c2991cb51e1e3c387970f110cde10b83371f613f4e0a0839902f920862dd84c88fa71f4c4104871910e21c27e8c2b905a521ae30082388f8f1f1c435482591ae20927e7c14303d13f363e688769f97183421d48a58c721f2e3e588a490db1f2c436423184220cfc1184fc98bfe08d240fc8d9103d3f1e2ff86031f093f1610882309f871eb438d4235842208d27e0c51d1ad9207646b881c904f232c4134239842208e23f0c5ff0c06372a0a5c8bd0fc1051e0a3814b00413efe0a48145004114162db80d3019e0084282857d0af619942484fbd8e8e06342be4fbb80ca095a0eac1d503a61cfc1dc876d1f73213447588da9f6f0cac07b82f69f6b02d40714fb384260b0c1434fb181ee1adc17b4faf83b6077c0e34fad831206342494fab83ba07840e34229841208a27d4cfab1f523eb474183011e2d3eae7d5831705fe0c4c7364fad860a0c6c7324fa99f523eae7d5830b0642398a7d5ce79060e3c3a7d4ce6f1e120c3c79c4fa7986613ac50a4fa589c6139c2678a1a9f47139427484d318453e8602e806103d13e7e7cf8fa1004a00a46a64fa19f3e32640178c7c9f3f009c016803318fd) (ReplayFast.packedGroup 6 0x1b42435c03b10d5460e02c8250a303101439f889aa2ff45fc8c08c2309c2284a8c0c4f509ba28428bfca15184a137c619517d95d62fcc1f28beaa1cf1afc873517b8e7e1db28bcc0b703da06ba8bbc07b22eb400c11551738de204e43d781f302b61fbc3fb887d11a614bc38e84350c5211f28b8c1970ea615f2823c7ab208d45be06680cf004145b60c4818722d702140408020a2d3060439f83b68b6b081c2da51678e0e0df28b2c6f9027a0d828b1c3ed04ea437a8b0c595035d457e09c86f10a59457616a86c506a5456e26e8a66a19f0f948674849909222528accfbf00420bac1bc515789de135c582515589ba2bf280dd01b0b7d454e42690dea2a30e2c09b86f306c1453e3168b92a29b053429d514b83e6057a8a4c6f10e353e460c381c09eeb127446f8f7509723e4207ec10101fa07a28a3c6710cda2f6a588c5910b26161458851458ce22b028a1c12d038143de0c581e8988b035c34590f6984f062c1ea4a1f943e311461c84e1184d311626d84f31889287e5158a1f09b2285a8a0c07121e1442e145868f221531062708c40a27f1a5c06c84caa24304f4890513d89ea30d25fec74117f944ee26884eb09c6284289cd139144e13a4515513989d613b4627513783c2425c1ea46518ca2173c3295135827a1be40eb884706bd046608c8125004144ce025824aa263199c146512f821a07ac0d6512d8e7a1db2895c5910b2e2c52894c2f91fe21b042be512780720232892c0f705e5411e2df90470ed522c642488b0a247141c29441d584ea0752890c6f906bd447e00b8130a227444c0af511da16206aa88dc19103d1446647381aea22f200c42a50cf83021cfc86781aea2271fcc3ea4fab83923eac0e3911301d144560fe8fcea22700e404190f2a22300e48168020a21f40b4045510d9a2e3b1412e8e7ca21719a441051098c42113a21fc43f098d441e68d8ec904ba3a02882c5270f0d440e2d3904ea20306342ce81c6a1ff065c1e950fd840a42ce3db90b2a1f7180411950f99f8a08cc0078ff6a1ef10fc26550f58e8a0a3284cc1fd0f7e426286cd0d908550bc612682f1004143760c090dca1e7061c0c48020a1bb0f9486e50f1826e057a877c18d038d43b60f4836f059543ae0c3811d0389422e3cc879d0f09144e8458513038943a62a88092a1cf1aec3d246838d060ada872c1fb209d438e31c90e18f96204a2cdc7470b361e12868c3e521a1437e0c090dd8e7e0ee27e7c7bf0b8116e62dc8fcea1b709d41dc50af8f6e42ba86cc81b10d1435e0f2817ca1ab3efc1bd50d38ea61602868c1810b2a07bc44587fd016e06ba867c76d11cf20144734bfd830a15a25fdc14106f52fc630d90cc94172fc45fd8bfd1415433602c8254a1971a3435450c98c360952863c17b01252ff61688bfca10b04e40af40e3a10a038a84cc5a70b812fc65fe854d17e2139c84c50c58c4a113a861c1e101d143060c1858f217f1cf42b441d3916a20c442681d3056d075639f876d03aa236c41882b69fbb3f744724bfd97fa42fc2728bf0a17f2ff42a684e917f542be2d490aea17b00ec11c501ba03606ba85dc46f0d5142e62fd864ea16f06040d750b5840a1702859c5a50b8142c63fe87f0a15f07f42e041d383a60ee284fd02d011d42160a588008acf1cf42b3505b8b7e1db4823c8c51115410e415880ca083226c4444a0b89d6282a816c05500ae07a2814c7cf1015405e33a82a8913f075c44f500f8d16132a805c015011540262fa909ea00f1a2c35448cb8e7a232a7fac03b1f893fb63d58feb8b2a16fa7eec8910b7d215e42b88949f97040c36082f891eb23843f9815e91e71dac2f7876c8a0b033428248f18b5e3faa477c45f20b521de18d887691db17dc7fa48eb87163f72474c5b72109237e253904291bb00ac82348d98e8a403a2dac5b52059235e104904091a30a8481448cb8b62405a45ec41b1f95224e0198fec910f08248034885806a402242fc7b3201508961048224856f102415b4281841a0a0213fc20d04fd0d8620383608497082c12542498416092215ac409056908ae104822a844f0824113422d841208b2173c20f05cd13ee20f84fa8877106c21d45698b6215a2403c85f100d215e42f88569093217c42447f990be1fe20ebc89303ad200e449880290bb224c44247f791261fda005c85d0015206e42e881a8fbb21743ee483f90ba20fa3e7c8870f9d21e6443887880a722f402948bb917a22ea41bc8bd106d20be45e882e90ff234443f48c591be2372427c8df109d20b646f882c913723ac44d47d191d61f42441c8eb110521f6475887c909b23ac426484191d62102459c8b31189216e459885a909722cc42547df91961f7a342c8d90d09203e46b880e8f8b235c3e2487391ae21ca3cac8f10f2922c647a8794914323b43ca489f91e61e5244ec8ef0f29226e47487948d0b22c434245cd913a173244cc89b0b99225e44c85cc901f225c2e6480d91421732405c89f0b99075e40681d6900f203c0eb47d59016075a3e8c80703ad014e3ea805280171f4400547cf8f9e002a3e4c7c900151f163e2800aa00308242f79000876b10141da43b7880a0eda1dcc4050771159e2d885668a5b16cc296452f8b6614ba27ec41f09f916fe2d785bea12f085484b50918b6e42427edc5b71fb541861099060a0ab0e8482a40a38cbe)) (q (ReplayFast.packedGroup 6 0x28c2f186bf238e014c64d40a3826a17dc10486ad083e176430380ef092632a405182fd045a2044439880f090613f2051c6070bb2316c10482f905ee0ea41b383630146326c64e825f079232b430a87270f4a1a9c32940ef8d5a158c27e887b10e620ac46080ef195d091639b864e8277010401e80ed195e00f40208515097632aa09ac29d0526328c8ec8c9c81df23b48e68ca28017318401e804101de002c0768ca9094a02ce28a8caa80a7097c656864f0c9a1a94393400b98c203bc2ee86550d5a10bc01e80430082008c008800d083e002c64c8ca9041217dc04e80b31022014c17e889906420c6c17c82f7194632841d483bb06c6327464d8293209208a40518829048a1f3a059c5d70caa107c439880f0f8a13ec295843923b9014e7fd8cae80173184077803d0086002c24d8cc0801731840058311041e19543568023083e17dc8ea80b31ff6478481f8811102e067c41d8873101e22cc17382e509fa13ec36986d10e8204f41c585b10eb6057c02991530fdd02ce0118c61007a003c39580b18a2a350a005c00b0d0217dc1928043007a02cc12385d70caa1ab42178431083e21ec464880d09f61b4438680b10c1a193c6a340b1885e00342eb852b089e00f4699400b80461a042fb91d5064a010c01e80b3048e1954356841f0fda206c7f78113112608ac0cf81a5052602c40058135027617344598fcd0da61b4427e873d0f4e0e4c47a876c8277175c01e800d048a04ec68686f719ba471c66546f799b21bbe15c825482771ab4217803d0046003443b84fb0a5610e4227813a8d03010c01e80b3198d091e1048cc6816703bc01e80430166082434040b38bde1954356841f048e02cc407424781de00f40218811048e1a0666084a51961091e15088928167008c07785d70d5a10bc01e8043001a107c43984fb0a56113c05987c5087232fc696832523be04ee28a8d2e81670274660832501664782077c03d008603bc6638043007a33b2077c24705aa003400880230082010c01e8431085e21e433486550d5a107c10485f70276479c07680ef1022205c62c8c57195e3274412880f11660a8447688d120921b4c36886810e7e1e9c37788a1109e0eda123c03d008246fc09d80f101da327a09dc5f7001a00440118041008600f4218842f10f21ab433491e7102e22cc36886d30f4e082432a841f1022203c43985d709fa13ec2d8852b0e7a113c8f484bb00a6031e28a8ce680a71bdc104809b11a21f1420486810276031c123843900a61e528f4cceb1a66026c21c87c4a3cf3fec11691c9852633aa8dfc043007a34ee6638ced897632c628a8cc290f321e444cc899061e0c4464c4899993e0c9465b487985fa19a42ee85d70d5a107c17c82f70752226464c8cc7196a03b418e820d0136472465c882906c621e43e78cb309f60144295844f197d226633486650cc2175c32a8209064a17dc18d8c5b195e327465091c906c6209c64d88990c1e47b46564c61885e10c401e80430082008c008800f001a32c46648c6101da47bc69d8d4b054217cc8ea8d1d19da20447fd91bf05fa0c3418c8d4919fe343c8f491e70bae198433291eca3cf318424884930d163fc4393864f0bb2185c17c86a7201933b601e8023008232c407680431992352c2f991d51a3a47bc69d8011001e209443991eb05fa0c3467f8ced0926158c27e86ab23cd33b62ee866905f233b41d491c8a3d700f40118041196203b40218cc91a9647ac8f051ef807a129c6a551ed8e4e193a8f5c1a50a2a35128f4c64d0ca6176430a82f9077e1c9a8f3c2f907520eec8e48ceca3ab0a748ea51e58bba0a328f1c3bb209947867f38ffaa3bf1ab407681a50aca3fbc27e88730fc547762278ca6a3b71e8435451d987760a328ebc32303463fba8dfc5ed045a08a4186831904be33fc6878cdb06c646fc2ec8256a3ab0c7c0d18fe70459474e14585d704a91cae19282090d5a03b40d28fef0fc61cac439881709fa224c2b18565052634e467591d18cd2124a0bcc17902d607a28e7c8b106c1473619382f907520eec8e48c9ca397183422f804d087521c619188710346231c3f58feea393196c14d9048a38f0d8c12b51c58e921e028e1c60f2265470640f87c8a37f0bf418c82f706c6343a81fd03f1ff54536384914ca37b00dc11651bb805e00a464451b99166090e173888507ca1b4a120c20b0482090c8144007800e0b9a41fc2e7107e20328dbc83b10b146d607580350226409c17251b388f605cc04947d38fa621a2821c7c50fc522a62e9823890e31ab47f9463780f222a431b486f863608aa2bfc5090afd202e438880a8cbf1f3443740a38cbe410c051469584da00ac43488630fba1f2c03d838b0d2946c60068234a33f0a248cf8286a35f210c3ea51ad88ae10aa8d5cfe102b546a60758112a34f1c5c5055177806605541339176a34b177437550e1a1c218d28d1c03721b208aa8d0c04d02aa01ea89dc669015a0a3a871c65b101d221e2f690e3110d3e961db80a2984744ec7d28c2309aa284a8cfc5d7002a09628cec05b089d466e23a86508207040c36082fa88f311e48ccc03d0865465e4568676a32b0a2414385d1001e08d28c9c113212a1b428c8c6b705e9463e01981130fd208aa8c6c619089d462e35880f109f5462636888b3102d461e17a82f30ba6004411c51858d5e) (ReplayFast.packedGroup 6 0x486e0ef837ca43304dc82447c980f21f643e450b787c242da88ec10d223910de21b852f8de214ba8bac13702b544760f5911d02b53a16232845f1d090586086816080ef45d403b5217878e07a2423c6f307161c72374c42d0dd218123fbc847026e1fda90ac4d909de2f22909cfe102bd48463b287611e95483e27f8560a41b1ebc905c15f1fc21c6a3fbc7f702bd48260a6837aa40f13bc4fd408d802e02328cbcde11b9a115c6e94f8b9a8e3e1422c8f8a902b465c40a520589e613644fa51e181fe4782901c4dd165d073e0c191192259073639b8650836711ec04841b187760d420b0c1b1039a06ca0aec161039e0572900c1d103592fde5fb8a0909be2fe28ffc5610a1214ea8dac3590d5e46d28fec06104ad47ee7a68d0d08ca3d028fcc3a5012547de5a291f594a2043456751f3a3423a2c2568d78a3e3065c1eb51ef80ca0952880c0bb1af13f8e3798fe3220147b650e84d1144947ae36591489a6b34d46a484571a5547a60cb818d0805479e0318535089d47861de82f8a3bf1e9c365871aa3bb003c00a8090a3b31bcc09b889ea3af0e4459051d5804e32f28e6c3c10519471e1c583931645470e5918b330716291a8dfc0f3026146f622f84651ee146ee07e8506a3731bcc38e4e87919e22e2162c2c50d3135c66b88e87094e35b26b8c4b9093e35c28d0c4ab096635b2821d04302293e567c48f95094237928bfc02b08ca012c40d87d700f145de0fc81c0a2d32cc433a8b90a2c300d43579008a2af1abc07582e68fa71f4c40d4cab81d632aa8aac015051514160f08504a26b16cc89a42f1842e0bc28a9c661092521c62f78870a2830c648bb511b83de4582880c1f122813e9607f8fa49a5f07bc69748938bda224a62dc03318b532a62f58ca8a1c700b48eb427f853609fa86fc2652385431601b91baa1870f948b441fd83fa440246ec41911b942ae01d8fc8a0ab034c8074fbd8f7241522dbc5b71f79425622d84611d0909fe04d865b04fd3eae0fc8faaa0b3016c2389058a0fb185430b87a48ddf186c37744798bfa11e2824c6f306bd41167f7917ea07f06342be502786320c74664501f8f421e7c361907c9fdf3fbc80f84db09e630fa80fcfef143613645124ffb8cc212527f7c4f109de135c50e4fcd80be07a2698c4e309ce13945124d1f9f9a347c698845b1a4d347e68f8fcd88c63f3268fcd311a3d3f9e30782489f9b119c22e8f6e9a63118422a8d309f4b078c69dd0e705f134de2dd80d303d134be2c485be9a5b1a3c2f14cf9815615bc2494ced8f361e7c3bf4ce783fe23a466e916a8e3f06041ee87af03de16242df888d1112222c467884d0ffa1c7c8098311035933762db911a998307e48114cb183f6105a655c6af05c932a622b90a698f712cc63d4c9d89ba2ef2300c0331fce08aa1a3c601068e08ca630c87d1199317e30083410465316e18c822a847318041a0823898b3134c5ba4c578c02232247ac0272341194e191865290d70d1c43548c9807608d2059c83b041e203c1738655016522660bd808a8ca7069c3b18652912709ac115487b806a10ac430883b01d60b948a8906e8faf20743eb4879841a179c8714877807e08d2368c6ad0da120ae00d8130905303dc098481b8c1e012c13282488d2b119434a480d807e0d147e247cf82e2022a3e6c17b0ac11e5602c80908e8303dc17c472b807e3f1237bc601068e08e2341c5f923791a0602886130875194e35684391fdd18460f987af0b7e41e438e45cd827207cc3d590ab0b7d15a61c98fe48acb1744146452b8f9a2192252c6b705f103262748ab0818b031406487c48227044c21cd0950da5032e065868288631b9c3bf419f833e14a2213c0f72089091e35780eb08562184434886510761fb48dc419f884e407a0cec325045504ee02d844a826b1eac3b840ef8ea6065c1ea40c78b221c6c83c85be8163019486240a3a2ae455457b4053a04e0b9a027c1d92185002e01e80431a76002c63086ad004608242fb813b00a60c948ea80a305aa02c402782931126204440c8817104a21cc3f588b309fa3fbc36986d1033a06943d3873d0eda239446d885d109a3e942b440b1864a1ab401e8023001e3fec8f08811034a21cc27e8563092614542538d36809f008c09d8c610bee014c8ea832504121ab401e841f0162224c46b88111032205c43987eb116613f427d8fef0da61b442d88139033e06740d287a70e7a1bc43b688e111ca21fc42e852f0ad202743e7804f03ae145462f40b18146008c09d8c610bee014c8ea8325001600f4020800f01de02c43f58fef018e0a341dd851518f902c62fb881923ce476468d40a3804604ec6308053007a003c05182a1016203be150872a81670ea414640a3804617dc8ea832504121ab401e889311ae204440c8817103a20ec43987eb116613f427d8fef0da61b442d88139033e06740d2873d0f4e1bc405182e705ca10141c58fe502be1fbc420884d10fa1f4444d916521be14bc156861104be014412440a38a2a33e2029c13b18c217dc00586ad007a010c0208023001e014c44c80a3054232ba029c13b18c217dc00586ad007a0104011800f026a014c650831b0147028c1164053801e010401e800b026a04ec63085f70d5a10bc218802300260044006842100a608a4051c81110e613f42b1849319521594059405398b6))) (q (q (ReplayFast.packedGroup 6 0x48263849208a3df18948f7483f841e20fa063c7a7018d195632a828c9bb3376425592d4a61f4c3c25584b31b5d4c3e7a084ad1b694c361508e50a6171ebc2df4e4784c609a472353099d6e3d1c12f8e72a60f004400b80909de7364477952d5893212cc6e24e55a5aa0a8414d8e54a5ab364c14a8d6c9b234b546c853058cc21232981c29b05423972949ce9d252637826eccdd9093612b47bc4dd99b9a125c6ec52d585460a6414f8d649b234b546b582951b214b5615092d4a6033b24740825f1ec54bfe5b792fd89d22db297dc0130032024297ccdbd05263bc297bc4e517114bd622a84611eb130fe27284e3099e30fa976c05925654a26055857303312bde9448af69bff4bb40d18dfea5e7358c14b8e3ca5e30a7414892cb04be3662977cebf1cf6097c7a94dff9be237fc12f8e2ea5db360c6b6825f1b954b5e96b8c5989d23162972d2e525b141d663e9075035209ac9604c139826134c60a4af795ee134c57e50d9840a408a83ad2a720ea4b1c0d18df304ba380266accd521b209ac12e8ed48c3f187c12952eb9d66340412e8e6ea5d30dec17d42c58c3e0b1230ac61525cf17fc32652e59ca20a6c6b44c9d978632745e052e3853a366a970cce904c6332a96fcc9304c6320266cd2dd1a8e098c66c52dd84da098476b52438bfe490a96dd2dd1cee4b6c66352dda5ba4b6c12d8cd8a5bb343412e8ebaa407480c59852db84ce098472552d99cee36d41498eeaa52b0a8494a52d585360a8c7295297a5aa4a5a94ac25d25294b5e5bb84d117114b5614d82a11969480e9018b28a57b4af476b8e9d04ba351a95ed2bd198e097c66c52bd84d64af2933c04b24cd4b4e0ff80e8a5a332142328daea59f257c5544c8b9916115c6494f8d88ca11647c652cd8c6618c455f52cb853a0a446be4cd599aa330c12f8d40a5932b9426e8adea58f35dc12e8d86a58b080c1ff905ca053099c12e8ebc80a3014481452c39902097c64952c19aee09946b150d99d2e099472346838d0617e401b90d8a0df03b42fa906ea57f17d474f52bd9c96099474e52bb8bda3e72957ce4919ae331465982631971335e957826904b6335a957d2af1a15392695d826d04c2099c72452bba57239041328e74a57309ac12e8eb89a73125c2558d38a56f17c42f58e9ca56b17b42f985f91f094ace30f8254a563187c1608254a55f097c667517f84ca45fa67bc6ad0d5e33da956cebb052a3a8a802c25d20094aae7448e4504ca32f2954c6ad0da54a9e9538d191976097c66852a7a54e39fc1328e42a54f09741358ec6a523097494852a589c613944d952a396de4a865b484dd16d93e8e7d18c32a53f1344612529d96de134c5b4529b9c5e118c6564845908a338c2308ce8908b119c4225299a53234642308d10a533119c2318f52a52f320c14a8c7ea52b0a546be529385263c0a8e4cc952392331a802c04b20094a4602585f3200b00a4802822aa51f00cc652528d8be2408234cc6630d314a2e2698bbca51313942678b04a50f049c8355231a4621582942cf4d054239d2941c46108b63cea41bc853106e032a824cdbd054239fa779cdbf1de60a4c74042b584ea0ad26e8c4591ba121162318ef886c30d8442282b49d0f3a1c35148bb91761a8a7bac1db03ca03a2280c5010ac1074682481d1076d237e2cf877e893b12747ba88df097612dc7bc52819f96453293fc051049549f609681c89fd71e9c7f5527b820e056a7dccfb921b9211641b8844a4f31e9c867527789aa30fa93ace171e120c34737525785d2495c1e9527387be2bca553c1c70a3207024afd27312be2a9a939c4ef09b22aba7eec5951fb949c66d984b91e7d498e0549262a4030434900526f8c3a11422bfc57f0b0112862508e308f0b1e0428b8784a4db1adc17b526b81a6131a934c4d31605499e0149005044949961c89244a4c7198c14752618c3a1122787c3091e1d497e79c8e1706223c227fcc6610921279627584d113c91e8e3d1924f246e3fe292ec9e709ae279292dc6630515496616b9120a4a302a40f4413d827a494292bc1df06f149563d385910b7d3ee67dc917aa4a7005422648e78e7a163c0c188e6a4731b2c3d79238a4a316240c188f0a49f198c14451ab8de204e48d5871c92bf137455245038b42140a4aec95f12ba178a920c6150c9946de278923aa1ff0e64920504b8bb2177434c48e7835a239c82543f1a36e0fc2177c2ef21fd49361bc837702920952925c7ab021a165490052458f4e07bc92252498426085c1bb52478f3e1e6c3c0524587d64912900c1eb0b7e223444587f30ffa48040ad52458b2a1b2c91cd2390b7d490e30a864a9a5b1a4c696487d85de0f4a281c503207d10de43e84369233245c48c85e2a4830bb4846523f9d1e1164744487d8de221f4466871ca47b18b43198b30a47727d426b89f2a473223444588cf118a1c6c3c7904aa46f029414552358e7a060c3b588e7035948ce8b18181109e20227eecfdd22f5058605d8160a45f48bc2b0460181da1802918c50b0a7548be27f914ca16342c40ab522d87760a22915c01b002e036a914c14d06f9489e2848580a44b07ac3d38595026b3f7409a52238f361e841d18738a4430e7c39c521f8f5e2e3a90ec10d02b5484e22a8e88a2cb0fe41ff82f88df3101c37c88b122c946e609b838b242646e221bc139086d) (ReplayFast.packedGroup 6 0x8a62fc82288c27184c93f53c38f3a1e020eac3e303a94b1e9c78e14884b0dac12b4421884210946ec52c1a58209ac96353c18cde45ea9dfc1d9082d4ef695e8cd50eca4a9a9ddc1fb080241727dcc3e51f713bbe1d1902e9d371eb431785689ccf3a6c73383051ce51e263c48f611dde0a5473e4789a7761e2474c53bb85220a7c78052b18d1613127d8c0d91f61079e1cf870106f20ddc0f3814925621e929dcc70106ee424c9265013830207bc3d78d2f111a222444588cf109a1ff480981ad06060c448a453b783f60ff40e253b583e63fac4249218836306c41aa51e9963a0e4c5224e339d1a3d0c18c8e329cdb39b41908e149cdb39b46fb830b1bd539b618483231cd90f168f483c520694ece310870923394ec61ce907aa03706042c983e10176406a9d7c4dd16d115c62b88528a56f04dc1c5914aa42f0dbc90b52b58176073a7dcc7ab0b2a3ee28d2c5d123491b7695a92b71d16179c74446d78dae1b742f153ad97f213ac50453ab971e0e445a746ff8dfe1c241d351c58f7247129d4c28b050e199c1e953a78c421bfc22853a58966360a9bad3751bc24dd42558dca892b11442eb8494a74737cc1848e68a74313545ba539f81a6033424842e78d5e0b9a003c3ab000e0a028d1c5f9234549be345926ea73b11c489f47678ece22de45b86a2a73705048fe424b8d5e0c141255399a7324e6c4ee807513794e6e0398071148d4e6659389f300de2992914c70924514e5e21e9348a72b08043f453938cca15b42494669815a19a414553918ada4c629c7c30f06420c947074e159c2a0c3418f8f169c2b389c1838e14a35f04dc8d79218a71b06041f281ae839f163c0e753558f7a4d52940d28102d94cde14380d5266d4e2e2ec85d30c9d4e2687382faa3271ab40769192a70f0afc12a4aaf877a0bea403c407026e201a064c0c91572134c55740c989a203229c2c82d10650ede3c783b6827b1ebc09e487d8e9a21f29c1c7492055405e05d9016a7030a1c144801b26f9455612982510bae45529bfcf6705363bd20e8c3df03a14d6e3de935aa4a30a1c0529250a6fb175c2ee82f924994dde9bb8de50956373a9bdc5a70b694de625884af1b99089e2f68226a6ef12b42598f88a6eb12b42598f84a6e7378438b8de4a6e33d4c22d8f50a6df35e41488d9a85cb12ac172536d8be217ac2fa8f9ca57f17ac95f5147a28e2f5c33a8c54a6d7175c2e8864aa6d3176c2ea864aa647085499151c18e020de2175c2eb06e911ae2fe861908d6193a72ad0f30381228e72a8efb1d160a4c6e646398086180e30184328493470412442e5895a12a46ef424b8c1e0d6413186391146207441d824b000a0b929b3c03f1f910146105805098f713a45e44c6b98f631aa09ac7ab02694d9635684fca6c7295c56a810d169d477e2058e6483a30e1416b86f30e7e074446691de83a3210442681d0a08f16540f79046a6c31da43c886a2a6bf102c3c050538746414a9aec6e30db2178a80dc1ef20354d36199816c832b06549a65119a2321daa869d0d309954d6e1cf8cb0a6b30e5c8175357832e1d4c1e95355874a080420b53538c3246729a8c9e709da2e229a7c6930886132a9a6c19100414d2e34592409fc70e2c7f147458e8a178a869c1e50a7516060f0858098f3065c8694c758e961d3c2f14c6d8d162082634cc69095e12c46364c6998ea31a42598c78a693034c26553478156124a9a2c7a1098214ea99ec05b267d31d699e851518e91c0e30b87030bc54d0e15c91ee90df09a4437534185560b4a99fc03b012131d663a84b318c94cf625684ab18d900960708024a67709a462d51338c0e1932012c02500f11a56307804b10c21a5440e9132a6731d842f78676a17b42f42e790cc97eb13d42708bf4a66f493c99ad13b10414cb638087a48ad307c40378568a3a302b48e8406580ca4cb2999c6450c7e178a91fc6ff0e713e863df868b0b82077426542599f420962742cef71df2117c6714cbf997e3a1491f533193be01c4525532f950601bc501532d8c4a113265fccc5197a115c65f49bf80ea01cc4df5131878644c285dc5d70ba2193a660d0e705e923660c090dd222e45e235ecacf00de28f235cc6bd0d721e9235ac47b218d1ace35a86b30f491bf60f683ed016a06ba37dc6fd0df6178a3bfc7bd074606e22ddc6f10e3914be09c852e8847036434b9321099106e61fe8cb082c71ecc3bf407d8d161ed435480d320aa330402d807d08461a2c41085bb0f6a18648ce8163037217ec32786ff0e42236439a87470e8b00742494163807202440b1916d0bbe3eb20dcc1f9217606e40e187450efd42ee8bb87810e8b1d147d641b98eee06e43d2853903d101fe0fc80e880fb415434587b52175000603f800100f94cae2fa88850d5e10e2994c44924c24c9e31087a4a64b18b45a7532384260b2a990d04d0595017e02f844a8fd305040be410f806608ac3f4810ea63f023c02a805b09954c7602d808ea63707b41f680b5039d4c66332848c91d718cc475531787fa0e8465853158b561e1a989c79f0f2e1aa2988c6410c8e1d0a96ac6e70f0d045e322863f0e8504462fc80ed231d000e08b800302214a0e9418f3f08aa3d12438c02d10e10b1633182c4a56f17e495b4427866a109a90cc38b24310bbe3a982ee912700a444950ff8e0a43fa281c74b0a05)) (q (ReplayFast.packedGroup 6 0x24f4315c21704220e0410d8e628acf24f410d806d12ee085c108839f12ea0b5c8ef40a1835a25cc050892900da25dc10b8211080224f42b3817112aa4d6c10d897505ae39922b3c0a112524eec20081ad12e6085c00c8213002624f416c830f271e3abc12e87cf19e10b6649e890100da25dc10b80190422004c73282d712ea0e7448d81af811601bc65d41ad814224a4362821704220ff4096835282e324f44c2821505a2260c9b4862b076d0286362821704220854050898702e226140d6891b035e25cc1ff834d06a60dfc1cb8107127a25d409b82d90ace0b444c193690c57255431792f88acf24f448d81eb120201bc0ab87f10fea1ff40a58fb512a90b661ff83b705a20b644aa43b7927a2614108898306bf4da43178e7e85b3084448080b51ad506be0d6891b02e226140cd801f0422004c17e8391021a04c40d782d9081637ba16cc21708164e3a0d7c217042238341878dec835b05c44c280a1130e01b44bb82170422084c7de8973035a41ec4ba8955070a0b5c731821b127906b605089871f7a25cc0368977073a25d449e82d7035a086c4aa41ad842e08448ef41718142261c3628217042205c44b981ad064a0c44086831d1cc60e9448d41ad8d8a02844c3817100da25dc0cd801f0026153c4c081ad0b0616244bf874710be155c48d81310816078a0d6c0a1130e153c4c081ef0d8a05c40368977030206b42ab87fb109a1ffc421897300da25dc0c0819b003e004c48d813103c60dfc1cf8975026e0b5c1db835e82e3085c10883a307fe0d32050c19b00da25dc10b801f0032084c00980a102e2246c0f582d9020e04c41d193c712ea25541fd9087100623940d7898305a224f4480808b070e02d40378c8487f716542a7898085b3066c362806d12ee078c1d1840b1129078e10b821104264f1c1a8897512e60e0c16b810d1c1905c605087570d8a05c20d7c7a9278105c61d2935500da066c20182170422049c1a840a18d8a085c10889850d9625cc04c891b024e0e841a840998b2e24f40f589850f4e01b44bb82170422084c1c9895502e202644ba9229072e25f41a8813924f502660368977130a1e9c0f5809912aa05c41c980a121e105c639f81810fde1fc442687fd118a43740d7829b0ed903c60f590b1210d028610885d50426176c037890108163924168864a81330e4c0f587a700da25dc10b8211069a0d4c1cb810712ea421c8ae87fe80db23e410b8211042608543b893c512fe24a42d8818302e20fec1fa8987079e0f442c7873d03b2077c3ce879706fa105c4ba837f07460e842038985123624f43d386f303d604dc04c86c50d8e1b241a9810703c606b43ff87fb0fe6210c44187d11136055c90c91511196159c050865d00da03c412041e382e2085c10a93c512520fec0f189868133085c10a93c5125205c41fa83cf03b20f443cb84170742246c10981df0f3a0df44ba83fb130e0e8c4c2893d06fe1dc44bf88f90132078e1f68954813304dc0f586f30f4e101c39e858f030616c43b592352232238447288db0216042442188cf10ba075c44d921922a21c64465856701321974358862b048105c610b8215278a24a42f085d512e6201484083cf07a2261c0ec81e103c61e5c1f58417112a05c447386eb05b20e94086891a91cf085c1088e151d050b6610b8215278a201484083cf03b207840f183d10f2e105c0b88987112a084c0ef879d06fa25d4494897307d61dc44bf858f05b105c64c38895125225cc1f585e1042217541098013237e05c49aa86eb127a0b6e7658e8304ba347216cc97311f2085c108801d042638847138e0f1bde37f49c9852105b60b6470f8e1d0906121449e80370bf2090244ac92912e60fac10b801f0422004c3658985074a246c098810d271e37ba402c973042e08549e289290ee225fc0c183d907f2261c2c793f3123607ac897810d11ce20144c2854f112a26029f9c97327e615444c053f387f2261c9f986cb0aae26129f9c3f9130e085c10a93c512521dc44bf873d07b2411a44ac77112fe16240f7889527c11dc60cb93f287f7085c10a83fb21011dbe3b8878b0edd4fd61cb81b883a709d433f81d30d454efe3ce879907ea4efc1e9515d8de604dc3f98843119e056c90c871b020e4572298c531016131862dd8c610a5d4ece544866f151530b661b8afb0b1e30b269fd3b317f51d4601e808e8e9b10843a68751266533de67b8cff0d6234fa4d6c953122601cc4d653f3842e08543a983d6a7e3053438491fea7df4fbc688845f1ea54fbe22c84571a314fb62fa842a9e77117c79d53eb83f22a9a9f4c6dd231d4f9e68284571a154f9622c84651e893a4e05f84cc897f12fc7494efd88ca3bf29f1c70106f54f863d585be9f2b0fdc6584f7b8f720fe420b4ddb9f2a376c7bd84a71b9d3f8e3d68fe2a5974b2c979501387ba162480953df8f6e42d2697c7af1a5d42a62d28786917b42a4985465f8bd2197c45e53dd8b4a16d294bc3910fe6233c0ad83230e3505861f38160a3934a5c8e453c587ee4f129edc3f703f642829ecc40b1de54f5e1c6839314154f567a793d3897236da92ac1f324a94f4620592a6a79f1f040dc4fe38c5a3f8a843c3e5210d4f363cb8416a2cb459482e53cb824e0e841a544818902232a9e4c1e30f494f1e3808376a78b062c1e7410f81da043a93fc31b2345) (ReplayFast.packedGroup 6 0x43ba44ac39f278d217610b8213276121064d083e3132520161088213042a32cc1488cca8ed7007410b8211042608549e283d1079e1e740ef92cb06fa19744a9823d1341197600e876d07da08f449640a1842e085405088ff122619741f683e30ed5197607888fe81430284275865c8fff09d44a146b184260854148829f04ba3aa210ec01d0bc2085c10885d50bbe084c2ed8971123208049aa835b082e25bc3758957073a1b2c4ac823d1d623b2c1838e4c83fb13c44a240a183fa25c4050854d135a087a0fec1fd04220854050821d076e3bcc49c421d83fa40bc10882151de623fc49c85d50bb618a439b896f0c9e1e9c2a2855b12c615a448b41fd803a084410982150eda07f410e83ed07d24b2c495823d26b224b210ec1fd0d621db400e902f042e00642ea82130bb60854009895b124e0f441e783eb0f3a077c4ab837d02ae0e844ac896f0116245c2a6823d0f4e193c475821c8d630f8c1f2892683fb1db400e87c30812085c00c8213042a004c9e282d903fa4d6498b8157011609e41f188ff12ca256448b896f018616c40c2823d00de07c435891ae84f3241c4ad827912411db610b821512720fb41f18943278a24923b5c907278a23ea358c3ab199519764da865d12ce085c10a83ed07c626949e289328cbb03c44b3462b873e192a2b3c20120b90fee48a907b12810ede108821327a24aba1adc21704224f2a171c3e507da256a0abc21704220e8c0ab42e185c20b8c4ad83e7125d0b8e1ed83dd124d0b864ab898b07c224aa16cc2d912ae262c1f1899085b30b641ef83e912b50b664b883db135501b61d9835b06ba227a00ec06d059e007213cc06f043d09de3da86a882af1b941a6401d84ee0b6400e806d02ae0b8413c890e85c30074036815709ea13844d742d980da09dc00e8157122226c426f89b284f313744854277859a01b2120cebb1e9a097c73b421d8bc217542ef85db121224c44a2895d016a087210fc211042a4722050c0190026028200ec01d00d90876108821303c74b049618c7e835b08441098d7f1ad20974642401d82ae00720b8c25b25b100762ef85d5003a12440098dd90a9a10ca0aec5151bb1055e06c8697264503c610a82111de50286045855b011d0266086806f02b901b64aa893d035a246c16c8975026e055c050806d12ee23e41098387013205c42d4862b12e60ffc3bf89871252087437281e32052041c1fd80f0843b028410886e51cf105c604c81570746159c4b94099835a246c0ab80190422004c04c8171076e0b440d7890082e302640d681570032084c10a8013043a3a9412e8ce102e2022a10ec21d043e23e4036897702ae0b644ba809904f209dc14a865d0d620b8c17082408d63085c78a465d835a246c0ab80190426004c0b88901011601bc668462b842e084410982151cde3c24772862b1d65026632e82d912ea026419e840d0ed5197616c8975035a01b44bb8973074e16a204cc1ad1236055c1ff83fd130e026449442d992aa19741cb8973127a086c32e839712e60e7c0ab840b02e20b6232ec1ad1236085c109922912fa04e40ab806d12ee007c108821500264f1c1bb8375130a1bb43cc87a103b6079420b865d130e4eec1ff8929026225cc4aa8181021a0e446f6911d0526381232ec1ad1236261409c8157014201b44bb873f0f4e19744c186b10ffe2552358c1ad123616cc0368977080a238446d887f113614bc33e8435099625ea32ec1ad123602841688901127a07c40378393241506b610b8213035a4ec44ba41ad8402055c050806d12ee084c0d683a50cba25cc7de8121130e24a44aa873f030220148618841120202d43b6880311ca1ffc4c1893d0d620d643728d8a908301b44bb865d12e63ef44c381ad074a048449488052186255410885d50426176c10a82d1127a260c33792db01124b644bc864d06b218c476b480580da25dc0d683a50cba25cc090892903023ef44c3873f12aa055c0508855109a200c46d876d12020b444c187ff8f5219bc3b4476d816a446c2ae89808cbb06b41d2806d0cba25da0d6c1ad04021dac49e4121842e084409083fd06951dae4c28211042a0e24358898326d218bc73a8ee91e9a0a544aa46b180da25dc47c82170422084c10a87c105a2105c4aa89010b5225cc1fe8929016a35fc6c78d9f1ad218ae13c827705c60b8410f821d048116a616b862a835b055c0368977042e08441d08973127a0b5c4aa821b23bd055e0368977035a01b44bb815712520f844aa41578d620e5c4ba83a3130a1bcc49e83a112360dfc050806d12ee0844109821512aa055c168898326d21eb43178719119a210490c83ab25e239720abc76b130e1ac41cb89750742246c09b83a3130a1bcc49e837f07b2028403689771202055c0f8806f020e48344c085a903911dae036897707c62552358c3d900da25dc10b82110d6225cc1a6834b0dce261c1f2876a8d6301b44bb83dd07be24a49dd8986835b06b44b940a181420f64362806d12ee085c10886b112e60d4c4aa83e10ed704b4494415792aa246c09b893d0032084410a80131202022c03781570fde210490c83ab0e7b32d414f8cea82af07c403781568d6302840368977035b0f6c4aa40a1835a25cc05089870d962614358856712a91ac60d689730142261c365898500da25dc10b8213278e25d432ec2d712aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c630823f0443088c11082df05ba01420d7c06d003e1ee417193f5042e028410882151dbe394c315893f035e0c3c28f8ef485c70574050801d0422175410985db042a25644a082751d4a394c12f821b0ed50abe0ae80a1003a084c10a896b129e09d4752862b1195057610b8215003e420405080f112b502861718211042a3644036801f215e028410b9081003a0b440ae82ae85c701b400f90af12ce028427484d112d601f44b042d99e420ade2598da28563034c41042af934e13a44d242ad842e084c09b8139128248a44a440a18562007c1b087b500da007400c82110426085400980a111fa23fc13a83db12064c5c9fa808b120a08f471e86b11009028600f806d27760dfc1b087b520320ac400e84090422030c0508939129609d41ed85b1030a24fc98b93f502ae24544a0895103e204dc0eb87d510720adc3c6915c814301b400f83610f6a40649dd82b1003a0844109821501420ab411e82af04ea1972157c01d047a085c108821312de25942d88185055e4c5c4ab82d71c7e0c7c0918df8855f007406184090032004c04582af122d0ab600e80c306fe102410b821305b225944ac85b1030a48a442e8963055a245a16cc3db05b24c5c42e898885b30f6c00e82750032084410a801301160b649fa891f00de1cf216cc01d01860dfc204821704260e9c4c7891d245216c40c281f100de263409c9112814301b4158801900264d540ab935b011602844ac83db1311028600e8217042608f40508957122e0b5c0378ccc8143007413a83db01422472158c06d042e085400f9081003a006410882130026241c15889a905b2055c9ad895b12862484045898b1326086c037823d19650ac610b8215003e4204158892105b3007c1b087b500da085c10a9081003a0844109931710ba256c4a1898b132608f410d92f2856301b410b8215003e420415887af215e2692158c217042a007c840890706c20ac416c899285c30dfc9dd42d9842e085400f9081042648a44d186f1027216cc3da806d05b24fd44c542d983e20074061806d003e102494b87d50b5605fc0fd81c68563054410b8215003e4204483801d0032004c4a1808b00de08f4402895a855f07c48d783ab01410ab609c81f100de444a148c38b22ba22320d7c2170422085476f83d11ca5057613a82d880db1084036801f0bc217542ef85db035e16d43a2815c835f1edc2cd40a1803a084c10a823d00de332a036c2e30522259c03685af124e07bc10b8215003e42044ad8181003a102410882e107560ec47de8157122e25bc3d780a106fe0e5c4ac86f322ba46bc158889c8143007c10b821106b901b614889670b5e249c0f78217042a007c840895b03020b8c00e84090422084c4208e431cca0abc15680a112d61ec40368959112a24e41af896e814308441098e430032004c050895905a2217447f8939035e245a050c0a100392106210829112ce249c0f785e10baa177c10985db113622c44208ec5116e1d146c08ec9094e3b0245bc59f003d210600f85830b1221044b248b1803a22dc10b82132452258c168896b0f62217444a8939122e25bc12d825d04be3f9244dc29112ce249c0f7889b003a22c445bc0a112b122c610b82132452258c42e88951272245c4b7825b04ba097c3d78fe4913723fc4938213016e36021b0d34100390a4617180f104220a4414b82991af10b8e171836112ce0b4427588fe86c30b8c1b0893890831d1c815436185c6085c10a801f21020074155821305a625ac101867f20ba0d841708ea50c5608f44ac436186fe007c00e8fbd02ae0e5c48b896f06c225623b5c9891de2055c32543d1861a381a1b0c23d026e1bcc1b0435d8dce0d32171c2150422364407882d9842208549718e5e843b15342d640a1847a24e200fc01d042e007c10982150026028416888e705c60d7449c8971047a1ea416c93c507a2249c39d879706b608744ab815107d604340988dfc85b3239c050835d12e21ea400e82e3127208f416882170426256c39f835b05b2255c16b8eae86b7007449c823d0cfe1024109815706b64da44b789170c5e1bcc8a88c7111610d7617188e7003a0844109821506ba19bc078876d047a21021aec35d05c600741088213042a254c4d5823d04ea3a9432ecea9053e38f21aec2e311ce00741088213042a0d744a9823d0ed623aa1aec217042a0f4439d93c50ee20d5c00e867f0422084c3d4866f06ba1974420ce4b05223aa21aec01d0812085c1098c731d923c5411e835d1296249444d858f11b644b2171c01d11ce19fc10b8211042608541718771278a23e44cc892d128226844ac858f07da1ea43378ec91d02097c45b42e385c6256442080f085c70074473867f0812085c109922910ba0b8c49c8971122e256c4b187a90e7e16cc44a896f0de22274467862f072616ea44ac21704262252315c2110baa084c2ed82151d4a394c12f825b1de218ac77242e38422085477982e31356085c10882d907c20e5c1a5812d126d0b8e10b821101e20b6417183e3072e0d2c096892e91cf0284168801d042208544a789b712d6239c11e899d11f2269c1f18ef291f3085c109821507a20f3c3ce921a91cf085c1088213042a239c4d393c5126a0fb4475cea51c860a5476448e7803a084c10a827507c63a92466c1db082d232e11e899c916f22dc896489f83f6) (ReplayFast.packedGroup 6 0x85420586951d5a0c3416b830f1bf6256c75e8771278a0fe44b2892712e214942c78eb682e3014403682170032084c009895902e2255c3b5907b278e245c1c681ad05a223fc045821e82e301b4109895900a2007c00c8013044202540b8896f072606b416888ff0116102c10fc06f199d06b6036896f00a2007c109896b26d218bc2058eb882430fd400f405180da0144090801f07fe25c2090c1ad00a2007411e806d05a2087c09082218bc217542ef85db12b2025448c4121835a0484036801f07b2006400981510726022c1db864912dd087e0d682d100a2007411e806d003e0f6410b80190426004c1fe895911fe249c914809502e207b44b18917011625bc03783b70f4e18a47f241b38b661bc4820807c835b014400e823d00da007c10b8211042625643b5896b245202540b883fd12c6245c4b79369124e07ac1c987ad0c5e39247f2412180a2007411e806d0baa176c0d68051003a08f403681210422084c97d876b255d06b6327895902e3085c109839b278d048604a895880a3007411e823f00da085c00c82110baa084c2ed8215002623dc4ac89570ed641ec9e386f9122e4f5c4ad812105a2022c47f92af035a01bc327847508de337c6778cb91a0a09f404d82df05ba43140284121803a08f44ac86f912b6084c10b93c712de41ec48b922912c623dc11f8211042a25ac9b4862f0f5a3ba47868db31cea318413e809b044101461118050812b085c109839920f501b600f840b003a01b411e821e80db06cc10b821320f6048403682110baa176c10a817107ae38f404a8e5101121d14327864d132a15744cd84d7132e41542a5919c87af007c1eb801c82e306cc10b821320f601b400f801d02e20f5e13a83f5132505c610f821504b605c41508d8e824301b40d9801d003e084410a83f50816048442e83d7047a24144c9892d04ea02d46b2825b1b1d0f5e00f840b043f084410982150f46084c10a817101c70a541508d7c80db06cc00e82ab042e084410982150ed641ec2af82d301c608f4036821f278a0f5c481892b016a358c6be82951b110f5e10d8694843f262c10d884080db007411e80190426085400983a904ea16a403688411d4620841c4808f0c92282a071c01d0032084410a80131312086c071899304ea39443a283d7071e023c324899e81c7007448280c3003e085c10a8771278a0fe44cc892d1342087c0f680b50306163c03380e30df9157e3b5855f043d1a5600e8211042608f41c08e408abf157c10d81b3042e084c3b5907b01121cf41c0838f132a267c168855d133a13bc4cd455f8366085c109876b20f600741088215131208f4168855f0d2a1e8a2afc5d50bb619342af936880db00741098215047a210410d806d1d4e09a47514841803a08f41088213042a390471e838100d91e362a1870a836706cc3b580190026022c10f43d78422084c10a80951c79087e108821325b6208410a821f0e7a098413ccd63053638f20d9c2790ed60f5c10b85d50426176c168864b278e06cc3c6483984360e3413a8e508f1b0074108821310424b6c41c823d0f1a390241cc01f003a084410a8989133a247c337838d134239441fc82751325201607586af107d1e8e71e8e4b0536358a37cc01d0556085c10985db042a1be204ac211042a3944130809484f30f5c0d9801f08160ffc1fa880507ae007410b82110baa084c2ed92db04f20b4432593c70f4608f44ce866f13411e8e00e8211042608547208e3d04ea1e8a13cc01d0422084c10a8279043e1cf413a82611c7920861088213042a4b6c14a882104ba099c95648218426085466f825b199505c6108821502e2084c10a87b6900b0f5c10982150366087c12e92950f6f3aa41498d888367006400981b28f1b0e1c1c0891c87af007c20580190422084c00992af01221a5423b878d07ae35a42568e7087af007c00e874504ea0f5c1fa87a393260e1c49043d7803a0aac10b82130bb608549e38375249a077c3ce83d713520e4c49047458422084c10a87448f1b084c10b878d278e1e8c9eb8923071e24723d1c6950e791e361098211255e004c00c80910d2a154c00e821104261e34009801904260844957808b123e267c9eb8e750c5e0b444ce478d847a39049eb838912451dae205801e8e8b38f41318e5c8e7b084410a92e48df30dd492681df0f3a0f5a34ac213042a1a54134825b1b0e0a4c75346b19aee397414d8e9c8d2b084c10a865d05263a8c12f8ee88cbb35fc12f8db285c707bc17144818b161202315c3d91cd9079e3de81e68b63098434a459b8e8e237a1edc5ed10dd02860508cd684f70af413d412187420482114c03704510f4607f8aae876717e495f43b1873a4e521afc5ed26750d763de905285d70514175435b880e4762171c7ab1fb9031e0f980c6855f30fc7d1427b8cc61e8a0d7c453236d05761f5924a82af16cc37c40f1880e44d2050c267257101f60f58fea80db00744c5827512ad007e05080f1003e055c036815d00fa23fc85784eb12cd057600f806d12c21344857896682af028410882151de606bc157815d0142007410b8213042a24e411e8ea51d5e0ecc16b895702ae0d6c3d6896e835f0abc00f806d27760dfc3dc815d0142007410b821104260b8c914935b10ba4fd49b481af04ea09f413d893911ee258c4b7891712ae1eb43178ec71cfe)) (q (ReplayFast.packedGroup 6 0x14d423e49ab9faa37624d3c01f0f6a16a43c049a582aa346a4d1c5cf04ad10963118424934316b437d92268fbb1f747b1499f99c20554703499d8f3a1e5c39c499b933632f42338e88933711842318cc4933314fc8914997829e07a24cacf5908ca344a4c9cf39064a385a36dc6db06a9178e2f18220932314d422546378096183c31b498f82d205dc0f4498d863a3a0a4c5c0f70041261e4c38d790bce35da4c3c5ed0be637820d7c1af130d262605581e8930706542be41af835e260c5de41af835e136c5e44987a47627ea4c2c3bd0331260e26f8bc0833b17dc019819c93031ab48c4497f968a2d1c26b8b4c906f20dc6f2497d921e0bda4bdc4d909ae31424bcc4d9160525be4b789791ba60a4c77f4979852a0a846ca49778d4a49024aec95d13dd0f361e6828c92eb155c049497389be2da2147c3cd051d25c63a381988e9b1d343d2496f9ade3a4414d8e5692d7396c6ba829b1d31259e2ab865092cb16542c38af892c7064c0c7802092c3497426d84f116e914e629c9108820b0514082495d974613c45ce495b85e203a2420c1dd21ad168e0a081e8856b19fc15a4581a58e168c6f744cd899a16044f18b6d26924eba2c0c4ef09b2279c9a48b74899b2dbc5c489e909ae4d245bb448989121d3c2c084cc85d30ba41fa884092b30ae4334406180c201740f4495783c240747d6868f099525562f491ac8fbb38947ad8d1b12aa1f74434895719523d524aac04d04da117c4aa49578a2a3d842588dbe92ab0554013807a9297039c0f4494989a631ea4a3c5f5214d250e1888caa9283221481d93ec927f00e4494493d81b2403a49cc7af108e3f8495b4937815207a249ac701244124ce39f83e5208d24c64978bc30cda2f1a497c6710cea30ea1fdc491091e19942be439987320fea3a2c3990e8924b61cc910e8c3b0e6430e492b87323302494c399237d249e1cc921692470e647eb4179873205e2490c39924a1247e1cc9388923b0e6469d46b987321ae2359c3990d65246e1cc932884b30e6412c49198732427a48bc3992659244e1cc907c92230e6481e490f8732439a485c39921ed03f61cc80fc847f0e6411f4909873243b2483c39920590b261cc82c8920b0e6482f472787321c9a110c39904411c861cc872092070e64808416587320592079c39901e51e961cc87a483d30e640f4490187321ae48dd47cf80721f3a47dc1b904651bd6264910a8a5b0e643a2844c87330e6425684ab18dd13e627c86f50a590e661cc88fb18cd0e66259839918d6145463b48ff8ba6192a443c029110d239e2fa88e691fb0cbc7ec48fb8732145463548f980360a3247bc00d223d23ae006825491cf0c4484d48df86a20d541fa82fa919b00e409848cb8c36193245bc311265522c6316863115ad226e28380111f91225609693b690df00540474399895e12c4637437d86f60df41cc82f88ae315b42b8485d867a4d32420c397277e495c1bc8797119920de6af83251af11ffe6f282931e0d17861d192c487f71f0435c43618d5e17bc3b0865b0da62304412883b000d0c9e06a80d702310ab618e81552325085617d82f7064e03ba0fec1970ea603bc1e98669039631e200ec051003902568b19117271900761fd8953055a07f449f801f06c207f449f8095128224e447e801f003a085c1098215016a0fd41d0894304ea36346be83591b1d0fee0fe893f07fe007a156c91503fa24fc00f82ad06c30ff449242ad91fa07c41568939003a030c0fe893f0812007c63483f52466250a0fec1fd06fe014410b821306c20e441c18951278e25021b0c1fd00a20dfc48a83fb070a155c4a84211889e347a0fec21100a20d840fe801f003a1f042058f9512721ffc2f0421180a207f400f8217042223f449c8925016a102c405cd691b6e0c3c6cf477d864a38323b8ce4f053639aa375c29b1d410fee10b821307f5178610b8211042a3b74728830f1dd907f61b085e10ee21eec02890070c9207f42a7894c8bc3014417e801f0bc21754375877d129a13ac47e477d8efa16d20fec1fd11f91dc640584d50ee1208613a883722c5202e02889468ee3014447e474580c63f323a1c58f26351cf636f87b30b3510c63dc84308b6f07e40e141f783ee41ac0e045a39d060c44732451383f61ee4200818d0b6e168c289473581ae008236bc80b087513f607684fc8c7b1d1c3c0463b8f421e6c39c45c38c7a170c31d461d8c3a4c9a210c4210dad1c0e210935c8df7108463a46f988421c0a0cac42103291a562108e548d23108487941178842045a2f1c4210df5177e21090d48b531084988455f88424cca2aec4211a5914962108ce68a0b108480f43d788423eaa1dbc42122d50e6e210916c85e310848b742df8842456208cc42102310b76210869084fb1084178423f88424442110c4210e69087e2108742835b10847df4171884214120a3c421028d00862108020824310842f1406d894e12e4766405180a201b400f80190426004c0b8812111fe102c0d6896f0aae245c0458387043d06b6036812111fe088400f83fd124e102c0b8805104260e2405b8d7e824305c403685e10baa177c2ed8121070e0e2448c855712dd04860368051044204844ad8171003a007c1ff82d112e225ac0d6873f0cfe1ea40ab854112c5088e237864c844305c403689570702014400f82170426) (ReplayFast.packedGroup 6 0x19322efd1dd0f2a177a7fed13f1fa925e686893e08d87132c3d0879f0d861572340cffd0d0123fe2ec88fe8147028c57d8979162543168628ac4916322c458c863315a928e61c4839314722a4c54682e3153143165978b3505c62c92858c55d099542be81a89049c47388c18f83071c25388e789830d1c45405e56d8ba707ca2e6a65ec1db03811d363dd874c91f71f0447d488784d6221a1bec14106f90d8618583608d2b007c34a42c3858632f24aac03512a9250601a89409fdb0fb480b48d98b2e236219ac03f066934b63d68d2c9f6f07bc7f644898d1e122235fc6bf1f6d1d9e239935284931ea43b3420b84160922853d3d7275504f6203813c91b30f9446c43d7803e0f5a16fd24905bd402e18f83211c353656007900a87a30d441e8835490df003c43748a99b2a084c1ba4335866a22a43a050538bae3cf600a82549b63477482945018ac214048a645dfa492177a258cdb11e7a12c46d7509f803e0bc279ecdb11e79426e9078528a12b18f40cc5087822e3812840c1170e4d0b8e1f282e29caf094c72b8250a0fb02ac247505f80c2095282dc6470241348624c8d20a0ab1584287914c972f2eb411e8b96a0a74c1c11f5047a3de11f2820c6c5262940f62c88a6ea0774c4c3c0502da4de1aa2668ccd104ce09847214cd19976096c6684f359e6a40b473f82671a3140b6134826d19753cd679a8e6f04d63402763d02d1a320984763502d84da098c6684fd79fae39bc72182631cfd3f5e7eb826904b63b1a815c61919c940a61728f551b7312ac2598db8876f1efc354418f831e0eda381c6a90d0e1a24381501f9dfa2fea80cc5a323c241ea808c63b0d513fee7ba837a9fef14f45954815902a08b27f5c90504a5240e2eb85dd0e16240a76ec61d199d3ad635490071ff51ae63d286b90ae23b72742c1f9009e3a12616c5e90c6d259675a82651a0516266168965160216246184fe196e62db42ca8ace9fbb08140744fd79d66097c79a4fcd8122258c4c74fbf803e071c0e480390d212b462c2859315a13d462c88f509f6f0f2c7d5c0ff05f53e8e0ca93469baf04b434a4497892e375a7c5cf7521053d1e6848f4704d639ca7b0c7ab20b516de02785b699cb013c8118ce49eb7241c4cb4f59970216345694f518b2e2b4a792ceb51ce2097c79f4e4584c609a47224db1895212b46d8465d8cba35a2651cd1d1a22328c8b08cf09e1b4a6414c88449e13145c3c04077805201da173d07305cd3bce779846708c63cfa3dbc7b71c953bfe02d8471267d3bf63cc91da9deb003400a8ff704693bce68184611a153bc62eb84509cdb39b414a82a11b313bb69f885608c6f099431b4ee79de64dbc14b829d1cbd23ae1198fc50b9e23aa6c7cd8f053236b2748c0a91d210ab601382ac829f0db40a74ee58a6e06b470b4edd8cca1d52766c45511453b1633382889d830a646c94ebd99c23ae614d8c869d6f3d046d7829b1dcd3ac671e91c904ce098413c92da9d5b048463a890f24993a967528d69054639ba754c29d1b693a9614f82a11b593a8e1508f409d23263c8ee4e858a2a070a358c26d04ce1ac2736cd77053639724c8c745132207a2735ce6b1ecd35f615182991cb6320c1328d7c9cd73d5471288e71e29396e15182991b311126224844b1caf173c8d84e559d92346c1328f629ca7394c15182971dd5394e79b829b1dc926d664589b5053626da728c2331f8a174400784909c9f3cdc6d684b91e61392664589b705462652720cb5114b60e445c94e3da5b238f414d930c9c7b35a414a8d8e9c6f4a9c95e8e35853e0a8c9608c7e9c53050c3854e1599be187470a83c10a593886197833906f1387e00690c89c2f185c3854e1585120a1c2eb92529c0b1ed43c04dfb8d66243c1a94dd183e227526cfc393071627826cacc7506f135d663a908c87330e6435985289adf02a48e64071939601c45674d5b8a861c2c653c6b3194d34ee00d82869a6702a4146471d8f5a1c72696c7af0f4e3142689ccfd1e4a116479045f98bea17e49468ea099df047c0104af995f2248207ec0fd0a0d337e3338cde8ea71d4c8f84ce7a12a484c7474c67802a319a672c74508a1337e1e1828899af018c26181e8926b1ef449a4ccf8e8a113a666c06104a1332e1fd849c998314fc228477b8eee1dea65ec1dd246e175c12c4cb58f3a0efc1bc4ca99cf2398c1888dec991732a464584651ba132ce3a2844a8acb0ffc1fc8fc50466003c2b249ad935a07a24d1cfc5046600344d145cd8b2a1732655c90504ad32a66e18dcb08be32223ebc36b0f4901ee3eb807a994f1ae4294483f8c1a20fa396c28d0bae1cb23bdc77b0f4912862508e3698f735646af849f1ab531e633a9144889b18742264c7798ee38bc65684591c6931de63b846508ae329a63bcca508be38a263ac7070e0a0482639c28d18e3177417d4c6b89d231aa637c6650f4931ae27591ec8e5b177438547238e461cb43d24c678036053a5bac5370ac12d1e5178a2702ba2762581c90f1f6d2be61e081e88a731afc3aa406380c614e2557d2f526e110e621c8114936f3e2c8de8d2908ae34ca4dace85136a3bf467249b588ae116467449b3936a26cc68c49b5936611747ac47dd8fba3cda4d9c45b08ce344a4d8c4671a0105be0b3816f03d126569f789951ea126be9688db284971c5c2f4824a935b))) (q (q (ReplayFast.packedGroup 6 0x279416886a707261e1438a85831dcd1c561c982d10e2a31223c2cbe520da30746ea827519051c5616881f327c2222c4168fed160d1a9e7b08ee726ee160c38a86a714f22af454e8a3f11b2270a353c1f52616222c35391e920362a8a353c8c5105a19d47f6917b147507b60f689c283eb07d40f789b88ce71a9c2378a970c8e0b9411982fd26ce4c3c229853f0f0a26946588ee70a12145c2d680ef0ce52a5e80781dd082d26967e4800f0d4e0b3c942467385a219cc9139233134a299e1c98ae717a62f6c9128bba934b29a426f8a668ce719cc8de89a516f60fb41f18acc8ce719cc1c989a514fe47a4526c3e1184126966408a4d134929fe1f683e315e9293664081551d7919ce33989c9157a137c55a467394fe32043398f5d1ece41bc7aa46738ce6293253fc3ed07c628ea526cc811d7a098476190a31d7d20de5268a9714fd0b96987845325724afc9608c6f1d62228c17284ab23e6146428b91a3095a20da960c2d105fa0ff41ff83f525823ac445191a323e54b069138e619cc24b6a624cc49145e137c6294b0793b2137c58352bf8d4a11bc1678669098a26aa95cc2cf261e4a543158c6f255b3b9c94bc5190a2e0d5294ac6691bb14a361f68ac8a50b465414582e912052dee4f68b7b09be2e323c2c2d1003a16a43c2527b9e7e340c1358e70a4ef343475d82651e9932866878325194149b62558d10949b293453f49e593ca4e844f351b7802e46da92ec63117ad48869108b26a4af2cc43368b34a3b30b3c8ec90f8a4a72dbc3378b72a4a3241482f4db3a50a36ca925c0d11fb90bde07d82f69c0f1efc8654c819c0e355c14d8e248ddf3204377862aa4932d5c5c58385169949063e09006a47708043e08416a46b2ccc591838516413ec62078cdf0f493a565b88b53070a2d12640cc811b59333e30c8cce9cb344fc8224bb1976232126b9ce591ae60a6c74a4bb19b6609ac6b44381871e0e045d846978d2e3ec406c9320a46726f41c989fea44f2cbc4ee8ac5166a2c94912d0d11f6d488653283931789486e5938b2f09e2277290bc2651d75484e5348a6509e226f2906ca6922b629aa905c4cb01ae4322530d10914da0e2453045c38d42170a8f8c9130241477e05d80b9139545fe05c917ea3af1a5c8eb51db93c613ac5b646cf859e1b3a031c37700c60dd28ecc2cf07ea4652251c4a3151f2a3c52844a39ca6128c602c387072630128ebc0d9059525ce4f1897316d92a3e5a9838b16e1128e54784a29ca7394c8e6d2df04da09846c351bf938e29f45508a431586236613a88d8a0a70ae48aa82e90512414c1434a8f87122a3a358c6b11c7946f652a89bb09be294a377c2b90dde455400a82e9050d3d864e38f61157525964b28f3ea2ab0ae48aa4aab951e0e2455551bb8f4a187438551b7802a066403051b18bfe0cbc8d0cc7506ed320696d8cd119020a8c63f82611ac5320612d826705423202730d1a1096612ac12d8d828dd735ec3758e60a35f44fc16951ad8bd617c47a6519fa25e0b4a754caa90c5e2aaa752c66f1585394e6d98c8504ca35fa6c7ce531b1e36d26d6cea51b5a3aa473b4fb3881e103466f919f249e3ecc3d2837315f11b5607d82fa8d9f0fd414345c58daa171436750e78bfe41da677c12f19dd3d8626f8ab296870b3c8f7488f87f22d0a3c8c66f03e61ebc2ca807d07da48947b0888f0e2e1e4445d4a4da1ce29641c28a4ca1cf0e448735193857a496a8c4ca5f00de27ba812d02525b51ac635891c89c5701848644be997d246241c0838d151d2a0e71593d715560e3c5414c6f98de4f5c536838f14bd38ae7158b70a31329441c18b52a2df39bc8b6d16d071a0e04530516d948e0e0c591516b8cea2a628b4c0d1246d39be52f8b21070e2e625f4cbe915060e1c5a24993932639ba658c7c11961458607d82f8a2b31ef46584dad9b5a39bc1508f36a28b19c48b45135a2e2072c9ab512f84061ef420b4a97a7ae0e3c54b512d89da13a45034dff9bfe4bba891cd79034637d288fcb8b09ea27aa88ecd630346379a07ec5ad01fa14a288dcf55095a36fa88cd04d0991445e14e8de0a09341247b150b5973a2e942778ba2988f372c74482a11f09310e28c90b492f725ec62384ef1885443e1f18f609dcf0b947734f8389da49da773d3791f0612cc6e44a218d52401c7fc44e1a21e288451484e11885288626e84f51441364609686948c57364477345818c56160224bc4ad092d39fe7118e7e9c5b38b46e481a71ab138b60d481a31c59444e8e884c8854f02ec1534cbd83be32f2888c4e325ed135e5e884d717951a3e26393490d1e33e253fca0b14fe282c5a0838b1495443e5168c5109be311a884d1c7070e2ec2852c035214943de2688bcaa1e70e1c6084a7f872629fa715cb450722294263dcb27178a18bc5e144a198f6128425384b91c5543c6558848c81ff49b407dc0ff01f607a2877ca0b21de2d143178beea1df18cc99250ed9562124a54bc381152d439e9eb838316b531be59991d7148d1ece3d9873895631984637495fa59e257c55884d715712fde97693488abb15749a44bf5a6a213ac27489e8940b2fdc5fa8a0509ba281a48bc917195529fe1c48a7e9ffb3ff433450d78b4e49f2036c06d1b052dde27284cf16ed43567fc93930f49433638390cc8f2b2dcc5af8b6d12662b3a326c5d70ba2) (ReplayFast.packedGroup 6 0x4672659cd37196533d63aa8994989b46dc12a445788ae33d25a3cebd08c2118c6a449d18b1a313238ec6f10e391bbe37789b88ae315c481a46ef93b2275437789d0938f2d1c4e34f3b9f4e284e27684e914251c6e3d7871a9e5b030c09e4f17805600d464c42af855e13a494f4c6b898e131406b92b2943731ac50d4e6983c207740e043cb86ca0d9c1e593c903d1367e6cf8e689db345f476c927316013b661f583dd182d3b0e1918df29cd30c8471fcd4904ba3b626cfc32119b709ac12f8cda97db2fb46cf830b196e38fc1328e689d7f15343284ebd9a56119c7c34c9b84be326a614cc3b186e13746144ead93c62dbc27a8b6c9d4f13c427789e8888b158428784450a75286e7c18a1b09a647b2743ca2909da3142730cd2d0f561ec462a473581aa1cd2726c0fb123d2b465688f58833f067c1a947558eaa0c8465f4beda54e367c69a41bd940613d45f641b7837a06dc0f44e1599a6097c693471d8f5a3a1c38e4e0f9eee126c6e543cb83d20f2c8b04e0d83463772703c3b30bee17b47c34dd5a15e09526cfc307064233fc1358f2c9afb41d466a45598ab2151c2254d75a29e2e4235fc253199a1afc482410182024a2269accc91d3e09947264cb799920c2c65b4ccf9be60c8c74f42f585ea412c4954b99a27e3eec8eb4b7b8c5e3df2583d12d2759278663f826d1aed25c612989050e9225c23a0c5cf0bae17643a08d7492e3094c1288ccd120a005400b8970936f40dc69484bb191126d6133826d1d2d23e61f083ed182d1e1618e87559a6a3e347b9845f1f0d0f3605483cc85cb199c1e488f9123d0886172855704411d36352874c8ce71ed481d457f99be15fa0fbc12303ed15fe334857e870b27ac4f0838513bd0b963c2822105ca1d542a487bf0ce526464fd80b715c51d563aa82e505a2246a3aac2e508a61e1411087c1200e2642172c2210aa24c3c3c2822105a21d5417291da93230804167923b136e476440689b520d621044c849b7960e26dc70a88a3239211949819292936f26dc1508cbe960f322c70a88a3239211946bb8d99052a3782172d2af2476476440682e507622f141c48ba894c3298418e83051c1d298671383031e2d087e10f87808f0b08842a88784926f029449b491b89c6139c4fd478584420b4400e820124761d549c5878520f61fa41989019064e308a3c2c75521764c3c1108201059e48ec35282d10f0a3f641c08a6102ce246c4b98eb11d2929861c08fd9271608040be906b1082050c6678e1709963ec475889608f0b1d5411082010d4a0b442a18784870348d41c08a0b07122e6248dd23715f1236614d8d8a8f0b049c8358841199e132c61147558aaa0882381c0f712390ab638b85e9055919ce2299313200e246c68f422191b208821bbca6123850886110875506ee114c3df8b07002a128e5108dd886ef4c3c3aa82210f7e0b4470386a91dfa1a1c103902f09460ddc1bd922d03be19cc9108a8305ca06e41fa83ff065e1c0a251c2210f7e1d541688207261e20dc0dc87850945299e5bd93e527cd19ce3df85450ce523662a782208eab08842a782210eaa3f64167854d252a4c3c637897315051d56110854f261e088481783f50f7e06e41ff82070b820b3c168801d0a9a14f42cc90bb27160a243aa89111c2e46c4730870313ba139c593470392e62ce45af89e316e6236456742e599b2394c14d8a6684430b9411087bb20220b9411087bb05a200743814d03a4223d3c3b18f48935f47ec15189ae99632b8c4e684df15bd191656e83e5176918fe3dd82d1003a1d3448e422185ca1914168801d0c7e1a943dd87250f4a1bec110874d0e5e0b3c65893b927c64824756890f03b607940a2937d082e1dfc19880fc99634c3c17286a505a20074392874d0f761e941678ec50c9232c47ec8be912e645ba658c2e50efe1a94168801d0e4a1eec3d286450c7e1bec1108c818b5a3b9a37cc4b91a491bbe379861085cb0b9437786f918931f045f2c2d1200e308a37cc56105a2007435290bb271617fc7e486f90242003c30c8be50926124490790d297cb1a9416884c518452dee79f8f3b1a052dd605384929597139c27189e68ddf0b9437792af0f820b445654b07a626347c803844c8ddf4c3c17282d1217615849048837059e1bbc95683f5051225cc583921a92e7228c23191c88ddf1584904883721761a949108a8f0dde25cc7584b07a212484a565d00712c125ce84b82cf081a3ec45ba8af892c325844b9448b969a13ac4ef40af891602ba54bcad707162b2a533d2e104da09847534a3996424a345a849bb96662cbc5238ac5166a4ed459149ad93da13ac5c649a595a60fb45c647859dfa3b9c6ec900721e243542b7878492f3381431e931891f747346be829725ba33aa3c2c673014e26b23a2c2a31ca50b9617287c10d4d1c5618583231c191a9e80386a90d0e11f46ec8491002a14fc81646278f3a189a339c6a908fa1d1493742e58c8e0b9447d853f0c8e0b941198673261e0b441ff83f50d4e489c9198a6705a229a45378a63207a28cc0fa89788d4f11bc98782e50c8e08cc4d28673065e0d1c1ec821905a20b3c1ff83f50d4e403c0f283750e2a1e144dd8b8b141b13ac4f549bb8716367c2758b568f0b0e4c1c3878509d6283238ac71514b6293c5188a4911b226ea38ad1bf071245ac51c46a785a2)) (q (ReplayFast.packedGroup 6 0x1e6435d9019082d0bd69b682f51f0e17bc7c242f58bce17a47c441ff9c620c8c7c44167996e0c1c1908cfe82332c9c1f38ace81fb13bc5a74085810a33ec2308cf2810b119c2318f1e8103253c0b3801f0102079406680cf023203948414081a5a6059c00f81690102149432290ff129e150c0b9855105ea07fc0428c570ace03f2042d2d302ce02040ff85a30c8a15444a7929725aa1a3a040c6450aaa4b4c0428167003e02047e6894f02e6263c47c86db1f560d2a47ccc5711920d3c2e98faa8c8b4b4c0428fc505a2155c2aa865102ce007c0408fcd02d205cc2a8894f05ea07fc16689211dce145c4c68bb6831f063c47c8b0107c62bca0c7c645178d059e0b3818f01ca263a0b7c2d11915059e0c782f503fe31ec0b385190a1e05bc69b80cd199530d62e78232945f2db45178c349c3b4724451845912dd385e18e91a698f7253c7c5418f8aa2063a4c8cc7b13211f863f08fc705363be26fec45b08c2370c7b8829b1ded320612d8ece831f063c0278fbd0d1d31ee63d923d24b91a3e168808903be078417a8dfd0a4a32020c7c04f01120b446fe818f0d1e100a6fec051254a2512347c04f081e0bd477387770112078416885431eb23af4347494f82f6253a6dcce23274639fa65fcf73147115be2b7907c99670a1c14480151de1329e05882cb23ae4982295c5f50a55322e8118f5898e331c46e58de1096a3772638cc711f0a12dc7cc4c71897612e47c049959ec638e41918f9c929f05ac2a8855503fe0b440278d371eb1253665f8c8b053a26522eac051129a2514277894e85eb0bd407282f5011246642ea85d10b9e0b4404280810a8615444c7919d1a623d620c9c19326112ede877894921690bd60ff82f51eea14740be4b979292472422f896e92ff0eec638922c85eb25fc04282f5010207fc091840b0d2925fe17a81231d0917b62f685e90bce3a8217ac17505e91d3e8b8904d051a1d3c2bc42f5874205ec2a885550a2a07fc16881cd046e0bd41ce82cd08160b44811804f199a4a9c6be80a285eb15541d0817b02d615442a1851b03fe0e74166840b08260b4406e902301d2013c4bf80cd1966160426682f50f3e496c1ea4b1da2224bfa53fcd9f1d8634d2526d245166928be319862f186526e61518d76934b18ac8aa8e3693232ccc91e8b26929339b494946ed8cea0a9a355c94921ee2f42353c2d125ad16b6069868e83273a5c12d8ed4831f064c0c741ed83d607b20c3c21f030d140e7138ac4830f061c3da801d26be16a4989419f852a36720c3c19f0a7e15542a9854d059e1f0420584110a0618a435a86410c8e1a947ec818708de32043558aa6830f0e9c1bf801d030e1bec4c887a50dda0db41b389210b0218ac56d85ac8a0715543e086a6830f16842818186932340341b393568c43188422849119eae3c441888e1c8ddf29fc5268b1c87332e5c597419f833e0ff40fd8aa7073211bc355c9571bb10e660cf83fd0f8207ec55381890945067e3e0819e85df04040cc856f0a51067e0cf821f8a323b9a09ec13d1399067e76086470c821ad42a685530aaa14fc229862905fa0dfc00e83970d4a102c10f819f0df624443768e170d560e646fd82ef0b063f2401193770b5a1bbc4de899109d628fc1f68abc932327241f689b88ddf1bbc4c884eb134a26f66dc911a932302e4037889b991212ac64a46ef8dde02ec0f5889b0c2228a4507867524f1226e8048a2f0cea37322d6cdfd137a16b4275806f13222edc64345ad93f618444ff419f8b5a067c2948ca711353b062aa86a78d4e36542514eaf9d8237326c6cd8d053236a2313c7810c4e087a6feca47158a2cbc59989dd166a2c94868807c976f2b8c5ea83e5176d37e677d809b1b9934866a584b51a8927e66908d2893ef37f41888eae93e30c2c1918df8937b29a427589bc827b27c44fc89fb13ee04f44ff4187830e14a27b9ce2707d22b627a8c73f221d2c367a88f7315b127464e88b11162e162c5864f77a2562c742c98c529ee7164c5c64e0f8f5a1ea458e4497892e383a4dac9b51a8209a46614f61814e42c27aec47d23de08827accc3f055d27462c989d094271394509436185320d8221fc0d7087d3d261fb90e49cc316f47304f3b87f24712331c17b1dfd0b0e0f082c2858f198c1634e918b0612724c5c2171315253e00e82d1129d356e3cc8d5a9d1b0e2c8ae46d788361b5a1ccc7c10731201618888049d0f02947484e798cf219ec4074c75a32637ba16ec2ed18ea0dec16e9030952f2a5c5184e2787d60f9c59a4ba78d22071a56dcba715b616545d1482b801e20aa703c189154d07168c987a4830f07140c3818d0a0d37de5c58b57071629526f7c2e50f4937b688991d69327264c27584e913f907d60f981f4939f02e44e742c7858e48da4c9c9fb09da2f42382c5d90e0a49324c6c9931c0e37b44c68dee9bdb0c5c18a8df69327264c8058e79064637b2625d047255d163658a858d18952c3e2c98585161d381e18c83130636389a530ca6124bd2fb607d82f293a3165c4e84a0797da4a9a0deca07037a2fba698c1e11f46131a635c4c923de31aa193cd311e7506ee19384ca836b06ec0da8906811b004404643b39c0e0ecc74685e91d11287627284cf09ce28725fcc0ef092528b674384e909d628b2503ca07141213c45fc4a0789e613bc5034ebd8c3a) (ReplayFast.packedGroup 6 0xbc457143d785a2137c4e640f995ba39fc27880f8867713d45728ae305a227342788add06761554519433b95ba0cec29f8ae086770b446588ae3139a2b143e0833b15ce1ebc2b48629200d0cee2a98adc85e313a4275811f95ca03e616889cc8027004c28e849c81eb16d40b74013803e004c07a81e1019a034c07c40f58026007c07a811f047f080c074411f84060204072930723ba0244494823f00b6255a07cc2f101f20fea07ac08100260f5c09882cd105220ac07a93a9040624a406982310b6a18ac74240198816047c00c849505a22dbc19d85bd0a32004c101808101ba0b341188b2709ba2da4069902312523efc44f8faf0252016c5b58789099a161c3d0879f16e6217c2224495823e14640098203010212541eb8928892b034c19d85bd0d4d0cee28c8013059a102c11885b5165e0cec0f080cd019e262c9d4862a8677047c0408013040624a400c8519081616d41eb8b6c823f04b419f82cd06860e8c1cb833b0a320064083837f01020b44209811f14a22dbc59c8acf16a62dc4204867f03d604dc37987ad1d1a16d45b685af02b622747f0873b0f05047e28c85b50676007c1cb80130406020429f811f05e21a9c07490591eb6020c2658661098d113622687b1243d11365c487ad171510f63dc85d482b707cc45e815a803314642da843d08a6004c04082d1059a006432885610a3a347c8f7844d023e112a226c013040602041d39229042e03dc4ad4019887a114c00982030e6e14742a08d1f089a006400b895a889b080c24a443d8a3216d4118840b20b211cc28e8aaf19ce10f414f829d232d112e101876b12b510f616887d680271d5421e8013081600e401f8041001a0dfc16881cd08962cc45938b21089a1cc42778b2f21b2156467a444d964e0b445988b33132211342778b2e889b0b4459887ad0102291c86c8b29086e3fda225c413188602040068041007200fc2058413002610f416881cd08960b3400782031fc6408c4cd844c889715042a786990896253416892a2887b10f401c80410406408c7e3443d8026104c01c8041001a10f416882032046330430e92030b6a4e446ec443d881600e4166803f001e003410190231982175c145862a8027102c01c82cd007e003c006853b23de004c3978e37059a080c168902b087a18ac145864326d51cbe166840b0e5e266e0db862a8e5f104c1019023089904be101853319c9004e29d82d1002604bc21e85450d5504be009853d0a761cbc205803f00720b348f782d1039a4a9c0208c9d025e266a397c0390d33080c811412f807204bc28f8d9f0e5d004e01c853b001a080c0098495a046112a009c039059a14ec8f784130082004c008800f001a080c8118f7519ca18742a98cef01020e9c34c8ff1092a37623aac013001e0034677453b80723dd401c820320460b447e681cd1f9a102c01c82cd007e010400680810a76281c2b0812f0256147c28c839f04a2078c9538cd5134a06a4397875515b9281e2098c428a773f3429e840b00720b3401f800d01023f8c1d1839f0e521cc4128853b03962694503872e9fc704bc82a83a69f9b00e40208fc788fa0b3400782d10e6e4dac145840b007e18ac2a68e848c870a2c33386428e5f0b4485a44738e5e11cc3b382d10a821942751ce711d4636ba7d5d3a51da13a1616886aa8e5f020423c82d108f619448ee864d0e5e1c9439990ab1f5607147e391f31dce37649bb939309221e9489f92ed1f9a3a1476684ad0956362412d927e9f9b0b4423d86510a9e31e27e3c47b05a2073423c930e838b44c40e242818cb60a027d5c2d108f619440e6912e9f4f35446af82951a993e8e0f981590fe622342df93e10f622e427ccc38d22953b36766896e9f1b1e941b3892a9f170c448ab4f838572414c87c4f73978627cc27a8bc09ecb004400b808e9eaf0e840494f4780aa036a784c36b04a52ece7f18bb2884b01842124f03a28a495a77bce5b1de337847b182971e053b5621780449d8714d42b042c586d60b12760c63118a9389e3d78ec0836f199c14541299f5e413c490411b83f2071c08d8129036d31e663c8e269d831ec45eb4e8f8bfa10ca73fce7f15b93a166ec8669114539fe2778ae49cdb2e945cf84d91739389e5e184e9178112fe25f8e8e9c4707e402781c09a73337c13d87a4997b119c7c24c7989c613945e8490b997a248465e890a86cb0d9463c4d31a452053463cc08903d12c3e04082d118f11636587858c83a32e745e38ba903a22ed267fc08105a24832665c1a31b9932de86f8ed08f93106c02687c899172ac49cf4627a48e189a0dbc1bf213e06da3c7c78f0e3131ee1ba90cd21191c9e0f092632669046608c8b448d3348a48b384508c87190c34c872693f334e44fc46618cc234c257fc26904ce349a4a7c0ab129e4f22147c0a92792199c14748b191622b3c57f862f15f931ce941825b19cd1e8e71e894904c609a43d14bb7a2322e622fcc5f920412d5626e8b5495e70a8c65d47e98156124212cc7e920d609624dac9b51e8d253e2bb849291f34724451846512911f5e59786db89de2cc2322c0a901f60f1c63945d59e7642521cdc2c10fad022605483c723ca4582040c64501ca02040448551131e17541cd468f86223d92322c081024631ea162c2c50f49179e9348b128a4b1e643ce8f0921150c1e1ce907b17f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a453441458102039c1bf81b3082e1e6c3cb902f0f4e04cc1c48051015e0b34041808705a205145398a93152a19fc2d7866f0c5e05643518a8d116a258c1ea883104e619a406582b1152105160d98133028a0fb41f1808101ce0e3c02880af01ca020c043819512c60ba40f48a371c0e06b20cac08100a202bc16680e70106021c0ca8dd7147505160d9813300a202bc166837f01ce0394041808708e6074c0ca87730289074e20b879712c60f5417483d3124e3fd47eb41b38f4e04cc1c78081015e0b3416881b307ea0fdc6378a7115124ecc51b867f0c5e1a8c45f88910a9a3edc54341b387b2020409980af059a0b440ca83fd028a03e45318a5d14d619fc3178c690e7e19b42cb87050e2209220a2c081059a0b440d98a7b1482051454f41b38f4e0204166866f0c5e06cc53a8a3b0cfe1a8c45f88910a9a3edc54e41b398d219bc04082cd02b228d42a682e314f106561c7808105a231bc5388a89026a2a02099c0af01020b340738083010e0b445248a5914ae291c52d81950266293c09acc6902b104ce0408a5b14b20b3452482d114ae291c3d6813314961b2c1ec866f07ee28c409a854d14a904d60f785950269065604082d114ae2924523891506fe40bc20b8a550f2e1e6c2d78159149e258c1ea86690562137452941598cde1eb433f83e30e7e1c1438981d2826719bc1fe83f51462293c13a81d51f72160c2da8a54815f0dfc0738083010e0b44057839307220e2c099819502b206cc1fe83f5159a2d8c5928b670f2215345b041b3859a0dfc07382d1205e105c3cb879b03662d8c2748b6083670dfc817801f05a2258c17483d516b22d5c33482b116a90656962888f20b904ce057839107260dfc0ca8133258a4eec5644133832a02bc1c8839301020b3407380e50106021c03382d102661cfc3d382df036631bc8538b370cde19fc0e98c69089906ce3d3873f07260b3416882eb124a2b5407c8ac70cde06cc33f81d30b5e1136389870485d7039c041808707fa364216fc3d90eda0f8c6378dd7158904ce1bf808105a2254c7208ad90d220ff40f4902f174e1a540998b8d0b06041c7d141b3859a0dfc0738083010e0b440d985b5205e160c1fe8ad503aa2b1a0d9cad317122cec1fe8ba70b0607520cac0af07260dfc0ac92c5032a0f841f28b34832b0b44057839306fe0564962854d089a0b3429f8393032a2cd480d8b8c832b10141c9873f032a2cc458f8b2b165e19fc0d941958e7e06041c9819517122cf403e885721b506561c987910cde2cec5be867f0b661bc438241598a9a02bc1c9839105a2429c2748b4c815f0b4405793d7214e15343c140af86fe4b143b580af059a0b440ac81950a9a13a4629419585a20dfc166876b015e4b140ac819509d215345e9419583d619bc3d4819b032a02ec86741958b0616d47bb415997ae2f9c62a83e1028b458c13a8853105e1bb2057c2d1015e429c5c78387113902be3b5808106fe039c0728083010e02bc50593d712a22d944b181e9026605147bd8e40828b04340f5806702b21fcc4468fb70a9a2e2a057c37f015e0e1c5b283f50f1102be1bf92c50ed60204166808308e6217c057825106ee2d6c600866f07da0fd47b182631d9102be1bf92c510be1ea4166876b03d6066c07380e50106021c17489a917761bbc3378145004202ec0e78dbf1836134c0ca87d70afe02ba0a2c01b05d6051466e82df0f3237523b5c37f05a21dac3d893d7070e20a444ecc1f05d2303a414c76b06fe1ec49eb8387113a2bc41fe902f09d220a244ec76b06fe1ec49eb805105d21dcc57a485f98420ba46084829981a0ba460e47d798120ba460c47b185a22e3c5b28ad707ee1e2681787828ed70b341bf82d10ed62e3c59f8b3315ae4eec5c987a903aa160c2da878389d22e2a3b5c0e70106021c02893d70f061dac07c478386fe4f5c9628051059a039c3b5878283ab19fc33781d48f070ea404082d116322ba437791e91c1e09d439f866f0ef3074c1348263054a4e1415a4773810e020c073876b8d221d561fe91428e7711c426547058e7e1eb48c088b511b61a8c38b876885db0bb4382472f98ce24da38ac79d0f32241478446e1803e1b8484346b586520d8c4d1400184d60d7c0aa80008d4f068c07c46618ca241fc1104001a0060002048c4730d69023e04780810121190e7ba91c08bab11cc8d942458bfe186423782448b0f3cbc2598daa8ad309441cb90bc8ab303944a5453b8e2a3c3c70d44dba41247bc94044cd83f2021c0418694892b1e649e144398ef21dcc35991f0886f0b4483f83d7812608821e5c5331db90cee19d84e917490cee16889ef0b7a137c5cf8ba314be1ebc92082d113de18a42b48b2085ef0e7410082f683274c24723819283330fd40cc42f187960bda0c3c03b2639058e3c3913102c5047e168818681f303e45198081139a15542a88add09e22b8a07cc3d715c603e41eb8ae3023e154c57382f115c20cec168939725910bc6562839307ae2b8c3d7811f06760b44572862f09ba0bc21fdc6af01d610e219dc9cd07ae0cec57143d78a9a2b741eb84e713990f5e56283d70a9e2b9a1ebc2d115ca18c429e8ae1023e0e4c3d6843705e3318456f84352691047e1788add023e2b7c34584e515c9047e26d84d9023d0bc62a68ae305e22b9434583d715bd0bc62778add0a9a) (ReplayFast.packedGroup 6 0x14ae29593ec8d7b1af44e9483f8bd220fa422c41120460b1241fc7630ab11a4694d84670d21171e81c85c7067e38c42568d5e808717fc02184750865171e255833f096640e46ac40b38b8e02ca385d1d126ae4132003c82510761abc003446d80b611b404746a3a266203a326c11f0c951566369909d11b90f3e041808e86cf32bc67e8d4b128234a2162c367058a0b441e784cf17950f3e2728366858b092420582d1058a0f3c2ac81cd1c6d15a671a92a68ab30f3c20586930dd226ac31543cf86ce102c166808105a240e42ac83cf267e4cf477a8aaf1bfa3bda1e7c2d10ab20d9c20582cd0406214c1e745598ca20e8c7ec43cfa07221147869299052e3bc42338c94858b0d9c16682d123de0b1481c85b30ad2347a162c203059a104c205801f0c560b4441f9155036e0b121b3c2d106ce4a2c5e1436785a20d9c351892e86cf02042258203059a102c4478367010214dc429823120720b440e08af722360f841f683e7182641441e7832917e514de483933e86cf09242058413059a080c168862b0516464c0db93a90bae177432692510f4a0d9c71b87290e1614dc2ac48b586d23332447c88f08160b34315804f0cd20a2c2e891991bb1223e81c888f009d0926124889d85a222465bb929c911f232442fc5d110af12446ec444b801e006c8ee844a84930b441244853a1f203a40278329019a4ea241fc081001e006c8ee895a906b39a44854833a3de432423e483190622992410cb7316be2da44108ace906329dc5528aad147a208454d4829a49e3ec23ebcc7f15e6331a3c7c29701f109c67ec83470f6508f61c3823d04e11e2e3c5878e8f63176487f82568f2322cc4764789896614542578ddc8d571aac16882ea8f0725644a44077a31e001403b411381d61abc08942b583c20ad217bc3a105ed0c1e10083068ddb0fb437642e58f2e0b923bcc05d270d15a602c856883df0fe49c141ed83de07b23b9c47301251db62398fde8ed7155c6ad42dd9afa4a9a10bc21705b91d363da897881330e3404c47418bb61d02172c79f05c91cee27684d518491c4e49b828a8e23477c07c80b713b912362498f610919179e2f384e909a22c1222ec7ad0f5230f222dc45b1e8a1174685445b88b6119c682470599a24baa374c5150b691a8e87e8f5883ab1ea40ea44d7a42a135a0ccc3fd03311a564bd8c288d270b440418f58802714640094691995a1184652444799023a22221c4c90d26131422184470562186416987c12059189e7538eac8bcb0d440d881028b6717fc465457f9ac212cc71d44cd80b2023a263c03d011d0c061808586897f16642b0405f8162475c02f8ca6889b1f041678dd487c72324110414982920dd21e9c5cf04a90ed627a8bd483a307445e243898712296c5ae838b17250e261c490f315850e261c9838915310dbe28c85c08677340c79c8f330ebe3cda178cd3303810bae17589fb09a227d2175c4d509d62f22173c5850b162e32163c4c5058e131a171c7250e990b7e7228f24856b077c57c41ad8f72021a057c5f50da5021e1018416810711dc05782cd0816021c23984710106317c11882351fea0ca426685e505fa06b407c9295137a0ad425584ad1b52366c6e98d5f1bca378407583ab05ce255215ac26f0966368c6ac8d931b86372c6e780eb0d5e196c1d5841b107d09be6658e30835b02bc0418ff5065208c41668c5f08e211dc2058473035a19a44de937526ee0ad475784b304dd0ad625684ab1ba6357c15a907312a90ad66c68d9b1abe37941d58f8a84df0a5c77d42498a9a4b5a11dc25f03cd020e057840b01060b343158669035b11dc6ec40838aa615340578081035a0e9c17e82cd0106094423884770816007c209847308a63b9c8f993750dd2145c28c868306a6189c2668fab05aa097c4dd41ad88ee02bc040840b072e26f48f9853f1dce145c9bb83210359086e88e8e428427243c17841e783ce0a8414f8d8083cf3b2414e8d8883a71a8473a41b3865e3fd2010c21301f60dbc4c48020835b282c5d1833b174102be0578477261d065612b85d90da9051614587a2826747cc134937481971c049c083c30776079a057c55301020b341bf80e701ca021c239806705a202bc09992c5277641747fa8c6f106e24a41ec83f9028a292452b8a4b1462293c0c08275032a20cc0658a53266e02ec6a883191ac90656416884f076a0c0418182a50d4237ca0a2c2cd01020b440a2838f14e22a24540867f0f5a18bc13a8195056a20d44188823116a09bc35182a11b323ecc6c3419586fe08ec12d92091cba19a499b8cb3097e2a120a2c3d901020b4455f8a7d14162a8410d8275028a08ec1318e5d0cd24cdc55984bf1a6232ca0a2c27504360ad441a8833104620b413786a1054904ce0578081059a0dfc0738083010e0b440998051028a2afc53e8a6d158605645508963032a20dc1fa902f082e2aec3cb879b07aa19a415884dd1565065604080e701ca01441688abf059a29f45368ac302b22a841bf847305d23fd4505821b07d2074c1fb8a43010229b456182d1157e19bc88041598f5219bc1f1873f04ea1de20a2c081026602bc1bf80e701ca0b441c78389028a2b0454c8a8b05d205641fe8a45032a153455e419595461eb480d8a6e82b340bc20b8abd0f361cec26e8ab4828b0204057837f05a206cc817814514d6)) (q (ReplayFast.packedGroup 6 0x75c2e382b305fa014c2ff806d0d36001c19c8329012e1264259870b1b89025e2598d9280130bf406281d7056617bc45e40078ec217bc35782990756196c7c58007107a230441386cd05021c34004864b0c0e2012036c2b303ae031417e806d0532196c003820a80db0bf42e380c5013e0acc2f781d70ec2014c3578027207201b415b80af116e044c22988c102a220ec7c583e10e6e1944168939880db0bf42e380c5013e0acc0eb802700da014c0ab82450342068c1518871094e025c7b68f6902be3daa04bc2fd0b8e0acc0eb8761018a17bc357809f004e03ac107841b009a090c3e2809707e6216c45780b30ced090e17e82b303ae1d8442c83f283430bf42e380c503ae0acc04f802700da372402981d705661d842f780c50d5e171c04f802701d6083c17e82450a12090c3698dc71b86230420f804d10e61f149b28563090a47446e2415785fa171c06281d7056617bc0ab8d9280f30b440408a5680db1d842f781a707f5014e06282b30d5e075c2e3809f004e03ac107834105fa40e417a806d0342068c1b08f8506ce014c08a8efb0fc61f1c03c8f710836013430691cb2086203c25e84871faa3de203cc5c703ae068c04f802705fa031407581150fca1f6415988db06ae3eec76880e10096099403c436780da0bf42e380c5013e075c159903906820bd465e83618342068c07590a508ca4dd20d0c6af004e03ac6f08dcd08ca20fc852842b06ce0684430875d219e2452036c1d705661d841a0903905ea027c06285c705fa01b412187610d5e372c23182b680db075c1598761068240e417a80c50d5e027c2e382fd00da055c1b383611b250d9e23282b682af1d84121406d868240e417a806d02ad082e455933880db0bf42e382b303ae0a8c3b080c503460fc41d488b70d5e027c01380eb041e0ce4194870b1f064654155806d0096183c1328fe71276207c1058897012e19520abc1d705660d0481c82f5018a171c04f833f05fa0dfc3b086af004e03ac10783fb02261b4c2ac8e2d02a623044618c6518c620ec45689431f160eb41f081571b8e057c6e2841d0cb24ce4407869f1cf2182c30791ce82af21cc357820f083e4d948c5856323a2371432c9339101e1a7c73c860f02ad0d6e14c82a31b390ace81c834126ed075e81c83391379027e0eb8339056616b404f863924d90ace0eb809f0c72171c06285ad06820acc1ad82fd0bde1d841b0824319050ace0eb809f0c72171c06285ad06720ca41a0833f05660d9c2f7876118fa22dc69281c90ebd0d9e6908d2a8567075c04f86390b5a0d04159835b9a5612e464b42b383ae031417e86af0bde1d8415988c10da50ace0eb809f0c7216b42e388730566322443883b91a450ace25c849f191a47440af85631fd2323a0ebc09f0c7203142d685c706720d046a58d1b1a52075c67582b3116e22143b187e31a8621cc4fc91d102be158c7f48d3c83af0d042d68d4b0b8e031419c8d1b05fa014c64a409f867216b404f8d1b08a6171c1948341067e0acc0eb83668567068c64a41d78a2a0ce42d6809f1a360d0422985c706520cfc6a181a720720d9a04fd039068216b419c81d71a3a17bc06286af18ba114c10785c706520cfc17e837f1a22214c6518419128e239c15b870d10c221a4432886303d61d6c43987ed1166027c31485ff1fca462c68a82b319c2196c40786070c990ace2d683391a2212d41dc8d1683af114c06285ad0b8e0bf40eb82b30d5e17bc3b082b706b6090c64443b982be27e21adc7610bde144412184af19210ade01a852a8567075c2d68341192e0acc28884b91a550ace64b84bb1a89090e01681a307f5075e1a085ad065233dc22985c705fa40e4121876103ad090e2e380c501d616b41a082fd1a5617c485281a3192d075e2f786d3118e219c4a38d2310e23222062d03903ae031419482b683af12ac062415f8ad64742062c0c506520d042c385ad0b8e0ce478a8cfd004e010c1228f211a2617d421588690fda36a48718f270a1212dc79440c586820ca419c85c70b5a03142c3815f095640e42578f1c82bf3cac78a8cfd1e5217a401386531e4e142c2548f20818b0ca4062815f0a2a3c820afc3290682161c06283390a2a3c442e385091e3621c46d140c58b8e0ca41a085ad018a4db419c82fd02be03b485284ab121d057e194850909563c9a062c4290109027e35780af0eb246143d3883b12861bcc4738137128207ac7c581810486106404f8d19018a057c1dc87ef121621e204fc94111ce07ac41d8f8b0302250c35780eb041e00d420c80c50772196c40780490cc618241ad40498092027c3e240c58de6101c09b80eb041e00d420c885110aa213c42188cf03ae228443d8847018a182434e865705661a121f8c3f11f15245641d8f8a921f3c540d18da8921718248c0475f91aa0bf43af83fb1e22368c15180f891db35d45b948dd91ba069c0d28dbc91bb38347af48db8d5e42b246ac02d004e00d4644480783f60702331c80711aa211a029c1a3005a03ac35783ab00a60452121c5f501d61abc12145ad80760d0419f9039046a1744331817b0746104446d8083058a14dc8ee926b0b5a124c2da909a91b705ec20984110cc600ec11a85d1207242ac6ca892d1bb21fa451091ae917f153450d408b8106022a45ec6af1fe5223e22990c690a73474688894119e1) (ReplayFast.packedGroup 6 0x6bc1688c9c87e70d8c7f543f184261602090c5fb0d66048209dc53d02750ebe05c80f8875b17d49f6900910c6172445243138a861d9a144c3131f55051614488291242175c2ee81411c5104be1bf82d1010204bc239808323ba0b349bd83ad075e18e48cc85d1028a31e21d7d37b010607e41d7808f00b6241c4ab926b04210ebe239803b00d90eb60418053042104be097837f075a0ebc957903903f202041bf80e91eea013c06783db106e43ec11987bd247e173c67281d708fa2fa21d7c12f03f20b340278ccc875b0dfc09781f901020b44166905720463dd402783db106e0eb47ec87250f7a34e4758916d075e11d473643af83f23dd4166812f0102013c1ed88370e4a1ef4074905706fe3f6496d8c8b075d0f6e1fe811b8236201a097c1f905a20dfc16680e920463dd402780cd025e38ac9f1919b26d6215a097c1f901d2033c066902306fe0b3409792af23a61ac435593bb0b6a40bc3e1859d07ee3752097c1f901d2033c7ba837f010240e41ed920927c60dec3cc8707025e4fd40eb847d15050f6e02781f90eaa23aa1dcc5a1207d0ebe6b8826713f10eb6040837f225e20da1d5cd0d096632121b3cd69096639da1b0d3131ffd096612c822086b71c5c87083da86a71cb40e2406980d20b521a7c5830b690d16237847502ae11ec11043419f920d5219fcfa705360a846f443399c7237cc1508d5c861b32a419c857f061a161a19cc30f0ef90ca61f382ff821a044a16fcc731da50b5616f8f248327004c0c982ff261e064c17f82d526ea098c189c4ad0956362216ac19305aa0bfe01d84770c050b567d5826326e9064e00982d505fe097c16f8515095e064a16fc2df088d0bfe16a80131e4a090428a81930976197216ac01300d1097e16a825b04d23b5a099c25f04b609a46c3406980d204cc12f84b905ab3a741318e4a84bf35dc1318d628267096c13480919b0e12e476b406d82664c3a009c17b0026024c23b847108a63654036800705fa104c208809105aa128c169913f1dce4dd46ec91f321aa15bc12f84250d063eaa16ac17b0816004c049806d000e18ac20980911b2a464c354847102be22fa009c06d000e05ec2058083059a0b1406991dd221618ac205801300da0b5407c82d101060b341cb9183000e024417f831318f216d428a84ad1bfd0b56168840b01060e8c4c8809105aa072217fc2d10816020c03683a31322024446e82d58a2a4dd2036c17b00da020c16291dd08163fd404882d50a2a0bfa189cd4f1a9a097c6ae42ff859a034c88582d10c560bfc2a7899126e90bfe1688c7885ab05ec03682cd01060b148ee840b01a6442c7fa82d10b6a18ac63c406d80da05ec04984710122104c80391ae80db05ec049854d02f63654209840b012201b2163c2c125d901b650d90cb0d52496c7fa82fe802705ec205905900720b541638013012601b43e784770a9a147c08f8957087e286a16ac03920b205ec1d182d50126023c162934900ae1e8428c85b508890bfe31582ea85ab05ec01c808300da14642da834308ee0244003860503c20cac82c80510a1e047c3618a1a858f23348318083260d0ace3da8747122501fe1238b7116de2dcc5178e610b5e0204528807f11623edc932888d11122d143f988cf059a2ce433f82b307ea0ba45a98a8f276a1bcc7e1820f056f0b54362810703410ace5b98b5f0f2a1c3c8c0407f945e01fc5af8b2716e6020452881f324a616447a8407f8102080c5b7894503160fdc95080d300fe36c48bb42998e560d14003841685032cc426c8b2884df0c6c2bf42479d5a189c4f384f31711090e04082d2810b021411cc309061615fa108cf5905a2308a107c1eb22e90836352863e841700f423641ff800e08da0ebc453042106861a98007069d057e89f8669058d055e345913f2415044e71284b31aad03c629f908e81db3dcc90389fc81bf0b0486440c58572337c206840f056a4942060c0c1018a3a0c1508f66818b0a741518ea0818335ec6f2829f1b8102f61ad8f07052e3792059c31305fe0c546f540af95aa02d4598409f8f161da204ec39123d5026e16882210c92024a03bc15500ed025e2398f2500d312b432e4053a3de2fda023c33123c1010e04e804304624f6a021c0531df6102c7aa8dcd052e014c77d840b1eaa0dfc00380090462027405780c51e423f2c04f80b3075e3e247bf86ad1c6203b40cd820d1f0a026c01690e300861f8c3f38047103a21cc3ef84fb017a037406081131a5201a406f809701e22d02089c03b113102ce77d80b31ea9031605780531df6102c7aa8007075602ce5cd82971b99027611880531df6102c04e8f54813f001c04f40af846238c42058f55000e0c240ff8f21013f08e400884a4813b3734137878e812f0d5c1b18cb680db10444964053800e102c7aa80091f0a014c6948f83046208cc7e290fb1da209bc2e8800f03fe099414693db1591014e0038ff480873dfc20f80ed208500267ec800780a6010c0eb806d0012001c19f826e80db0024003805300da40e41228f7080db40e404f804d0836002400385c7004e0314075820f06720ca417e90431b9a37e404e870b1ef1002615981d70b8e027c01380c505fa118c2fa8246800f014c2ff80c505661abc0eb820f0b8e0bf42f7876100da1a6c00488c12072001c20c82b708a619ac3514007818a))) (q (q (ReplayFast.packedGroup 6 0x30d410082cf101a3fd412c425392e2094a244c65b091102de05b89ff0176276232dc0b7017627ba0e7c65b17161f0c1038b330cca2b5c05d865d171e19c43318a5903d619ac5c983ed0f52073c5c285990b8119ae32d93dd17151976168865d13d5199632d937b1715198e32d85511715197632d8b8b09ce15345b84249858a0c5c124465b8cb62e3c2de911f09de13741018b71062e2de2218c7470b3e10c232dc2d11419196652b8a590c5a294232bd2cd1d5101d603a89c481ab03549978b448a0b141465d46558f723cec87a87808ca70a1c490800f002a022c7ba464da39238f40aa8214894b12943eb82a1053a346a323c47b09f5190618e831b1be90a4e6ef82931e0118fe2e785d7049e4682313c3051acd0de63ce8cb506f20cc4381460b940229bc5e38bd917662f6a1b7c7c3040e0dba303c64120b5110e239897481af035c2618443089d15069a4869289831a34344868b1e7a3fe218bc08320450c3e18b830e88970c9c9588c22875f1a34345922a858b0b140038ff510890b16162854f0896211416880130c0d0b162a0884508960b444c8860b075e0b143e643af81020b444c8806700260eba162c081108a0b444c8860b059a0b1402991dd01a6104c10183972452084c260922f22a5182e033808105a20dfc9bd801301f2291c5998b3103d61eb47f28ff68a8302044228773058a112c168926b0886082c8ce85411322125a304c2d10c0f2cbc36d8b26889702040b882cd058a19a4069844b0de9180e8f7861f099504665a2811923ea044a2f4c98d06aa06f22dbc693208916360098fd6833b26040ce457b822649d418c83031cc915e68248579222e3a722bcc29f13710fce30c83f2875b1c5c1d6408b8116023a1e7c03b20d201641e7424381023964121455f92464daa282c267095f12bc9368d1a895f145468d84af1a2d129e76c91710b110ebe5238b2f166624e459140b7816e0eba245d13d187112264e780f8885f37b415c8b98862f0dfc1808e66862b0c5c18a857e885b154c83b43f388de479a1bec0371e2d00d601a803323a90cfe03a8fe485d7248c16ec9130c9d09ee39987250945085619f8fa71bea0a4c70540d5937e4cc2064c10501921ba410840c9820a032428a851d0a16146c2e3868b1f4244fc26581e101ae0354244857b202a15f43cb900703c215f43ce8fdb22e207740e181e50c720b4400e85c708f23a3c864855f002248c42ac837d042a102c1d08581091618ac80b8adb221903562e380c90d16132c958810516ea175c2e8866501aa248c32740d58192171c958868b0996035416e41058192145428585c708ea10bc082900f2562035413d82dd8f823ad213dcc4505a200749898982820b0324168854d0b8e146c285851d0a2a11dc23a810505d60b442a6847508ee279481c86b102e3102c3154105885a04147ea8171059e4c4c1b082d1003a09ec3e089e520721aa44da8cd507e6141213dc2d113a207244f29039081603149574171a62615e2082d2b1127a17a2064c5c701921ba48d78a1a81931ba428a851d0a16171c253847708ea10bc2a985b704f64d242f380c920724b5c028804f0406102c355895b05ba04144d240c9810203242db842f059a080c96b86ab207203a402892af136a033c06681710b1a474c1c98e3c84f7129c23b84750dd2171c301926b0c0e1e6c7ba8203010e4b5c355903904f61ac2303c6e90a2a147425384770b6e171c301926b0bce1e7c3cd87a1009e3dd423a903925ae080c20582c905b9180e28a850b094e11dc027879f0afa1e6c3d0869921e1129e37485150a16171c31c821124d64d243d0879b0f3e129c1018c7902be2c740b780130beb0b1c3d144a788f23a3c027800f0afa43b2082c36302090b9e17384a7170d17c6345931e877f1e941df891c87e30bf41f8898c81fb2d4407e8b4a8bdf0c7c190857e8bd315ec8e845c9815a1d3c8e845c788d2167437485c718920c9a2e3c4690dd2082c2d7c699042115ee8b8913b0e4e15ea2d6cacb23b5167623485fd0c323a3c327800d0a824632180c31b060100b60168027190d162e1ea92e8898b4d2c262456d8a163e5a2b5d1b704ad038e07187b68ac735542598e188ab321041e2c51d0441088e30c822284a7094c66683c51fd5135e26b826f1941135e65c902719310fee26b83fa8a571e942b6903287af0b4432385fd07ad13ee23a82208953020c4ad445583d60e4490e414b8fe21fd43fe814b1f690b7e08b8922813f1ea416f88cf013e1c64471879311750b7e3d488b911c24d8216acce705aa09a422a82de80bf132402f80ad038a41341e08cd6894f16445c044a5992a31fc14f8c8689471e9437d90ec805300a4947449f8b4a308a24cc51b0a2a3e6a137c31904dd121e28d85171dcd1096212891d0036111c07d441d8d2e0b4a07ecb45166e03f420e89df05a213945a740fd969a122c5a282d101f910765a280c30812162c29e85511692292c09c81f109e62d3c84c8ac9090e060c8bc87fd0839121e3ab8a38890b14cc8dd446d920a095221fc401087d111e15d8286888b0dc43118257002e247a21fc5ab0d6e07ec3dc841703de0cb487582f8884b0af4927441f98d21f5220ecc691011106e63487d081db03b47b984f109e62f42164c2c924a110660308256861f3d2c739830f1e15101e4ce891687f7) (ReplayFast.packedGroup 6 0x1546f2801302a205ec4c78f4f04b609bc0ad849908f20694063810f0ad9056e7a7826f04b615fc10c85f91f12316c08888111f2e2074309835706b2161c36083d10395004e02c821902b6004c3b6824082b737940ae857f021206047c48499034a056c7a7826f0a163e5c3008773018d0606214937682bb14647cd851d1f1212dc6f2415b821219aa09cc2470be22582084cde5095a11dc7c440c78be64aea04ec9e104d2099c649404d82f619aa024c049009a154c29d8a6b09fe2f5a026cc79009212242e04049809201342d2809d27be27f204ec54d09ce2f0a026cbd90a9e2f5c3d3854d17ae14ec535809d03d6135c5e68bc31662264419f40498a7629ac04e81eb09ae2f3409c896d12d22f442c9815b056e2f647db87ab0b9a2234444888b021604243f9884d118a42140268bd702ba101439f8933218643740c083e511e223cc8c28049118101360f58fb7111a1fcc84288891106233c43f85cd0f561bc406386c70d92457c29785bb009a117c30682e109fa21d443684d108750b86860848109061b5a15bc15b174a2f4404e859309ae2f3429d8a6b03d604e43ab8431179e0adc5eb8e270de20c4425486110fe621fc842852f09f2013422f84d10cbd0ade0ad8ba50bc2264a0adcbd1013a164c26b8bcd0a7629ac09c810d02b62f5c2a98c78813b02745eb854f09c62f4204ec0f9013a4dec5e8409d89ae2f3429d8a6b03e61ebc04e8bd905c2144c2008bcf0b0a4104188409d8f5e14ec53581f309ae2f3409c92550b222234467809d174a0ff41dc8baf071611540ad82b706210ee629d8a6b24aa135c5e687af111a233c04e8ba510fe14bc21a8889110616440f9813905d24fd45dc879b080a0ee45e784d117fa06145e5847f1d26106a1dcc4d7179a14ec53587af24aa2234467809d174a4fd43cb887f22be13dc1dc44898a7613fc535415d89ae2f3429d8a6b1f6e22343f987bd02722ee40ae8ba507460fd41748087175e27f4598838700de452a0aec53b14d612240ae44e389c6154c5e145c18a9e2f5a29dc5510102155407644ff87262cc226bc53d0a7e31e2107c38b041d12a64468d2f08622f3a244c38d16611156890884926150c361868677063619fa226c01b001e080c25443918a7629821a7ce3f1a690a9e55f8ea514d9087681782070f86017e02f913e838f0b442a882a7040e40bc167821d02fe0ff41ff83f5065e154481c83470f86088472b81c7277205b41a78f5d1c3e3f221a7c2070f8612fc2e042a78a9a024a10ec2070f8617042d285990b4e0a9c168821d21d10a9e9bd82070f8617042d282a685cf46dc23642a78b3240bc10382d10aa20f6410e854f0dd2146428b8221018a071c1fa82a7273231bc26b848919090a9e1108b431c3a2a0c32e41c7a36e11320c4c821167105fe11b8ff511d6088208ec58302fe047420087b903f6422c44f82a7038e06248768e9108024412153c58302fe047420081c8823b160c2da817f08aa16441538583023a0b9a095c391039d04760c681fb03860634095811d112a2d344f38f492252227c5978fc501720d3a22ac2a702fe160c4f6845509fe44545c844ff89e615345b94455854e26b21a7c51f0cb50a9e168834f054e2e342748b90854f0d3c0bf8591054d0f761688b1c854f0b4458e82d1171207e404181aba04631620bfc17f069e2c320bfc5830d5a1abc1a78ad102fe06ac52a85550b5906ae2188b4d02a206ac8b88b6107ba10c45a6815103561cf40e78391212210c4597874f054e43ec32e42a78f72166a0d5c43103562d320bfc08114aa10c45978b4d021a0f9c0bf81ab8e7a295427f8b7d0272073c35b88810ff211520bfc2d117122cbc33880bb010229540f5874722e215f45b0817f0356200441782a704ea0b3459d46b789ee13fc8af8b7c8d5f1ab456990fd0a9a2b3c27389ca8d5b164c35684e915a91ab616884eb13951a3e0d682498406092231ccec1187904d609a8b5e80db0b44347863900d91a3e4988f030c66451a036c37f05a20204036868f039e451c097826d04c622c414480bb079e3252347c68f1dcd01b677382d10ca201b40e7868f8e2e145c9bb463985a2194431c868f116202ec6bc8269039e146c9b9468f8c720b44040812f039e19641c8871721de0ff428d80c089371a3c16886511bc24dd424d903904163e4c7fe89488d1f0b44040866b0ca224c4781868f228e2c3c31983931b6618e499e92828d1f0b4432889910f124dd2313c9b719221be46a14311a29241e4985430584720c440894301860215fc089830b1c250c061808f130646161a180c3090d1d0a5618086270dd60c143b8429392d60a4c14a82a11b2d1a9e28d851d03411a8e15186a68cc317fc00490390cc111163cc84448d3f077c45a463f89ce1cea1e5c79d0795176e15c8fb28a770c5429d44479562253a221c5db0c7d02963248442806f02942234029806e00a215ac1d905691a761628f568c8b0784322408983c2022234bc2c523f10ebe16883ae81970e7c06546898f421daa21bc4370ca1090612f8240887317ec21c43cb8f320f2a342c14118f519160ec86448113076404443bf92fa0dc41df467f860a0c746f546778afe161c181830c8cd70b1404946658daa06820e9c1d31ced198e8ce80b1044119769ec8e3c8cb7102c313c80b0602189c6bd4259846e)) (q (ReplayFast.packedGroup 6 0x2e39b903926aa44bc243847908ea147409e898d06aa158c06a800b090e343c68091591a121d8c0d3878715d9091612282470afe0c8464c4247863e0c8c664424582260b6c1928cba843706f4502846f227d083e00a800f011507f62f98814806b00d46f841ed8a2e147c0e44121821a158a005c521190a17f4219800b0a22341a07ec4530242186c07e82d1003a07b485c868703f903f6090861b08a6045c3bc80fd03b647f49cd814d2166158208bc2d1003a045c352892281fb048422980fd03d2103424a87871686080410391fe81fb3cec3da812108a641fc2fe86a5217634cc07e818102ae13245cc80b10e12111a0f9c3970cc90486168801d0d4a0b7c16884530242086c2fe82211eca0f5c35281f3041e00740cf87b5048a166c2a18506848b048410d85fd0442175422986a503e6083c29486a503e61dec090821b0bfa0f5c22986a505a200740cf85cf044205dc16884531eca459483d878c8437114c32786190f6a0b743a390bb0d4a0484168801d033e123406484370aa2112a107c7b50bf607f43ba82dc83e7121c0f941fd85a2007408b872083e7114c3c3812105a21454110923b0125048606480790816114c16881fd024212540f986a5003a420410781e509961d346ec420f8b4a47fa0fec4110d4a0b4400e90810242102c0f987b5092a169412283f30c32114c16890c721761a94167871312e607f40f4852d098637620fec1e1088e31b435541f38242102c3c3412188a61a94168801d210242ec0cf87b5087217ec09082b30c321234352845321760b4400e81210c3217ec26285b5042107b621090b8833f17642ee85d30bc64e2a0b5c06f1f3105861ee85ac827b0dfc81c851d06aa26342ab80d5027a05844f7902f02d5066e28a878682d713c45d14161a072129209ed03906fe2fa45418b9d168a24d48ac85050bfa2bac4bb83ed07c2248c5f9874917d504961f582fe821707b40fa8dd0817f16ac36f84010f0d01e60ba84870a860584100840b07421f041ce810b1f8a02041d285550aa225742c08079214203e416781fd0d7e431c1bf819f02d604949c582f7017e04f40f984f103362f120f9cbc1073201cc833419ba48a13c40cd416b839e2934597416182d60e840858fc508160e741d282cf0f820804315854302c1068e128805d0c05049695381e314fe367c0d1821b04ca3262085c5550102431c09240bd821602f46e041b59dc60a5c6d4419f8f82160479d8078824b15440928555074a1984624419b980e30f46188c3714322f8c6158f2d1601049609280c90089058649089030e25052e1f48b16823b122c50b410b817a4dfa065c0cb08ae33ea065c45908ca3c8a057c411042502563b6847b12cd01f651c8cbf0a0501e60cf892a803301e400c8bf480f316d42d38ad5033600644f48049015e153c0e793dd17221e9c781811d0e86377c2cc8b828033052c56a80cb172201e406e804907da02540f98b890f56006489781cf059a499403e8b3d169e223444487f31086233c426916316c60ba45ac86f3041e4adc8a8884707161c6c0858067136230b200cc09501962e440a58ad500920fb40b0807903d6020400c811326c60e8c0da81ce83e7025481781cb8a9a0b120b0c14b15aa032c5c885830b2a16d45c4409580920b3459e807902962b540f580cb17223c0c08e80bb02c20fd404a8b6282c304740658b9102962b541f68079169e05844008803105e23943768fed0ede09cc10c831b037f102c71e414b82960fdc5b18049059a2cf413a80cb08160ff45a782030102194c781811d1dd6366c78084ad037e3bec70582370632397a0a5c14b205e2e2403c81f3059a0124043879b0f2e032c5c88f03023a3d445b18c270cd20ac496b414b858a020c00c8e228197032c56a84010d1d032e0a58b4f009201e41f3810d019606b400c8112819701e40a58b4f021a066c87e8b89009202041fc82cd0816032c08781cb048e2dba065c04907f22d8c59e82750816052c5a780790ac6429c1c186df16b209bc38080cb04e237a2123c7b90406020441582990a3a0a1c4b941cb8aa614fc0e790a716fe158c28e9172836b0e5c5ac800702960b142a68b911a5a2e2414893e082970ffc347409980de0f9c04c810d029505260da8149250506d6036888f1a3d05260a487c106fe071c2298be4829301b468f845321d201b40a441a5a40a01220a4d1af1fdd01b668f845305a20b140a4806d0b6d03f6773856f1bb101b60d2854f08a6347c162928300da03f416a82cd2305069622982c5113a05269a48d1f058e4a0c168815f02920b5476684e51661052668f806d18ae18ea07ec06d19ce069404082d12506347c22992fb0b6a0b343e1851902920b5490484bf21fa145c302826f01fa2244176855c8293114c04091dd00b211b49c98dd880db020468f8453079e00ec036933f0bbe05243cc81b3010d01b69418d1f08a6020441b92c506ee01b424d41a58102347c22981a5267e015c77391ff0f4215020d2d283034a347c072808108a6477416683771d9a442c4d541a58102114c2b08d1f24120b1c2a0419f85e60ebc5f64181a3de055a0aec6670799056e0848012821f00e404581b511ed042637582a1033d02360469127036a2332063cdb705463ce2009c0131d4240e49bb4013a6ee0424263815d0afe016476d805b1f1e) (ReplayFast.packedGroup 6 0x11cc040869301a6083c98392fb059a014c8858169241200ec0a3819906ee1e8c04082d1003213bc6fb4199828e02041078083260e4bec0b4803b0d260b34029805708e6056c04b8608828f02041078083260e4bec0b4803b0d260b34029920900ae11cc1688177012e2c9c03f8db28077039c349808301023fd401d8eff0a6e051c2a0926b268a1e6c2b98199010d05de5478c05155505a604180810ac1056e6d984611d45022e041808100763bfc2ef87a12691015e3748081007a022c02b820b010615043d092308287154c6374139859a411c162413393a613d457e41279ad63a0428a84bb1cf9044605681dc820f041c3c48f62820f3d4c2558f6281af048c9ed409180060b7416887c1200e06ba001c00305d60bcc0af80d7051e05440b4817702e602444a4893703b90246168803b11921bdc0d99039123217446b787e101c6041c0488da71e560a6c77041079e0a378c14d801281c738246ae829b1c71024611280908007041c17980d705ba0b4400180e30026056c01d811104c604e2088c8d91d55038e06b80a50e2e0bcc0af8193039d000e001828f02e605dc052810702be035c16880e3131e246415d8037007619a40d882e281c7038c1754003851e05dc17582d1007a000c48c80e3859e0ad2001d03902be0a3c0b980a5020e0bcc06b869b0bda1e8c07182150c1e056c38b8e17063a18d400188a711661b442858d72820f041c175886b0d8a0bcc0af82dd0222049c3d1851b11464f3c1ff83f508c21e52093c2eb02220b4443786ce82230b4443782eb051e0b3c1008111028a0a2c1fc91a482230bac43582f701ae0bcc0af82dd05a21e8c176410782be0b82001c2eb051e08640018107069208540bb8169126e1b3a083c0d7020e09a4001821905ee0b44088857f042a0d4412881b10e2e1a347b281cf0f76247a088c127051d041e001815f051e049c6ae82a11c71000e10c82f705fa0bac179815f051e0544083811105420904001894902660ccc79580eb0a364fa2099c35104a219140a1400381ae0d7c40c87eb02220bf414781510176000a088c21905ee0bf4179815f01ae0a3c0a8813305fe361c071819d0a36360c088850d1b090676083821905fa362c2f28717033a361217fc15f0432261c06b82f3026600cc17b82eb051e1a6c188860f06b60bfc1998de50612042217fc2fd020e08641a8851b05fd0c460af8219130e035c179813318b620643f5803305ee0bf4175828f02a2252418491a91b4d0c2632283bb006e263a17fcc5b102e212c0a882ff1b4604442868da485ff0d641ca42fb8776109217bc2f302be407c14742f382be0b1e16387c10d51057e0af82cf17e10bb69248e9509e20e120afc2dd04221a2c25e847921560b4498f802305da057c243896f1146038c76685f90d0210aa176c313051d0bae91d828e82870aec4c740d7851e05dc06b40d9a01e084206bc14301ae0b74108868b05d60a3c168801d1eca132c0f0805501b21cd43a8803b1b5a38f484b80370cd23ec42eb85d107f20eec4d086850d11050e0b9828e81af0b74108868b051e0bb401e803b1b5a38f406b82f302860b3c57c42f3851e198c2eb8d6f131d0bb6168931c85d70bac14782ed1c7a36b40628d3f05ba084434580d7131e063421782b481af036406b85331f610bb617582d1030d0bae16e82d104221a2c0af8e3d00764c7a052c0a505c10b96451846112910b8e24b84a11c2e376a170c2dd0f762f9216ec54d05b71544147c2d10125094612883548453088427d85fd05d5089e23a811e83fb40040fe88170b961e42112c31d236907ae34f828f03d1060e3ab804907da060c50a8081058a2aa42a7893103d6089495a41838092163c0c186fd0ff6220c85f847f0dd23762112c45d044a1e9c0e38c38844b071c61d402f84520894113802f1b9503c6238846904420196078806485ab11c43d285331d790ade29e8c2a816715ec0598563063e0c24731419d8bee06720d1d13f034507f614f876103f90ace1238a2e836b0a8c0da42b18506071214bc717039d0a463c382798a32068213acb2f0cde2e32128c351036234ec4bf42478c5a18c40e74223890e17e210dc08121e22ac42488c6711d1038e3db80e304f1085e9b582d3089a0a2a106c3630822104c35f41dd8f82464c354409d813a2ec204dcfd92156002400590e70bfe4d9c7e481a126d623fc921864b0022185c04d81dd05a6021c0278f750f2e162a0eec21705960bec0ee93cd226d026e2ff800b00123f24007822326d640bc145815f059a286a005c7bd090e026c39b841703b607742a9800b059e08347ec85b325ce18540d093e305960b94489420d8e6e002c2a9912f059e40bc04d84870bd1002e3de8737082e076c04d848700164f8c8e087010c360954006801704360d04106421b8e6e467a005d3550e6e154c3b9912f0016415c11082d2827b244411c858706463842076c0290459037e8c48b2080eb01d400c409ba6ce121c06f83a3225e3bbc005935501da026c3248b4302ae414c31581ae81db121c06f83a3225e3bbc076862b064e286c237815e81db154c07640df8e6e4d548ac88f7205e04f406f800b048e0b3c10d424785a6432404d413d8e6e44ba06fc13d26aa1ef439b9159082e23dc0ed8247224a1c0c06f93e2848f40bc00f855305c60c9a09ec7371f51)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc11e8823083d046e2d585a5027603e2087c11701e203f43148f3b0f6a4eec0e38135023603e40878c6f0b3604ec0a2c475261d04ee5ce8bb517822f1438f8bbe826b045c07883ff0dc21e1c4d3828f0cc24a5a08dc1c72776045c07886a5059e3cec3da82d1003a3f6416f811b2192415c00a84db050e158431585a90b361034173411b85a2007416f876d0442066c07e87b50eda191c1148a8319be38f208bc0f101fa0b3c79d87b500f248ec1008fbd04b24eec1ec810f028a046c08b865d021204d410a831d0c8e057c7588b44826b05cc1e2411b8c36166c626411780f248ec0878fbd04b2154407886a501fa3cec1688647035e045c2ac822108d6132a08bc01d033e06bc5ce8f65263e0be401c830c821f045c07840f585a2007416f40f181e2155c078807924760f647de825904020b3c79d814501ea19744a4810f0f46073c38b81098dd604243ff410f81e2155416780f11f7a3cec03c87b52776080491d825301ea000c1d8859b0e82313207ac0f100f24eec7de923b04b2154410082cf1e761ed407a859b26260b9a07ac0f901ea150c0878193255d043e59281cf165a2cbc5909013165503d63da859a81e303c41ff867281e30b3c79d87b505a203d4339840b038e05fc087811b0ac2401c0788efd04ee11f44f286ab105217d208dcefd0f65043e16786730816100420680f51e761ed416884db12e2088429f809281eb14541b040e780f20e9a065c0cb1e3e3c6422f8cf281cb169c07c406d99260a8c6a3403780da00ec101803702dd01b61938037a6f600dc6178afd03064f7461d403780da00dc2758c32806f285401b8c3b01ce0394101803b02dd039e101803b0b4203d201bc59f01022aa416682c508622f7c0f781ad01ce2f0c00c8bef182a014c01b883881cf00ec11f40e595fa060c617806d8b3216d200fc01f00da0bf407280e7021e046c28d835482370bf403680e501ce1474087c03b094a088c08d8463026a043c7454135853e0a746e6411b8076129406e91f3200a079a087c2a3095635b2073c01f00da043c08d848706aa14748f9803b01ce32542568d2881cf12ac01d8cd304b6039a08dc10f003e046c13380e68237039401d8f75009e046c07c8135224635e40d48e990a4647ca09ac01f0966121c1aa84ab1f81043e036801f021e00ec06e82fd026a0eac1b384b31d764b6c9334135990a35a46bf92911b69043e01d869905a2114c81783fa81cb007c036803b01ca1c14073d02f05a200ec34c920281cb007c036803b05a236b46688019040640bc0d5401f858a039431582d1003e039c16683a3042d039e072803b072e269412440e581ca022c16240e580761a62045c54d0d5501b601d806d009e1894045406d85a201b4072842d0076015c072c0e701ca01b416888cb00763dd4027811b0d32028e16883fb0146043c1f681ad0d29043e01d82d11e6a26cc95140e7a05e039601d804f04060b341cb8ccc8117080c166905e80db173c01d8779047d015e082847c80a7102c02b83fd00da039401d9039068e0b342078057065e080c7ba804f01ce043c029803b040603a406790231bb20a249ba937705b2322c125808b0291043e205930e81cf395c82f87071c41039616880878a9e3afa036d03900d9020e5d684dd175501b601d820301d2033c81182cd05a205bc35592d70bce20cc98780bb0512098444d4057807640e410180e9019a408c42f823280a7015c214837f0076013c7ba808104060b340749023019e01b4029916d1cde0ddc1ed92c5225e1ef41a383f5010e052423e883117520e1c59340538106014c214803b0406408c7ba805701d2033c036808306fe44bc04081ad0712013c41b83db059a0fb46ec8a970cd223ea041c03b1eea10a402b8203204603a4067806d0106118c23084ad1925020e01d840f040603a406790230852020c23e808b01ca110410d8dd881cb00ec101842908fa025e29f8ce4811714cc3104087a74e1ce2041c03b0406408c166804f1eea02041688be902ee0f6c1ae83f5106206241c38bdd1806301c0ac8bfe80db0dfc01d808127c60dec1ba92090f321c1c228808703ae11f41978a8280af10a41bf803b009e3dd404082d11f06080c166902300c2417c66688eb23de20cc1e9862305d20f6c962814910ee38840c7883102261f74817899f02aa3ae41fd4053885226f201dc083058a020401d8eff00da014c041847305a24c3c9ba91f304d22c7201dc47300a600ec02b808101ca020c97d805300761b8c36c90b10d2501b628d820b0076014c23980578c761502029c54f0077014c02b808b0076020c239813b00d9022e029803b010602041688891011605dc5418169025e0b342da82e91062160c6098393178a30e461e81d517c1022e02b930e80a7015c04b930f0102020c23982d102ee2a0c0b482cd05d2022c4988053048200640e78b2716e604d459c40978102020c02b847300da016c99f82d1041e039c172809681cf034c166910a812f1394024403b8102020c07385610076015c23982cd035a4b149dd83f91fea043c26d85632306025c304815b23ed039e01d8057010611cc04082d1028e05a400c80e70292091c77f82cd035a4b141fc8c6f0ca625220a3c03b00ae020c23981690292051c0ccc2cd23dd05a604092c51505051e040847302923bfc034403b8106) (ReplayFast.packedGroup 6 0x11c0d642778162071c052851d03020882058c36f035d011e058820117f641ec3cc83cb0d76011c20b41818f820b3c108818117c906de1358ece80eb01d42a980c3036d01d61ff80f480e701cc03a40f58aa603d413b81ae81eb1b7c92380f484ef1b7c85440f581ea09da147c6570cb10a2e2c692a684c31e5c13041a39f76068a144c6c506090a1e3d084448027004c6a5410b82a2042a13dc079247509b62c184a684c712143d242618f3e0de212dc1c702d109665a3869106464a6209ec085027a041c23284ae84a7143c2be4251881e0942102c31d0d21034610280d1006d094616083be849714cc0a4424982a2024a11fc40b095d049e0938e7a847b145c6a0423ba27e4b5a114d241068a089e2438226826704cc112c89b096634a2111c51d043d086e5b9806f022d085e2a88210826712b444d4035820e09ac257402986fa00a401a40d18c7e134c068409789ce139404b401f803e04ca105c01f12e9047600f811c80eb007c03a40df803e037a06ac01f01a9042e00f810a840b007c50e408d803e02320d2c01f034901c600f8070816f007c05b401d803a181a101c01f0c1507e600e827a83eb007c20e41eb803e127a0eec01d0945075600f871083a7007c35e41cb803e3d920dec01f1e8d06ee00f8992836f007c0de41b3803e271a0d8c01f142506be00f8326835b00740dd41ab803e28b20d4c01f160d067e00f891a833b007c0fa419b803e27920ccc01f09c1064e00f8a1a831f007c5fa4189803a3b920c3c01f1fa1061600f93988307007c98e417f803e44e20b7c01f143d05a600f82d281b7007c06d415f803e27120adc01f1219051e00f8a02828b007c5004143803e27ba09cc01f13fd04de00f8a0e826b007c4fa412f803e272208dc01f144d045e00f8a1881d3007c4f140dd803e2702069c01f13e5034600f8a10819f007c51140cd803e289204bc01f1411020e00f89e68103007c4e1405d803e27b202bc01f13ad014e00f89d480a3007c515404f803e276a01dc01f1451007600f801c8057168444f401f8056007c02882d1039a015c01d804f0d5500ee00f802b00760b4439b936b22d208fa027c01f005603340b8401f8056013c003840b003d013e01d802b04060b1402990390466013c2e7809680a7017401d802b0406408c029824900a238dc742405d807600ac16281050271014e205802a809f00ec23e804e80a3072c015404f858a00ae015848700a6020c02b805d05a24b5c02780510105013e015804f028a020a027c03b059a080c0158081009e38aa040c2d100ba012401d8081258a13a48128b2e8103020c0408142819b121c029c2d100a6026a028c03b00a2013c7ba802b05a2080c166844d1c563ac438981b72326157a041c03b00ba16ba02bc203062d00ae01582d100ba00ec7ba804f040634dc96b402b807600ac0fc8057255e014c07481e127d5015e015812f00ba015c0f081e501a6034406780cd23a60f6c4758e3d0d55015e01581f9007603a2015c05d05a200ac06e80570092045c7dd81a319fe0e1c0414117859a045c06e803b0236080c3de89350dbe04d42018f75238232d41de9250826b00ec1998642823744bc08bc05701ba00ac01d808106ee31bc16692c505d247bc08b80532072028c23e8149031d045e01d82cd026a080c02e80810ac200ec7768501245e05348a6816d0e1226d491886c1029245942c4405781ba00ec01580570146014c06286b08147041c13684ae80af0f6489783d901ba00ec02e8203059a105c8f7879b2692045c72b80570145045e01580dd04060f6420b879b00760b348f7934900ba0204168811727ae046a08bc02b01ba045c10183d9082e1e6c01d82cd23de4d2402e808105a20ba437783930237015c4af411787b206b206ec0dd005600ec95780530102080c20b87990236045c1bb411b805600ec95780531d8e018666c82a3239900ae0158061023604dc0e9826b1e9a00ec259809c8237046c01d82d10092051c0ad845b26861ac20adc02b05a2154c01b414785a2056c024411b8056037601d92af00c3014c897402b80c200ac09b80dd0d42485a06ec06100764abc81c896509563d32015c06100764abc81c811b028e0b4402480dd00561d147a640dd80760184957903905a201240a38d0d05463212015c2d1009200ec957903912ca051c8d680dd005618dc3a28eba828f014c7274061828e01840adc0531f06363a0a3c06100ba0b4402481471e9a056631784e917a5051e168804920721a8493841378076342c3508d0c80c3018401d82cd026b041462540618332020402e8561026a034c9a4934f227e068c3d0879b256648bc92685010406105c00a898500c104d602e82d1055e046e01d8ef30b8e116a043ce71064a3d0a02ec05d00a640ba02ec087040a00ec7ee924b1eea013c02e8779199a40bc2da87c308da173c2eb88a90eee32d42cc8538822f00ec7fd4087810e0b4401d90d90a9a2242043c03b05a2021c957410f847615e2000c0e10001024604880938076024a07ed20927c61582048d0ab02f602442a885b70076061c8d740f185721c541cb841108260b0c30f81ea8187121c3da82d1003a3cec16780f10c5203f43528117021e0dfc205800921021e1c4d3863d1c0a3b14315939914ca27cc5938b95176a2efc0f884090186061408d83971752)) (q (ReplayFast.packedGroup 6 0xd4402c861b01ce1de4206840f07ea0b0407d891f050e111c484405992b2042410a81bf063a025c1bf819f03e61334049805900221ec402388de833f25644a48109042a06fc18e837f1f3e1ac432681a50b8e067a0dfc1bf0c5506967cf89590f0604240d283ad1145083e3de9223041d089e3c28c7682cf0b2c073400b801603f206cc2bb01cd030e718831d1f1102e64c68355012d029e27a808e81172c5427a808a814b0ed402440798102059c03c84eb018501e60408167009202e49ee80790cea153c06c87a726f6029c2cb87431bbe1664052416789da020206fc5a71e91037656193dd1575020606f808101be153427280dc810313a4040414787d6041a04bc167028e153404b8036844307cc1d5421b83e6024a0a3c4ed02ce025c2a68146841f24d448f40d581aa0fac0e9420387d60fa407c407b9036012c03d409183e602420fcc63301ed034e01b84ed01a507d66f9831d1d3d07ce2a68157273a039a056c0ad038907c626480e6835715340ab405780ae19bc027412f825e02d40d541e5800e268a0e6c7170b8506ae522866f014d04be097866f01bd063e046866f006d0486046818f0c6606aa08bc549043902360e68c37011a1544556408d811a2dcc1c98c3d039a153c61b408d843607941d58117182e05440e68c370f8640bc7ca83f5011a2c040908bf283cb045c60b840b03ca073461b82072205079610d81f103ca102c2578bf316020f9c5e341e582a219aa08bc21b03ca045c0f8c037074611740f9411783ca086c08b81f103f2301c3fb81f483f3073461b8117006e0e7c5b98c3d1d360ada0facbf3039a30dc60382d724b248646158547187907ce08b81f1006e0e8c1cb8b73187a301c31791b883cb086c12483aa839b045c27a8036839713cc277811a81ef091c00c401f803e2bea001c00301ed01ce0018072812f000c04b41c7800608ea00fc003003d00de0018036837b000c159409b8006026a08ec003023906ee001929c8033000c00c41af8006451a0d5c0030c7106a600182a68093000c02441a380060a3a0cdc003040506660018242832f000c0fa407f800601fa0c9c00321cd06460018280831f000c476418780064b9a0c1c0031e05060600188b082ff000c4c8416f800606ea0b6c003035d05a600181aa82cf000c0d44165800639820afc0030331055e0018192829f000c0c741438006061a09ac003039904c60018c3e823f000c0bf4111800605ba07ec0030ca1039e001816881bf000c0af40db8006307a06cc003157d03360018b128187000c55c40ab8006033202bc00300ad029e0018a4080a3000c02840a580062ada04ac003189d023e0018b1a8117000c58c407980062b02032c00318a101563b08106808b3cec3dc839d125501060018094803b007495e402b84de1904750401d8ec2006e69a8cdb069d000e00180c91bb1000e00d8229008a05342a8801b0452000c0228185029a16d428a81328037011409a801b01a613545de401b8056089c02286ab0ab61efc015801d1442005400d80a7015610441cb8545132d00ae022802a803b011400e802b838e1aaa00ec0450822102c1678065003a4c1435585991f9d007603c80c30f820154022801d0f3a1bfc04581810056078483e8197203a06447d283f1127e04c4020811f030a059c2574065973e13540a1402b818600743ce80790dfe022c0c087c100aa3f5402283d51f1a0194247808f037a036c01588f70b02405c06f84ae811f07a41b6872901cd022e24887e900cb005400d80a7029e07a200ec0790f8201148788ab10f4a111c24893910e96003c053820f113e059407c8c7d030a0074989405580aa001c7284055808a40e402a90ab0bfe0884260803d011641fa02ad03900aa0884032847d2072015411084c1076e084202ac0fd008b011402a8e51014a003c00a80a7015608d42e7808f131e083a047c0072072023c11040a5808a01547288007207212442eb85d1046a0f8c006808f859e095202ac04500aa002492040558452000c02290390442011c0d14045808a04440229241008a01540b886b1038e066a022c08f02e20112047c2cf0cd1011602a8223011e02b47ea8ffd209a19a411485c70c3208840228663034609f40b6408f8446121c8e48e3d02120854326831d011e08a40e381611d62099c0ab85c70a6225cc45185f9214635ca047d1c9038e38f4108819b08ea099c8f94055800611ec00182291faa18ac205800304520b740cd82c70f4500f630d8fc90bfe003c0fc40399e0a0a6c7ce400380aa00f4026930f009a0b74108868b014a000c02a80390122072c04987c104f6011c1c083f5123e121c1a84055811e01540c182db01b106b66fd81f2834b23e42e38b96826b139c2678134833f17b471e8109239225bc38b88ee83031c8c8d24141998a0a8464940fd85ba1aaa07bc049034a4a2a068c0c9261d03166d78f411d6e0a8c14683f51e6102c61928562814303140504047816206bc02380b11891011e05880d104221a2c07b804701fa07941f984ca808f03440588047040205040be8003029b067c5e084eb01a503de06880b1030103460d780b184b640bc29e81c7040e1f0c02f80d0808f011c384814d02da482407b80b10f86081c817826106620b2412883bd09b502c60d7804703024822023c0b1038e084434582770ac2) (ReplayFast.packedGroup 6 0x50c15e82bb00861c3400a80710182158481c8121241201b407981770f724eec29283ab1bde074c727816307ce025a036c0430e1a03042b08015057601c409092092072050c15e8ef3106e044472481270a6607ec20a8def02c60e241f68181152e01b405b866f00e5058e3738290824f01c481c80430e1a03042b080150576048490481431de6044482e838907da010c38680c10ac2005415d8071024248240a190391de620dc7248ec303d21914093851704f1049e021870d106e49f40c08c708243001c2088186823307b498a40c1828601c415e82bb008640bc2098411000e40e462f82311f8a025c1198213027a003c2e88301006e0a3431793db023101c6021870d002a15e40b693dd024201c404b83e90d960a2c06080f70a3e07b408c407180861c342bc816d27ba04840d1814302c6129415582fd072e049c4d283ed21ae01c20c3c0151a620e9a093c187103620744088893024e45fc6b54187802a079c721416380861c3400a92af205e158490480430e1a36b42bc80f702ed050e0a181730125050e15d8143131e086a0a1c1df03b2050c0268091002a02cc322837b0f32105a0a1ce8722620af415d80150126103c4c782d50782065c10b40438086153c0b64141802a04a6957816080bb0064337827509ea017208ec205168d003604880971f8a0034227822714cd04460489298802f0e4400b40cb98ee299c18180ca82030d347d48096817f05046a34051865e0eec8c3404380a20134028840b026a010c05f90390462001c62f8259012d02fe028840b026a00540e785690325022e077808b036502b628c812880a30144073902f0f860054088913f099208748eb85330159014602181cb012a13c402840438202010c2a780bf27ba063c07e80b7039d040602180bf0a9e4f740c78015012203f412081ce817f010c9ee808d031e153c0e7805b80b60244004405b881604d400a819326021a740cf4043823a016c10580bf0efe010c0c7803703264bf2021c08d012e0fa407382ab031e005404890391fb203cc2058043020e12bc764917f1b7d016e08e801501ce016c07a86df07fe102c080856504e2475c0f590708203016c07a840b07fe1b7c20687bd01ce00542ab810100b20bec8eb8210820303d41ff809708161b7c79d8519105633b40b187030285016e046818f01ce08440b0913f00b6064c00480f30c32061a004c015081600240038100833f0fa404b4193802a4af409a92da80b7005404880930d2e016c2a5918d0481050e14a8e3c823f06c401b402b805639dc0588f4e8203025c1f48e5481e702440c780b701d303a42768036816f005466c9276802b050c3628193002a02dc080811f00b102de079854d016d03ce00a81bf033e050c0c980b70a9e03f4079419f816e07cc0cac5510125050e00a8143090e04220c9c01506fe039c15c81be823f0dbc05b4101816e40bc1dd85da81ff0a2407f81b51e2a0a6c76f40ff851236841918d52802b40e400a8dd8807300e46f140fb857e03fa079c6b1052e2522047c62f011d03be1948078816f0054635815681670d2c059809681373dfc6948f851c620ab47c4405986a20c3404b40218172104c2088020807f121c04d403d8aaa01e2010c3f1035a025a00bc1a1012d0056243805901ce0b0400a803d0325005602c80e7057e0b0481c80b7007e3f1411a85cf0ba20054206880d081e0ffc1fa80170a5233e40f4841906e614aa00bc1010d7207a41b98418802b0164048803f1f8a001c11a85d1016e039c16089591b1e40bc010841703b20804077899d080e0f5400a8017041e124c0d0851904a503be03c80bd01de047c38b83931cb607549b940ef820e028c14b402180b200fc7e2800712b2363c05e82350ba2173c05b903901ce0afc20a87bd0f7203bc126802105d2068428c80f281df1ee43de84152072256412b8419002a33e424980ef01e740a463887170ddd00fe02c80b701ce0afc160903901222564006800f002200fc07980fb082610543de819f1346095c0d085d717f206520cfcd8f01ce0ec403c812b03420ba41778908825704ac04b40fb81e6016401f8011001e003407382bf0582256407d8079033e093c0d282330ba206bc1b4839b092610442bb81e8835f025c07382c11b1e101c095d3d70255069601f800f034208bc1b881dc833f268c12b81a10bae188c48f900d092503ee04883b10402079420b40f3816e0164207840b081a004400780e7057e0b0481c895901e608cc12885d109261d4c2cd840281e700fc008800f001a0ffc1fa832f045e03cc22181dd06e60bbc0f440f384ae15c465540b780b207ec05b880d07fa08cc7e285d1001e3eb424985a1038502de02c8091016e07dc4ac902f22b2363c03c814f0726047a05bc1fb01ce0b04205841303ca0dac1188447038101664ac80fb00b218ac207840d021206fc4a4871706fe039c16082bf01e6067c17e83fd07fe02dc49a9093034902de05b81af039e09a46bc41a5929206fc1bf8fbb20c225bc5cb91c90d6218340ea8183110e35e20cfc1bf06fe067c31540fb80b225640df837f0c56186c0738779081a103c16080f301f6067e04b83bf052903ee07382c112b218ac206861b0ef206fc1bf83fd07ea03ec07e8047124610642bb856a81f711bc26581aa80b325640df837f021218ac10a831d012e))) (q (q (ReplayFast.packedGroup 6 0x1464010833b02d1008600485bd00321464287823102e2055c2e481f08033154c00480631e76059400985bd002e067400c827300424d5c0d08097258e1604077808b1fb20c041198fc50ba600444cc85830b7e222c416802700fa0fa40474027833a0a9491c80a700ad008600b800900c6154c0098f3b003214fc2de81f308a60f241e38031012e0ba443e80391b5a158c010803f05ea36b401f83ab004e025c00a80e705560a0c1428051018a10ac430881d00761d840b4403b820e206c7594039812e16f42098411000e1cbc07380d91daa464c63a81e9031246ec4d281c680633cec00c82fd0062008420883a701b20d92018c2fd01ce036415e80230ac60c8c7274023882602ba00cc5bd002a363c05e862b000e039c04b91d701de022c3658018802700242a98063002e07cc22983d908160fd41fc8097090e008c1dd804f00a63f6411b803d0b06004c1d58563004e00ea009c165033a160c2df888b105a025c02982371fb20864009803111aa00ea018c57f01c61c5c09581a880270bd400a80c3055200c42158013063a038c70185b1195d004e00a80391db616c4009403d8816025c02982370079014e0848215063a38f2027c06300460eec1fc8009002e1464287842722e22c441494023890e018c1fa809707f21034207840b0012005c01185190a1e45c45888299061d008e243806307ea025c1fc840b07b200242a9801703e60c347ec82371f8a008c01d8583007b01e409584b0807705940ce85bf111a1fcc03c80e702ca025c2de812b0756158c900805102a6015c0b5805c8033013c26f8b088013153400c80090aa60252004c0530a9a006407381f300ca00ec1f6866f007a002405b846f227e154c620811a8077006401d85530aaa037201dc01900a6153400a81f300b600ec05a809900de025c2528007007e394a01dc11b01ea00ea02dc01900a6153407380710132025c1fa805b00d501c62a9811a80d7026404b83ff02bd01962a68072807b005496d840b220d006601e80530a9a14fc00b81f300d600640a787ad021618bc1c98065019e00ec8d585bb021a234c04b88030dce0ffc96a80bb1e76160c85b813680cb0e4c31787ad013201bc74d8097044246e41cb8c0a803301940558019013201bc1c9809704420ffc00384a480d70fb403580ab003201bc1c9806c80d71e9c1f684530cde01cc317839300da027c037806b0d921b1c0ad8071019d01ce276808280e3318438e867d0cf219ec36b40538a9a005c0298555147d014e00b8053019a14fc5858ad303e601bc74d8b1500e20884036840b074603d40a5809680e31ef400b80cd15a600541bf838d070e01d45778b17278e4f8c33781db016e4b6c47e841680db08fc1104061802a018200bc06d03f601cc00b8aa68043031c7a7401780e2008400381b90f3201b400a81df031634cc1bd85d10c8a21dc0e48517002d01ce03980710042001c0dc879b002a059a039c06d03f601ca010c06d03f60084039c1e1154d008603681ed00da18ac07382bd004204b40384021a7b60082038c07100da017c0fd8aa70a9a062c02d815680e301b4039862b03f601c2039c06d012e07ec87d82330e5617442e993db1cd20bc48b080ff017901c6056883480db017c1fb806381ce016c0d5405f801a039a02dc015084500b60838113012212bc006845305560054016815500f63b240978d8080b30c5408384af0226009c0aa831d00f63b2a028c00d0442114c15580151e823aec7a685eb0fa610aa006c05b00861c3407e8089001a102c0368579020e001c62f8231012e396c4ca400d80a20dbc006405180b20144021805b01121c3407e80a90a36018a02cc05100e21034207804300b6022438680fd002a016402f8073012e0fd405492af0032252419c80bf05760af482681551c9a3f4c26484d914a502a6021805b01121c3407e8143129101ce13781f480c7311c23180be80bf0144021805b01121c3407e8db280a30034038880d068e40e4048804300b61c3407e80151de6052408e809707ea0cbc0318bb70a7a1122006c05b002a017c038840d081e010c386800d0ac201cc021870d01fa016c81c8051126e092c0e240518a6a0522006c2bb00e2103420780430e1a03f402d814300e640e41a3880d20d605f41d885b9027e014405483f50786025c006861d019502a681c80430e1a03f41a981d7001e4222039c0430e1a03f40a1814080e3010c38680fd205e01b402d801500bf475c098405b80e2016c00a81bb02c2475c264913f0f86081c817904d00be14cc158407180b6010c38680fd002a0dfc20581bb00e2475a02dc07300b64f740b6405b831e016c0464073806e010c317870d01fa005405491d704224f740c780731e9902a6021870d01fa01b401b80430c5e1c3407e8015015202441208db3031e0e3c1ff80968153010c38680fd002a02dc9578565031d01ce12f809119b101b60a1806d00e20dfc0398015205e159c079812880e701c41bf814300861c34817807302c200543a280b681131c340fc4073820e028c07b407180da050c15d8015040201c41ce8307250e168a038c06d02a2050c15e82bb00861c34038817908260e840ba80a902ba022404b80730b021acc2a88263033101ce04b903921f6195409e818f011a0fa4735407180da159c0a18dad207203cc4d7811080db) (ReplayFast.packedGroup 6 0x174c00891d705f200ec79d812500310036082800c802f0c0400b82390b0e0c8c4f88265193d005e036826513ee3b2a00ac001254e00c4122801b04ca0c8c6f3400f800e0bf400b82230816004c28b830105fa004c111840b0a2e160420889a306d20e7c1ce80e700a6005417e82bf03d23f1402480f9001e0044317843d14da04945ed4017802e317c00b800705fa268c209841103fe088c29f852901ce0da415f82c1073607a42ba8900802f001c17e82230816004c2c08731000e0bf4111840b002636e402980150a9a05640244013841a0afc1608022800f025c00983a30742001c00b802180be001200bc001012e004c0298397000e041423e8fbb257a12ac955401382f6086a006c00123e5002e0008e9d00aa3a7a002c00102fe0614662400180020bf4002802e8003025c00280010432121c08080e707ea0ffc1fe80210016014400b400b801600f400280268017014c04b801300160d2401480050a4e0032005c097000a000410c80b301ce0aac005805107ea0ffc1fe8021002f060c862401384320014000810101ce0aac0058052800b014c2058013012e0e8c2058013012e0004002803d090e087c0d0401384460092002c40b005200b40008097000a1a9c0154005812e102c01480e705560004020821905721a9c36e801301da06844088825012e00a4002801680271464009402b8d0600aa009c0410025002e02080a1001500be04b8223005d00960008487258d002e0208219013a009400583aa805f000410c8487061900060648000804b0104134826719d223446a3400b8082086404e826b1e9a2344774400181ce008401280e700021534237803280030094000800a804b039c01080248053005402b402581ce00040208047004a025c208841300a600bc01a8029066e2c0c1608d9e8053025c18f85ef01f600a201ac053008e010410c8363257a00ac25c81e2805f010401a40298082086401440258432011c36e80e70556010417e832d065603b44088825072e0e8c029802d004a03c43418017808200bc1358016808f0004817816e807f0aec1b2402b805609740db402b80823852014c04704d6326a012c041043217e4076881710b622cc0148001254e4af400e801b07de0ea4081868303fa17149548b7a801b0034002c2fd0dca0172000c223090e102c002800108a600940048682804b09bc2b1832527a9001601f82190bf20104014804b045620643ed800108a60824030846f1bb204cc98791e3005612cc07080251bf23dc400287c880c308642fc80410052012c11588130f9600042298ee726ee4c3c9ba8509039a026a025c21904de02c4719402b9ab223d46e1400184320004137856300560c949e98086805f3224694827f19c500060008027804e00ba01fc041044a009e133930e801b010410c80268003012c8d182190002003402580d2801b0034021803f1145012e025804108c604ca025c04b1ab212cc718404b805e08642fc930f09ce01da017c0410265000602f80610d060184020821900be00bc40c87db076600047c38d271e7e38bc8a0815511ea012c46b8f6f1d9e14c47be400180c200dc02086a11e8238c46e680011a510186030846126e90186020805f00c23e1c7c28dcb1a4e3cfc71784bb02aa3e0446b85091ef901860208467026501060f9819502c2086c0bd804080b705fc6dc4041843605cc0688041090e09ba020c05b002a025c024821b0742019c02082690c5e18c41108bc50a9e047a020c04101924dd202ec02d0d05005e7c280171b95016e10d80970742032410c804100d101662a7814c80af08640874053829e01462a681610a9e00b4074404f8012017a023cdf31c020974656403d88ea00f201fc70d217648b201ec0fd0e1a010c2ce80e70a9e00ca01dc04922b629a200ec01d254d00ce89f86aa805b00cc2a8802c8067114c02f818508a6017c019804909e604e2019c08908a603f4049803d0756351c0198d49007600b49ee805f08160e5c2578761033500f6229837f00be011c1bb4033805a00ec019803d0102114c02f84f3009100f61bf845300be0e4c12d902f238e217410e81908067022401d82fd08a6024c07e805f0756001c19e8343065a351c66284af195a33ec2f9803301d608b440c87eb006604540d3823c8077114c04980fd012e00ec01c83ab007a0224027803f1a91013e20584af06420c8c1858cc5195a33ec28c84271e920cd201fcd470a36145c69384b51a8100f601c8453012600ec1d5840b005a4f7402f8bdb08a6024c257809707d60f7c01e82470302037c06d403d812e0fac229809301fa017c6a3876501ca350201dc45300be31ba01cc45300be0612018c5ef199d00b6229816c804f2bfc93d40218012003200cc0a50289005e4688ef8802731c41358626801315540318009002e154c00980190042147c28b81ef004e03bc0168031012d008600c80130012154c03180171e76008428c802700f200b4095803185d20e22016c3ed0b2a02ec6dd402780f204ac1748a9707264192010c55300c600641bf8013002e07cc22980b9007e00840138a9705d2025c18a84af0226055403c402786fe02e401f80211e76005407382ab00b2025c174838907da00b2010c0610145006608280130032145c28684b10042317c31540218b92127200cc013001216f40318f3b0032)) (q (ReplayFast.packedGroup 4 0x2e004808d0816001c02f80f902fe051a002c0090816001c005800f01ea017c002805f01ea048c00a817f087e36e2007c0090816001c046801100b2001c17e80090016102c0468011001a0024002400d873a0e9406b81d080170024005800d081603d4010400d800e0bf4111840b0012023400685170b02004c00e8052801b001c004840b011a002c17e8223001a003c39880530b02004c9de400f811a102c00740118002063c1f48e80801f00dc00b800f0b12483c136400b800e088c205800b0022145c00ac2fd248e01142c040118016002402f83a5073a001c17e8223081607bc3c3919100b5002e1d2839d000e0bf4111800d0816002404680110a2e160400580130029005e0008e7d01aa330a00ac01d00fd0046000803705fa003c76c83eb226a06042c48e96801f00040838e7d037a16540c0400d8816002400393dd011a00dc10180010cda3a02004c1f30012001c17e8223081600342088e6927b60dfc0f68053001e005c8b085d30465003e00382fd001a0024111840b0232201c0c69039001e11f2006c00700120bf4111840b03da1604009800c801f104c4d18f830d6a47bc1cd93c5206608ca006c01500a500260068c5f000e003420585550aa6153402980090446003c1bf801701ce0bf4208840b074e08cc7e280f9007e) (q (ReplayFast.packedGroup 3 0x6145e28a6507260eaa002c11701cd000600080090099000600580050822102c00382fd000240e401683a5007212bc87d82330e56174c9ed8f9105f20212000c001000a0024006870d074a010c0298039198a18c4024400d805a0012005c001000a102c004800705fa017c01683a500a600e425780490c6233146a38c930e561a8c65640058816001c17e80050016003487d9314801b002c004800500be102c00382fd011a0034395818527b612bc1ef8bb480170024002805f0826102c00382fd06fe002c9ee80f521f603e40bf8f3b0c7a04ea005c00900be102c003808d00160e942a7800f030a12ba007c3eb003d) (ReplayFast.packedGroup 1 0x13c0b780030a9a0002001c00302dd000609a8000800715342a7802d0a9e000c10d800680070014001400780a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28752 : (runProg 6 (evenMask 217) (s28752,get4 s28752 0) p28752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4798 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1542 96),Z5596,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2576 113),Z7065,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z172,Z3724,Z172,Z172⟩,⟨Z1048,Z4967,Z1048,Z1048⟩,⟨(R u38 Z1873 38),(R Z6715 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2824 63),(R Z7246 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3990,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1290,Z5156,Z1290,Z1290⟩,⟨(R u106 Z2113 106),Z6818,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),(R Z7484 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1396,(R Z5303 u84 84),Z1396,Z1396⟩,⟨Z2347,(R Z6921 u70 70),Z2347,Z2347⟩,⟨(R Z3225 u118 118),Z7763,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z878,Z4882,Z878,Z878⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z7124,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,Z5000,Z1095,Z1095⟩,⟨(R u38 Z1931 38),Z6736,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2871 40),(R Z7292 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,⟨Z1306,(R (R Z5194 u84 84) u86 86),Z1306,Z1306⟩,⟨(R u106 Z2179 106),Z6840,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3099,(R Z7595 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z683,Z4466,Z683,Z683⟩,⟨(R u96 Z1432 96),(R Z5334 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2381 106),(R Z6960 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,Z4918,Z925,Z925⟩,⟨Z1799,Z5833,Z1799,Z1799⟩,⟨Z2679,Z7176,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z305 15),Z3842,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1162 88),Z5055,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2015,Z6756,Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z7345,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4202 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1329,(R Z5222 u84 84),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6878,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3140 63),(R Z7650 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4741,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1481,(R Z5378 u86 86),Z1481,Z1481⟩,⟨(R Z2504 u104 104),(R Z6991 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z978,(R Z4939 u86 86),Z978,Z978⟩,⟨(R u40 Z1830 40),Z6028,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2738 113),Z7201,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3876,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1247,(R Z5082 u86 86),Z1247,Z1247⟩,⟨(R u40 Z2040 40),Z6782,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,Z7420,Z3004,Z3004⟩⟩,⟨⟨(R Z591 u44 44),(R Z4282 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1366,(R Z5254 u84 84),Z1366,Z1366⟩,⟨(R u108 Z2293 108),(R Z6900 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3195,(R Z7728 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),(R Z4771 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1508,Z5471,Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4823,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5630,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z7079,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z185,Z3758,Z185,Z185⟩,⟨(R Z1071 u86 86),Z4976,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,(R Z6721 u70 70),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z7254,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,⟨Z1294,Z5171,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6825,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3063 127),Z7567,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4370,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1403,(R Z5307 u84 84),Z1403,Z1403⟩,⟨Z2352,(R (R Z6930 u70 70) u118 118),Z2352,Z2352⟩,⟨(R Z3229 u118 118),(R Z7768 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,Z4900,Z887,Z887⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨Z2647,Z7128,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),Z5018,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6740,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7305 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨Z1316,(R (R Z5200 u84 84) u86 86),Z1316,Z1316⟩,⟨(R u106 Z2187 106),(R Z6846 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3107 108),(R Z7628 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z691,Z4506,Z691,Z691⟩,⟨Z1447,(R Z5342 u86 86),Z1447,Z1447⟩,⟨Z2390,(R (R Z6969 u70 70) u118 118),Z2390,Z2390⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z940,(R Z4922 u84 84),Z940,Z940⟩,⟨Z1812,Z5837,Z1812,Z1812⟩,⟨Z2690,Z7185,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z318 15),Z3849,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1174,(R Z5059 u84 84),Z1174,Z1174⟩,⟨(R Z2027 u104 104),Z6763,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,(R Z7351 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z555 79),(R Z4230 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1333,(R Z5229 u84 84),Z1333,Z1333⟩,⟨(R u108 Z2275 108),Z6882,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3154 127),(R Z7683 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4750,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1491,(R Z5393 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z6997 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3319⟩⟩,⟨⟨⟨Z147,Z3641,Z147,Z147⟩,⟨Z985,(R Z4948 u86 86),Z985,Z985⟩,⟨(R u108 Z1846 108),(R Z6087 u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2745 113),Z7224,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3880,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1262,Z5100,Z1262,Z1262⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6790,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u106 Z3011 106),Z7431,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4301 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1375,(R Z5269 u84 84),Z1375,Z1375⟩,⟨Z2319,(R Z6905 u70 70),Z2319,Z2319⟩,⟨Z3199,Z7733,Z3199,Z3199⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4781 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1518,Z5511,Z1518,Z1518⟩,⟨(R u49 Z2543 49),Z7038,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4860,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5652,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2607 49),Z7097,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3762,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1081,Z4983,Z1081,Z1081⟩,⟨(R Z1920 u102 102),(R Z6727 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7263 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4038,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1298,Z5186,Z1298,Z1298⟩,⟨(R u106 Z2167 106),Z6829,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3075,Z7578,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),Z4418,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1410,(R Z5311 u84 84),Z1410,Z1410⟩,⟨(R u38 Z2362 38),(R Z6935 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3238 63),(R Z7813 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4904 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z1758 106),Z5782,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2666,(R Z7135 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z255,Z3820,Z255,Z255⟩,⟨Z1145,Z5033,Z1145,Z1145⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6747,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2932 49),Z7331,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z506,Z4150,Z506,Z506⟩,⟨Z1320,(R (R Z5205 u84 84) u86 86),Z1320,Z1320⟩,⟨(R u108 Z2217 108),Z6853,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z7633,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z696,Z4638,Z696,Z696⟩,⟨Z1456,(R Z5350 u86 86),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6978 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z964 u84 84),(R Z4927 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,Z5870,Z1817,Z1817⟩,⟨(R Z2698 u84 84),Z7190,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5068 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6768,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z2989 u42 42),(R Z7360 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z565,(R Z4246 u84 84),Z565,Z565⟩,⟨Z1338,(R Z5234 u84 84),Z1338,Z1338⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6886 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3165 127),Z7688,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4755,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1495 u95 95),(R Z5412 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z7006 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩⟩,⟨⟨⟨Z159,Z3649,Z159,Z159⟩,⟨(R Z995 u24 24),Z4952,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u108 Z1853 108),Z6283,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2769 38),Z7228,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5125,Z1273,Z1273⟩,⟨(R u40 Z2048 40),Z6807,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z3024 63),Z7441,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z605,(R Z4310 u86 86),Z605,Z605⟩,⟨Z1382,(R Z5275 u84 84),Z1382,Z1382⟩,⟨Z2338,(R Z6909 u70 70),Z2338,Z2338⟩,⟨Z3203,(R Z7739 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z763 15),(R Z4786 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1525,Z5549,Z1525,Z1525⟩,⟨(R u49 Z2547 49),Z7043,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z4867,Z864,Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5685,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7116 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1085,Z4990,Z1085,Z1085⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6731,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2855,(R Z7288 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z489 106),(R Z4060 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1302,Z5190,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6836,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3093,Z7588,Z3093,Z3093⟩⟩,⟨⟨Z669,Z4450,Z669,Z669⟩,⟨Z1423,(R Z5327 u86 86),Z1423,Z1423⟩,⟨(R u106 Z2375 106),(R Z6943 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3249 127),(R Z7849 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u86 86),Z4908,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1785,Z5786,Z1785,Z1785⟩,⟨Z2671,(R Z7170 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z263 38),Z3828,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1156 88),Z5051,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z1943 38),Z6752,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2952 113),Z7340,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4190 u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1325,(R Z5212 u84 84),Z1325,Z1325⟩,⟨Z2235,(R Z6861 u118 118),Z2235,Z2235⟩,⟨Z3119,Z7642,Z3119,Z3119⟩⟩,⟨⟨Z707,Z4733,Z707,Z707⟩,⟨Z1471,(R Z5360 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6982 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z4935 u84 84),Z969,Z969⟩,⟨Z1822,Z5959,Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z7196,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1238,(R Z5072 u84 84),Z1238,Z1238⟩,⟨(R u40 Z2036 40),(R Z6777 u118 118),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z2994 106),Z7396,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4262 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1343,(R Z5244 u84 84),Z1343,Z1343⟩,⟨(R u108 Z2285 108),(R Z6891 u70 70),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3182,Z7702,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R Z5416 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩⟩,⟨⟨⟨Z164,Z3704,Z164,Z164⟩,⟨Z1032,Z4962,Z1032,Z1032⟩,⟨Z1860,(R Z6695 u118 118),Z1860,Z1860⟩,⟨(R u63 Z2808 63),Z7237,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1286,Z5152,Z1286,Z1286⟩,⟨Z2095,Z6814,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z7450,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4330,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1390 u95 95),(R Z5290 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2342,(R (R Z6915 u70 70) u118 118),Z2342,Z2342⟩,⟨Z3215,(R Z7746 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z786 79),(R Z4794 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u96 Z1530 96),Z5581,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2551 49),Z7055,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4816,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1551 u86 86),Z5614,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2577 113),(R Z7066 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1063,Z4969,Z1063,Z1063⟩,⟨(R u38 Z1879 38),(R Z6716 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2826 63),Z7247,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3994,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1291,Z5168,Z1291,Z1291⟩,⟨(R u106 Z2115 106),Z6819,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),(R Z7486 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4358,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1397,(R Z5304 u84 84),Z1397,Z1397⟩,⟨Z2348,(R Z6922 u70 70),Z2348,Z2348⟩,⟨Z3226,(R Z7764 u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨Z879,Z4890,Z879,Z879⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5764,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7125,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z5001,Z1096,Z1096⟩,⟨(R u38 Z1932 38),Z6737,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),Z7295,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z498 106),Z4114,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1307,(R (R Z5195 u84 84) u86 86),Z1307,Z1307⟩,⟨(R u106 Z2180 106),Z6842,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3101,Z7602,Z3101,Z3101⟩⟩,⟨⟨Z688,Z4490,Z688,Z688⟩,⟨(R u96 Z1433 96),(R Z5336 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2384,(R Z6961 u70 70),Z2384,Z2384⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z4919,Z926,Z926⟩,⟨Z1808,Z5834,Z1808,Z1808⟩,⟨Z2681,Z7177,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,Z5056,Z1167,Z1167⟩,⟨Z2016,Z6760,Z2016,Z2016⟩,⟨Z2961,Z7347,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),(R Z4206 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1330,(R Z5223 u84 84),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6879 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3151 127),Z7651,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4747,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1482,(R Z5379 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z6992 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R Z4940 u86 86),Z979,Z979⟩,⟨(R u40 Z1831 40),(R Z6061 u70 70),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2739 113),Z7215,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3877,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1248,(R Z5084 u86 86),Z1248,Z1248⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6783,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u106 Z3005 106),(R Z7421 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z593,(R Z4290 u86 86),Z593,Z593⟩,⟨Z1369,(R Z5255 u84 84),Z1369,Z1369⟩,⟨Z2295,(R Z6901 u70 70),Z2295,Z2295⟩,⟨Z3196,(R Z7730 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),(R Z4774 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1509,Z5472,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R Z7035 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4824,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5639,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2596 49),(R Z7080 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3759,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1072 u86 86),Z4978,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,(R Z6722 u70 70),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R Z7255 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,⟨Z1295,Z5179,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6826,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3068,Z7574,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4374,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1404,(R Z5308 u84 84),Z1404,Z1404⟩,⟨(R u38 Z2356 38),(R Z6931 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3232 63),(R Z7794 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z888,Z4901,Z888,Z888⟩,⟨(R Z1736 u42 42),Z5778,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z7129,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5019,Z1129,Z1129⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6744,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2912,Z7306,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z503 106),Z4134,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1317,(R (R Z5202 u84 84) u86 86),Z1317,Z1317⟩,⟨Z2189,Z6847,Z2189,Z2189⟩,⟨Z3108,(R Z7630 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z692,Z4510,Z692,Z692⟩,⟨Z1452,(R Z5344 u86 86),Z1452,Z1452⟩,⟨(R u106 Z2393 106),(R Z6970 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,(R Z4923 u84 84),Z941,Z941⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,⟨(R Z2695 u84 84),(R Z7186 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1181 u95 95),(R Z5060 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2028 u104 104),Z6764,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z7352,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),(R Z4234 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1335,(R Z5230 u84 84),Z1335,Z1335⟩,⟨(R u108 Z2278 108),(R Z6883 u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),Z7684,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4751 u84 84),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1492,(R Z5394 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R Z6998 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3320⟩⟩,⟨⟨⟨Z149,Z3642,Z149,Z149⟩,⟨Z986,(R Z4949 u86 86),Z986,Z986⟩,⟨Z1847,(R Z6088 u70 70),Z1847,Z1847⟩,⟨(R u38 Z2756 38),(R Z7225 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1264,Z5105,Z1264,Z1264⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6791 u118 118),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3013,(R Z7432 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u108 Z601 108),(R Z4302 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1376,(R Z5272 u84 84),Z1376,Z1376⟩,⟨Z2326,(R Z6906 u70 70),Z2326,Z2326⟩,⟨Z3200,Z7735,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z759 15),(R Z4782 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1519,Z5522,Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z7040,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4864,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5664,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2610 49),Z7104,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3763,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,Z4987,Z1082,Z1082⟩,⟨(R Z1922 u102 102),(R Z6728 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z7269,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4046,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1299,Z5187,Z1299,Z1299⟩,⟨(R u106 Z2172 106),Z6830,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3080,Z7585,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1414,(R Z5312 u84 84),Z1414,Z1414⟩,⟨(R u38 Z2363 38),(R Z6936 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3241 63),(R Z7815 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4905 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1761 u102 102),Z5783,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z7136,Z2667,Z2667⟩⟩,⟨⟨(R u38 Z256 38),Z3823,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1148,Z5034,Z1148,Z1148⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6748,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2940 113),Z7332,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z4174,Z512,Z512⟩,⟨Z1321,(R (R Z5206 u84 84) u86 86),Z1321,Z1321⟩,⟨(R u108 Z2223 108),(R Z6854 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z7639,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z697,Z4710,Z697,Z697⟩,⟨Z1465,(R Z5351 u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6979 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z113,Z3594,Z113,Z113⟩,⟨(R Z965 u84 84),(R Z4929 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R Z2699 u84 84),Z7191,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5069 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6769,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2990 u42 42),Z7367,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z567,(R Z4250 u84 84),Z567,Z567⟩,⟨Z1339,(R Z5237 u84 84),Z1339,Z1339⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6888 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3166 127),Z7694,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4758,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1496 u95 95),(R Z5413 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩⟩,⟨⟨⟨Z160,Z3697,Z160,Z160⟩,⟨Z1023,Z4953,Z1023,Z1023⟩,⟨Z1854,(R Z6527 u118 118),Z1854,Z1854⟩,⟨Z2771,Z7234,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1282,Z5128,Z1282,Z1282⟩,⟨(R u40 Z2049 40),Z6808,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3025 63),(R Z7442 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4314,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1387,(R Z5276 u84 84),Z1387,Z1387⟩,⟨Z2339,(R Z6911 u70 70),Z2339,Z2339⟩,⟨Z3209,Z7740,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z765 15),(R Z4789 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1526 u32 32),Z5550,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2548 49),Z7050,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,Z4879,Z875,Z875⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z7117,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,Z4992,Z1086,Z1086⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6732,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2859,Z7289,Z2859,Z2859⟩⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,⟨Z1303,Z5191,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6837 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),Z7591,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨Z1424,(R Z5328 u86 86),Z1424,Z1424⟩,⟨Z2377,(R (R Z6944 u70 70) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z7851 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z4909,Z917,Z917⟩,⟨Z1788,Z5787,Z1788,Z1788⟩,⟨Z2672,(R Z7172 u118 118),Z2672,Z2672⟩⟩,⟨⟨(R u38 Z267 38),Z3829,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 Z1158 88),Z5052,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u38 Z1944 38),Z6753,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2953 113),(R Z7341 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4191 u84 84) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1326,(R Z5218 u84 84),Z1326,Z1326⟩,⟨Z2241,Z6862,Z2241,Z2241⟩,⟨Z3124,Z7643,Z3124,Z3124⟩⟩,⟨⟨Z709,(R Z4734 u84 84),Z709,Z709⟩,⟨Z1478,(R Z5361 u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6988 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R Z4936 u84 84),Z972,Z972⟩,⟨(R u40 Z1824 40),Z5960,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2707 49),Z7198,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨Z1239,(R Z5074 u86 86),Z1239,Z1239⟩,⟨(R u40 Z2037 40),Z6778,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3001 106),(R Z7397 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4266 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1355,(R Z5245 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2286 108),(R Z6893 u70 70),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3188,(R Z7703 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z743 79),Z4767,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,(R Z5417 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R Z7015 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3357⟩⟩,⟨⟨⟨Z165,Z3706,Z165,Z165⟩,⟨Z1037,Z4963,Z1037,Z1037⟩,⟨(R u108 Z1864 108),(R Z6696 u118 118),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2811 63),Z7238,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z5153,Z1287,Z1287⟩,⟨(R Z2107 u42 42),Z6815,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7451 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4338,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1392 u95 95),(R Z5291 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2343,(R Z6916 u70 70),Z2343,Z2343⟩,⟨Z3219,Z7747,Z3219,Z3219⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4795 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1533,Z5582,Z1533,Z1533⟩,⟨(R u113 Z2569 113),Z7056,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4818,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5615,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u118 118),Z7070,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨Z178,Z3739,Z178,Z178⟩,⟨Z1064,Z4971,Z1064,Z1064⟩,⟨(R u38 Z1880 38),(R Z6719 u70 70),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2829,Z7248,Z2829,Z2829⟩⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,⟨Z1292,Z5169,Z1292,Z1292⟩,⟨(R u106 Z2116 106),Z6820,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z7487,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4362,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,(R Z5305 u84 84),Z1398,Z1398⟩,⟨(R u38 Z2350 38),(R Z6926 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3227 u118 118),(R Z7766 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z885,Z4898,Z885,Z885⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5765,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7126 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1098 u24 24),Z5013,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u38 Z1933 38),Z6738,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2892 88),Z7296,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4122 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1308,(R (R Z5196 u84 84) u86 86),Z1308,Z1308⟩,⟨(R u106 Z2181 106),Z6844,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3105 108),(R Z7603 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z689,Z4498,Z689,Z689⟩,⟨(R u96 Z1439 96),(R Z5337 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2386 106),(R Z6965 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3577,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z927,Z4920,Z927,Z927⟩,⟨Z1809,Z5835,Z1809,Z1809⟩,⟨Z2684,Z7178,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,(R (R Z5057 u84 84) u86 86),Z1168,Z1168⟩,⟨(R Z2024 u104 104),Z6761,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z7349,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),(R Z4214 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1331,(R Z5225 u84 84),Z1331,Z1331⟩,⟨(R u108 Z2273 108),Z6880,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3152 127),Z7657,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4748,Z720,Z720⟩,⟨Z1483,(R Z5380 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2511 49),(R Z6993 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z4942 u86 86),Z980,Z980⟩,⟨Z1834,(R Z6063 u70 70),Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z7216,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3878,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1259,(R Z5085 u86 86),Z1259,Z1259⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6784,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u106 Z3007 106),Z7423,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z594,(R Z4294 u86 86),Z594,Z594⟩,⟨Z1370,(R Z5256 u84 84),Z1370,Z1370⟩,⟨Z2300,(R Z6902 u70 70),Z2300,Z2300⟩,⟨Z3197,Z7731,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),(R Z4776 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨Z2541,(R (R Z7036 u70 70) u118 118),Z2541,Z2541⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4836,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5648,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2597 49),Z7095,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨(R Z1074 u86 86),Z4979,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1918 u102 102),(R Z6723 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z7256,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6827 u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3071,Z7575,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4398,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1408,(R Z5309 u84 84),Z1408,Z1408⟩,⟨(R u38 Z2357 38),(R Z6933 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3234 63),Z7795,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z889,Z4902,Z889,Z889⟩,⟨(R u106 Z1752 106),Z5779,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2664,Z7133,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,Z5020,Z1141,Z1141⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6745,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2920 49),Z7320,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4138,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1318,(R (R Z5203 u84 84) u86 86),Z1318,Z1318⟩,⟨(R Z2212 u44 44),Z6848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,Z7631,Z3110,Z3110⟩⟩,⟨⟨Z694,Z4586,Z694,Z694⟩,⟨Z1454,(R Z5348 u86 86),Z1454,Z1454⟩,⟨(R Z2398 u102 102),(R Z6971 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,(R Z4924 u84 84),Z960,Z960⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,⟨(R Z2696 u84 84),Z7187,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5061 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2029,Z6766,Z2029,Z2029⟩,⟨Z2987,Z7354,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z557 79),(R Z4238 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1336,(R Z5231 u84 84),Z1336,Z1336⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6884 u70 70),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3163 127),(R Z7685 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4752 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1493,(R Z5405 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2524 49),(R (R Z6999 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩⟩,⟨⟨⟨Z155,Z3644,Z155,Z155⟩,⟨Z990,(R Z4950 u86 86),Z990,Z990⟩,⟨Z1848,(R (R Z6095 u70 70) u118 118),Z1848,Z1848⟩,⟨(R u38 Z2767 38),Z7226,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1265,Z5114,Z1265,Z1265⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6792,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3018,Z7433,Z3018,Z3018⟩⟩,⟨⟨Z602,(R Z4303 u86 86),Z602,Z602⟩,⟨Z1377,(R Z5273 u84 84),Z1377,Z1377⟩,⟨Z2329,(R Z6907 u70 70),Z2329,Z2329⟩,⟨Z3201,Z7737,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),(R Z4783 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1520,Z5547,Z1520,Z1520⟩,⟨(R u49 Z2545 49),Z7041,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4865,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5669,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2621 113),Z7106,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3764,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1083,Z4988,Z1083,Z1083⟩,⟨Z1923,(R (R Z6729 u70 70) u118 118),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z7281 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4054 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1300,Z5188,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6833,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3084,(R Z7586 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z659 79),Z4430,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1415 u32 32),(R Z5317 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2364,(R Z6937 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7817 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4906,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨Z2669,Z7142,Z2669,Z2669⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R Z1151 u24 24),Z5035,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u38 Z1941 38),Z6749,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),Z7333,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4178,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1322,(R (R Z5207 u84 84) u86 86),Z1322,Z1322⟩,⟨(R u108 Z2224 108),Z6855,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3115,Z7640,Z3115,Z3115⟩⟩,⟨⟨Z703,Z4718,Z703,Z703⟩,⟨Z1468,(R Z5353 u86 86),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z4933 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1819 40),Z5872,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2700,Z7192,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5070 u84 84),Z1235,Z1235⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6775,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z2991 u42 42),Z7392,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z579,(R Z4254 u86 86),Z579,Z579⟩,⟨Z1340,(R Z5239 u84 84),Z1340,Z1340⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6889 u70 70),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3175,(R Z7695 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z738 15),Z4764,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1497 u95 95),(R Z5414 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7012 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3345⟩⟩,⟨⟨⟨Z161,Z3699,Z161,Z161⟩,⟨Z1025,Z4954,Z1025,Z1025⟩,⟨(R u108 Z1858 108),(R Z6563 u118 118),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u38 Z2773 38),Z7235,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1283,Z5136,Z1283,Z1283⟩,⟨(R u40 Z2050 40),Z6809,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3030 63),Z7443,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4318,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1388 u95 95),(R Z5288 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2340,(R Z6913 u70 70),Z2340,Z2340⟩,⟨Z3210,Z7744,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z767 15),(R Z4791 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1527 96),Z5562,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2549 49),(R Z7051 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z876,Z4880,Z876,Z876⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5703,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z7118,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,Z4998,Z1093,Z1093⟩,⟨(R u38 Z1929 38),Z6733,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2860,(R Z7290 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u106 Z492 106),Z4066,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6838,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3096 u44 44),Z7593,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z676,Z4458,Z676,Z676⟩,⟨(R u96 Z1426 96),(R Z5330 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2378,(R Z6945 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z7852 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4911,Z922,Z922⟩,⟨Z1796,Z5788,Z1796,Z1796⟩,⟨Z2673,Z7173,Z2673,Z2673⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨(R u88 Z1159 88),Z5053,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1977,Z6754,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7342,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4194 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1327,(R Z5219 u84 84),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6872 u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3127 63),Z7648,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,(R Z4735 u86 86),Z710,Z710⟩,⟨Z1479,(R Z5374 u86 86),Z1479,Z1479⟩,⟨Z2454,(R Z6989 u70 70),Z2454,Z2454⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z973,(R Z4937 u86 86),Z973,Z973⟩,⟨(R u40 Z1825 40),Z5987,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2712 49),Z7199,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1241,(R Z5078 u86 86),Z1241,Z1241⟩,⟨(R u40 Z2038 40),Z6780,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3002,Z7411,Z3002,Z3002⟩⟩,⟨⟨(R Z589 u44 44),(R Z4274 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1356,(R Z5246 u84 84),Z1356,Z1356⟩,⟨(R u108 Z2287 108),(R Z6898 u70 70),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3190,(R Z7721 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4768 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,Z5433,Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z7031 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3359⟩⟩,⟨⟨⟨Z166,Z3716,Z166,Z166⟩,⟨Z1038,Z4964,Z1038,Z1038⟩,⟨(R Z1867 u104 104),(R Z6713 u70 70),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2814 63),Z7244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3982 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1288,Z5154,Z1288,Z1288⟩,⟨(R Z2108 u42 42),(R Z6816 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z7458,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z612,Z4346,Z612,Z612⟩,⟨(R Z1393 u95 95),(R Z5299 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2344,(R Z6917 u70 70),Z2344,Z2344⟩,⟨Z3222,Z7756,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z788 79),(R Z4796 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u96 Z1538 96),Z5584,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2570 113),Z7057,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4822,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5616,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7071,Z2594,Z2594⟩⟩,⟨⟨Z180,Z3756,Z180,Z180⟩,⟨(R Z1070 u86 86),Z4975,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1887,(R Z6720 u70 70),Z1887,Z1887⟩,⟨(R u127 Z2834 127),Z7249,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,⟨Z1293,Z5170,Z1293,Z1293⟩,⟨Z2135,Z6823,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7488 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4366,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1402,(R Z5306 u84 84),Z1402,Z1402⟩,⟨Z2351,(R Z6929 u70 70),Z2351,Z2351⟩,⟨(R Z3228 u118 118),Z7767,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z886,Z4899,Z886,Z886⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5766,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z7127,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),Z5017,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z1934 38),Z6739,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2903 88),Z7304,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4126 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1315,(R (R Z5198 u84 84) u86 86),Z1315,Z1315⟩,⟨(R u106 Z2182 106),Z6845,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3106,(R Z7621 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨(R Z1444 u84 84),(R Z5339 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2387 106),(R Z6968 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z936,(R (R Z4921 u84 84) u86 86),Z936,Z936⟩,⟨Z1810,Z5836,Z1810,Z1810⟩,⟨Z2685,Z7184,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z317 15),Z3848,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1171,(R Z5058 u84 84),Z1171,Z1171⟩,⟨(R Z2025 u104 104),(R Z6762 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,Z7350,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),(R Z4222 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1332,(R Z5227 u84 84),Z1332,Z1332⟩,⟨(R u108 Z2274 108),(R Z6881 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),Z7682,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4749,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1490,(R Z5381 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6995 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z984,(R Z4944 u86 86),Z984,Z984⟩,⟨(R u40 Z1837 40),(R Z6064 u70 70),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),Z7223,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3879,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1260,(R Z5086 u86 86),Z1260,Z1260⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6789,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u106 Z3010 106),Z7424,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4298 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1371,(R Z5257 u84 84),Z1371,Z1371⟩,⟨Z2318,(R Z6904 u70 70),Z2318,Z2318⟩,⟨Z3198,(R Z7732 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z753 79),(R Z4780 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1517,Z5506,Z1517,Z1517⟩,⟨(R u49 Z2542 49),Z7037,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4845,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5650,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2598 49),Z7096,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3761,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1075,Z4981,Z1075,Z1075⟩,⟨(R Z1919 u102 102),(R Z6725 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z7262,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z480,Z4034,Z480,Z480⟩,⟨Z1297,Z5185,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6828,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3073,Z7577,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),Z4402,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1409,(R Z5310 u84 84),Z1409,Z1409⟩,⟨Z2358,(R Z6934 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7796 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z4903,Z910,Z910⟩,⟨(R u106 Z1753 106),Z5780,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,Z7134,Z2665,Z2665⟩⟩,⟨⟨(R Z244 u70 70),Z3814,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1142,Z5032,Z1142,Z1142⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6746 u118 118),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2921 49),Z7321,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4142,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1319,(R (R Z5204 u84 84) u86 86),Z1319,Z1319⟩,⟨(R Z2214 u44 44),Z6852,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7632 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z695,Z4634,Z695,Z695⟩,⟨Z1455,(R Z5349 u86 86),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6972 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z961,(R Z4925 u84 84),Z961,Z961⟩,⟨Z1815,Z5869,Z1815,Z1815⟩,⟨(R Z2697 u84 84),Z7189,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5063 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6767,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R Z2988 u42 42),Z7359,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z562,(R Z4242 u84 84),Z562,Z562⟩,⟨Z1337,(R Z5232 u84 84),Z1337,Z1337⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6885 u70 70),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3164 127),(R Z7687 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4754,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1494 u95 95),(R Z5409 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),(R Z7000 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩⟩,⟨⟨⟨Z158,Z3647,Z158,Z158⟩,⟨(R Z993 u24 24),(R Z4951 u86 86),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u108 Z1852 108),(R (R Z6096 u70 70) u118 118),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2768,Z7227,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1268,Z5123,Z1268,Z1268⟩,⟨(R u40 Z2047 40),Z6806,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3023 63),Z7440,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4306 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1381,(R Z5274 u84 84),Z1381,Z1381⟩,⟨Z2330,(R Z6908 u70 70),Z2330,Z2330⟩,⟨Z3202,Z7738,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z762 15),(R Z4785 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1522 u32 32),Z5548,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2546 49),Z7042,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4866,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5671,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2622 113),Z7107,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨Z1084,Z4989,Z1084,Z1084⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6730 u70 70),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2852 127),Z7287,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4058 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1301,Z5189,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6835,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3086,Z7587,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1421 96),(R Z5323 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u38 Z2368 38),(R Z6942 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),(R Z7842 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),Z4907,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1770,Z5785,Z1770,Z1770⟩,⟨Z2670,(R Z7150 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u38 Z262 38),Z3827,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1153 u24 24),Z5048,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z1942 38),Z6751,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2947 113),Z7339,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1324,(R Z5208 u84 84),Z1324,Z1324⟩,⟨(R u108 Z2225 108),Z6859,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3117 108),(R Z7641 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨Z1470,(R Z5359 u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z4934 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1821,Z5957,Z1821,Z1821⟩,⟨(R u49 Z2701 49),Z7193,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1236,(R Z5071 u84 84),Z1236,Z1236⟩,⟨(R u40 Z2035 40),Z6776,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2992,(R Z7395 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z586,(R Z4258 u86 86),Z586,Z586⟩,⟨Z1341,(R Z5243 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6890 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3177,Z7696,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4765,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1499 u95 95),(R Z5415 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z7013 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩⟩,⟨⟨⟨Z162,Z3703,Z162,Z162⟩,⟨Z1031,Z4956,Z1031,Z1031⟩,⟨(R u108 Z1859 108),(R Z6564 u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2775,(R Z7236 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),(R Z3911 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1285,Z5149,Z1285,Z1285⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,⟨(R u63 Z3035 63),Z7444,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4322,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1389 u95 95),(R Z5289 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2341,(R Z6914 u70 70),Z2341,Z2341⟩,⟨Z3213,Z7745,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z785 79),(R Z4793 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u96 Z1529 96),Z5563,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2550 49),Z7052,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,Z4881,Z877,Z877⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5705,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7120,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,Z4999,Z1094,Z1094⟩,⟨(R u38 Z1930 38),Z6735,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2870,Z7291,Z2870,Z2870⟩⟩,⟨⟨(R u106 Z495 106),Z4070,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1305,(R (R Z5193 u84 84) u86 86),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6839,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3097 u44 44),Z7594,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z682,Z4462,Z682,Z682⟩,⟨(R u96 Z1427 96),(R Z5332 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2380 106),(R Z6959 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4917,Z924,Z924⟩,⟨Z1798,Z5832,Z1798,Z1798⟩,⟨Z2678,Z7175,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨(R u88 Z1161 88),Z5054,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1978 40),Z6755,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),Z7343,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4198 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1328,(R Z5220 u84 84),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6873,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3128 63),Z7649,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,Z4737,Z716,Z716⟩,⟨Z1480,(R Z5377 u86 86),Z1480,Z1480⟩,⟨(R Z2477 u44 44),(R (R Z6990 u70 70) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z974,(R Z4938 u86 86),Z974,Z974⟩,⟨Z1828,Z6013,Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R Z7200 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z364,Z3875,Z364,Z364⟩,⟨Z1242,(R Z5080 u86 86),Z1242,Z1242⟩,⟨(R u40 Z2039 40),Z6781,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3003 106),Z7412,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4276 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1364,(R Z5248 u84 84),Z1364,Z1364⟩,⟨(R u108 Z2288 108),(R (R Z6899 u70 70) u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3194,Z7727,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1507,Z5470,Z1507,Z1507⟩,⟨(R u113 Z2536 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3375⟩⟩,⟨⟨⟨Z167,Z3719,Z167,Z167⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨Z1871,(R Z6714 u70 70),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7245,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3986 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1289,Z5155,Z1289,Z1289⟩,⟨(R u106 Z2110 106),Z6817,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z7459 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨Z1394,(R Z5300 u84 84),Z1394,Z1394⟩,⟨Z2345,(R Z6920 u70 70),Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R Z7757 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z789 79),(R Z4797 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u96 Z1539 96),Z5588,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2571 113),Z7058,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28752 ok28752)
