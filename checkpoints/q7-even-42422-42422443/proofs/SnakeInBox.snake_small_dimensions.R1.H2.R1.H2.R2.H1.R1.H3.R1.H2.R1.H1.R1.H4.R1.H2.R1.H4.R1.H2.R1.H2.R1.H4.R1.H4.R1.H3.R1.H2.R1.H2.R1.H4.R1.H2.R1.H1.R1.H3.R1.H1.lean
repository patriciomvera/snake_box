import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s38800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 9002641686692668473352) (lf 57349)) (node (lf 85837127663781805736280076) (lf 9664225296) (lf 1098976173398458418) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 8265069170114444247064) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095537184) (lf 1004406080123928584) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 22541666230281) (lf 3285391) (lf 801717704049704972) (lf 22541666230281)) (node (lf 319523) (lf 12214255651) (lf 1098999263142838352) (lf 319523)) (node (lf 14698537163) (lf 100066832859176) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720617126) (lf 1098983322371915796) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892706439) (lf 3277107) (lf 1062930883168206868) (lf 13892706439)) (node (lf 1053944578863022218) (lf 123159530725472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361344659) (lf 131953610063926) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129856913489) (lf 93464864358442) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 3539291) (lf 9002983975657512042532) (lf 14295408773)) (node (lf 16443023509) (lf 9150449830861283524624) (lf 16443023509) (lf 16443023509)) (node (lf 9150593986187843240088) (lf 1008922877649223744) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712130791) (lf 1004413780866187334) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1138823) (lf 1056887) (lf 765686708007419912) (lf 1138823)) (node (lf 8117414157133615939732) (lf 878297595049787416) (lf 909830483788464188) (lf 8117414157133615939732)) (node (lf 12953559201) (lf 8855446045267516456984) (lf 12953559201) (lf 12953559201)) (node (lf 876611) (lf 1099000913752653832) (lf 876611) (lf 876611))) (node (node (lf 11342651529) (lf 3375377) (lf 972854491232206860) (lf 11342651529)) (node (lf 1026913085091496068) (lf 14631329882) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15839494284) (lf 7896026211044618059816) (lf 15839494284) (lf 15839494284)) (node (lf 8255266891) (lf 909817291058266148) (lf 8255266891) (lf 8255266891))) (node (node (lf 79724190736521) (lf 3440961) (lf 6567788577942053109796) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 1117015860944044099) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854716114) (lf 136352327729216) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8255348851) (lf 1062972119552196658) (lf 8255348851) (lf 8255348851))) (node (node (lf 13745439023113) (lf 3178857) (lf 8707709970787567370278) (lf 13745439023113)) (node (lf 16711688375) (lf 9150666003643397701648) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956933029675210) (lf 8855419053356566134862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 972888576562495562) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 2483200005) (lf 2023663) (lf 945830694041976840) (lf 2483200005)) (node (lf 1269911) (lf 13087506460) (lf 972880880585080892) (lf 1269911)) (node (lf 1630279) (lf 9297915703657241051164) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 972854491702034444) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3490077) (lf 747678907372978196) (lf 11476787339)) (node (lf 127005875364007) (lf 878304193596047406) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 963886879764824104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441600868458) (lf 1062972118612672548) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10134659219) (lf 3162443) (lf 8707628904894762926116) (lf 10134659219)) (node (lf 63225878470707) (lf 85771570872336) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 136353804124246) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 1062954528037240892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877001) (lf 3482023) (lf 972868785957175334) (lf 14563877001)) (node (lf 33539064487963) (lf 8264898033328603856920) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890977949) (lf 1080987070099226720) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 134148203995216) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764852231) (lf 17249050873) (lf 8707529812508821061644) (lf 4764852231)) (node (lf 6509830169) (lf 878297596123529256) (lf 118754235842628) (lf 6509830169)) (node (lf 14564253833) (lf 954868684588318748) (lf 14564253833) (lf 14564253833)) (node (lf 16443547813) (lf 105013293121556) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537279629) (lf 3227943) (lf 8707664924895688933396) (lf 10537279629)) (node (lf 7046766601) (lf 1135014320964337722) (lf 7046766601) (lf 7046766601)) (node (lf 50033618214931) (lf 100067235512366) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927727) (lf 1004421475300212774) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243006692703223812) (lf 3162451) (lf 972867685371641892) (lf 1243006692703223812)) (node (lf 2007219) (lf 100065222246416) (lf 2007219) (lf 2007219)) (node (lf 1549304248956297302) (lf 1080980470479323182) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980582645) (lf 118760074313796) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111115) (lf 3416479) (lf 990885382684540970) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 7084333434206809341976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 9150666047623862812768) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084797) (lf 1098997069152944216) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 548869) (lf 141304224653501) (lf 9002677715489687502856) (lf 548869)) (node (lf 103914386186381) (lf 927848735286345744) (lf 97863514849330) (lf 103914386186381)) (node (lf 1564735) (lf 981901277200597016) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1004411577682149384) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740061028098951421956) (lf 3178761) (lf 846753700323491852) (lf 9740061028098951421956)) (node (lf 1368227) (lf 12483584058) (lf 972892975212986450) (lf 1368227)) (node (lf 14698504331) (lf 14228455464) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 1004393987374891044) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3424567) (lf 8117477200926966628372) (lf 9346855575561)) (node (lf 3154436111) (lf 981902379597906006) (lf 3154436111) (lf 3154436111)) (node (lf 8929206032956583854226) (lf 113262180548666) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084186193) (lf 1004423674591936554) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838675991) (lf 3375457) (lf 6936741474914936373286) (lf 5838675991)) (node (lf 11437512784544503578646) (lf 9150512881256066826256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278171) (lf 9298167925027583557696) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 1007711) (lf 801715505831755784) (lf 1597579)) (node (lf 778273) (lf 981891931351760920) (lf 103361072889916) (lf 778273)) (node (lf 565315) (lf 9298239960631389061144) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 860278797688422412) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3227925) (lf 990868890815528972) (lf 2885787659)) (node (lf 56628540153895) (lf 15033983072) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028331806791) (lf 9297978760649094119464) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846266603) (lf 945860936114782244) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724123619464) (lf 3547567) (lf 7453232293481722200100) (lf 79724123619464)) (node (lf 4362461201) (lf 1117024662070427760) (lf 4362461201) (lf 4362461201)) (node (lf 1098999269854716052) (lf 119860592590926) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8255332435) (lf 105015977476156) (lf 8255332435) (lf 8255332435))) (node (node (lf 48929945329673) (lf 3342697) (lf 972868784883269670) (lf 48929945329673)) (node (lf 1581209) (lf 7084252369413516525592) (lf 1581209) (lf 1581209)) (node (lf 9224371956382669815962) (lf 9298167932724164952142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710125199448) (lf 122609103339594) (lf 13872528070710125199448) (lf 13872528070710125199448)))) (node (node (node (lf 10000343173) (lf 9445859000902036996286) (lf 1098953083654275080) (lf 10000343173)) (node (lf 1237135) (lf 927848736091652124) (lf 1098981670956892220) (lf 1237135)) (node (lf 12027736550504854511682) (lf 105563585773596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315726437) (lf 1098955282677751820) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3440927) (lf 6936741465019331723284) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 1080971124630487086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1117009267095699496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 860280998456541222) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013723795) (lf 3293515) (lf 9002812838871671652388) (lf 12013723795)) (node (lf 12282388627) (lf 8855139796094808195088) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 136354072559706) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 108858027065412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378251) (lf 3277173) (lf 1098969576328986662) (lf 1946378251)) (node (lf 67623924949035) (lf 95667712540696) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 16980599027) (lf 122609640210514) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9597689991) (lf 17249018097) (lf 738667310071709708) (lf 9597689991)) (node (lf 10805813401) (lf 878307491728326696) (lf 129749620686916) (lf 10805813401)) (node (lf 14497136776) (lf 8265069172313467502620) (lf 14497136776) (lf 14497136776)) (node (lf 7986815079) (lf 1004413777510744084) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3195179) (lf 7453331363877431509012) (lf 3154255887)) (node (lf 11342749833) (lf 116562058305614) (lf 11342749833) (lf 11342749833)) (node (lf 12470512451469747699730) (lf 14228504622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194343) (lf 122606687420454) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235091) (lf 3359063) (lf 1098968476817063972) (lf 117108257235091)) (node (lf 12013838485) (lf 14228258832) (lf 12013838485) (lf 12013838485)) (node (lf 14564384981) (lf 1080980471016194102) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461525) (lf 120952655151172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944730714125) (lf 3383707) (lf 1062942977796407338) (lf 15944730714125)) (node (lf 68723839311931) (lf 8855256894083166552088) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 122608834625599) (lf 778331) (lf 778331)) (node (lf 70926889492573) (lf 129757338239080) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 8117306057544056471560) (lf 155659)) (node (lf 103914654638221) (lf 1080953530431176720) (lf 9002956961756329164850) (lf 103914654638221)) (node (lf 516143) (lf 1135023664531472408) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 1004418174752014344) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 11342520455) (lf 3326217) (lf 8707709956493916209164) (lf 11342520455)) (node (lf 1315073083908046852) (lf 12885450816) (lf 1062968266563846232) (lf 1315073083908046852)) (node (lf 15906611403) (lf 131952670539816) (lf 15906611403) (lf 15906611403)) (node (lf 13282196222757368004648) (lf 1004400584444756004) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5435957263) (lf 3391803) (lf 1062930883168305172) (lf 5435957263)) (node (lf 96218744414351) (lf 1008926174237950042) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 136351925076026) (lf 119311307530389) (lf 119311307530389)) (node (lf 111225898279995991999184976) (lf 105015306387506) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429659287) (lf 3490145) (lf 801731998506172454) (lf 14429659287)) (node (lf 16577388711) (lf 1080980468466057232) (lf 16577388711) (lf 16577388711)) (node (lf 67626072629275) (lf 1008922878588747854) (lf 67626072629275) (lf 67626072629275)) (node (lf 9150697582724241866934) (lf 1062972120894373958) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1089541) (lf 2105591) (lf 7453331357280361742344) (lf 1089541)) (node (lf 778263) (lf 1080971123154092056) (lf 8707755018878469062716) (lf 778263)) (node (lf 1630403) (lf 6862945485923151052828) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1004406080392364044) (lf 1925351) (lf 1925351))) (node (node (lf 2885902347) (lf 3375385) (lf 6125057704176870785044) (lf 2885902347)) (node (lf 56628540137479) (lf 16644333688) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028197556239) (lf 9297996775047603634216) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 990896932388569124) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3260741) (lf 747687705076613156) (lf 1204243)) (node (lf 7583834153) (lf 6420151563962208682000) (lf 7583834153) (lf 7583834153)) (node (lf 48934106587159) (lf 138552290541646) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846332147) (lf 103360469008444) (lf 16846332147) (lf 16846332147))) (node (node (lf 84122774184073) (lf 3244397) (lf 909818391173873702) (lf 84122774184073)) (node (lf 2039961) (lf 9297861658262689251352) (lf 2039961) (lf 2039961)) (node (lf 68725718605853) (lf 1008923978503028822) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018101) (lf 122609640030288) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 11074183301) (lf 8658067553) (lf 1098953083654373384) (lf 11074183301)) (node (lf 8191210140627507527822) (lf 1080971123422527516) (lf 111057654333508) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 119857237147676) (lf 14430101703) (lf 14430101703)) (node (lf 7852630117) (lf 860278798225293332) (lf 7852630117) (lf 7852630117))) (node (node (lf 1206980094371930122) (lf 3178789) (lf 8117333085738890510356) (lf 1206980094371930122)) (node (lf 22542605918217) (lf 963877534855512118) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 9150548923247225389096) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 860290894061338662) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3457359) (lf 846766895268331556) (lf 14161436819)) (node (lf 16308920467) (lf 6862945479326081286160) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 138553498501216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028083) (lf 122609103093828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 3424633) (lf 846770193803214890) (lf 6107389979)) (node (lf 103916399648939) (lf 113259898847256) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 8855446079352376918102) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208351879) (lf 17248952513) (lf 8707601870102859120652) (lf 11208351879)) (node (lf 10805780625) (lf 981891932425502760) (lf 1062958370959196230) (lf 10805780625)) (node (lf 58829979639883) (lf 1117009266290393116) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927719) (lf 972882532805312532) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301985295) (lf 3522863) (lf 8117414150532183326740) (lf 5301985295)) (node (lf 10994736874783047434250) (lf 1008919579315667022) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092925651) (lf 136351119769646) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 1099000915765919782) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 3211609) (lf 972867685371740196) (lf 86321931657349)) (node (lf 1548437) (lf 131951059927056) (lf 1548437) (lf 1548437)) (node (lf 14564384921) (lf 8043744288718243676218) (lf 14564384921) (lf 14564384921)) (node (lf 9298276040563618513108) (lf 14966128708) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129505521685) (lf 3539327) (lf 846774591849726002) (lf 51129505521685)) (node (lf 1423205656265465884) (lf 8264979098121896673304) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827035) (lf 12818645087) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 1099008066416705644) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1138821) (lf 9445872513900345000124) (lf 747672310303211528) (lf 1138821)) (node (lf 121508719730837) (lf 878287699444989976) (lf 1062947375842918450) (lf 121508719730837)) (node (lf 1564847) (lf 9298122867041077215256) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 74773770788872) (lf 827459) (lf 827459))) (node (node (lf 11342520453) (lf 3244301) (lf 990868890010025996) (lf 11342520453)) (node (lf 1315106069256880132) (lf 1736867) (lf 1099008059235991656) (lf 1315106069256880132)) (node (lf 15839494346) (lf 8264925063722461151272) (lf 15839494346) (lf 15839494346)) (node (lf 8255283307) (lf 90166329376804) (lf 8255283307) (lf 8255283307))) (node (node (lf 5435957261) (lf 3244349) (lf 1062930883168501780) (lf 5435957261)) (node (lf 855780147877691534) (lf 1135026965952036954) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 117660629778496) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541484) (lf 1004418177570586674) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642887) (lf 3195235) (lf 7453331373773036159014) (lf 14429642887)) (node (lf 1499289) (lf 8265123208911926280208) (lf 1499289) (lf 1499289)) (node (lf 121510733439131) (lf 8855401038958056620110) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122665) (lf 122609103142986) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4630585349) (lf 2056439) (lf 8707709954294892953608) (lf 4630585349)) (node (lf 1319063) (lf 1134990677303123992) (lf 103361072988220) (lf 1319063)) (node (lf 178125514752004) (lf 7895963154052764991516) (lf 178125514752004) (lf 178125514752004)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3522841) (lf 738671709728833556) (lf 9597722763)) (node (lf 100617059377319) (lf 16912769148) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 954876381975134248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 90166933577764) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 3211591) (lf 765702101170208804) (lf 5570207763)) (node (lf 1369155863667130408) (lf 8264825971336519286800) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 103366625961301253300994070) (lf 16644735096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 103361072848956) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280490633) (lf 3211631) (lf 91266445082662) (lf 119307280490633)) (node (lf 16711491737) (lf 6862945483724127797272) (lf 16711491737) (lf 16711491737)) (node (lf 1567320846287716380) (lf 1008926177526284378) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056315) (lf 6980100176) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 8658034753) (lf 9003074032256896827400) (lf 1543577607)) (node (lf 4362346525) (lf 11275624488) (lf 6979977284) (lf 4362346525)) (node (lf 14430036103) (lf 138548935098396) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 1004400583371014164) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731940491) (lf 3309861) (lf 801722102096216084) (lf 9731940491)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 9298167911833444024360) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496389) (lf 3211601) (lf 9002857874867945439268) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 8264898028930557345808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 7896071250339426730030) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549875) (lf 14965932100) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 3187075) (lf 93463857627178) (lf 14698127515)) (node (lf 138001260044443) (lf 123155503644696) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 9298239994716249522262) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 122610042863704) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 747674510937079820) (lf 13356032135)) (node (lf 15100813457) (lf 1080971124227833896) (lf 1098989367538286666) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 8855401011470265925660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911015) (lf 105013293416468) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3326257) (lf 81369229721620) (lf 13892722831)) (node (lf 129204361715851) (lf 1135020368882270286) (lf 129204361715851) (lf 129204361715851)) (node (lf 133604958691475) (lf 113261912113206) (lf 133604958691475) (lf 133604958691475)) (node (lf 8855513644349823500462) (lf 93464864260138) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295441557) (lf 3359067) (lf 1098968476817162276) (lf 14295441557)) (node (lf 2007189) (lf 8855220860888101011472) (lf 2007189) (lf 2007189)) (node (lf 14564368537) (lf 7896134310629814681664) (lf 14564368537) (lf 14564368537)) (node (lf 7986798679) (lf 134153237332036) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384569869) (lf 878287698908119056) (lf 97861904138290) (lf 51131384569869)) (node (lf 12685107357) (lf 8855301930079440338968) (lf 12685107357) (lf 12685107357)) (node (lf 53332555800657) (lf 1004392885984198664) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672121417788) (lf 6936606350433440595976) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 90117) (lf 139105067049149) (lf 6936642379230459625480) (lf 90117)) (node (lf 85837127663781805736230924) (lf 13087408144) (lf 8707755013380910923826) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 9150512885654113337368) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 105012487815176) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9739988966106397196292) (lf 3293443) (lf 801717706465624076) (lf 9739988966106397196292)) (node (lf 352291) (lf 12215148598) (lf 129749620686928) (lf 352291)) (node (lf 15772278987) (lf 102265856147496) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642343) (lf 1098959680724262932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892968591) (lf 3309875) (lf 1098959680724041748) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 123159530987616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 136351656640566) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584211049) (lf 1004418177033715754) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822122132367603810436) (lf 3244381) (lf 990882084955062308) (lf 7822122132367603810436)) (node (lf 1098981675118133396) (lf 7896134284241535614992) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1794139) (lf 8043744292016778559552) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 122608834707526) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 1056879) (lf 765686708812726280) (lf 1204359)) (node (lf 8117414157133615939724) (lf 878301993096364056) (lf 103359462277180) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 9150593950447406153752) (lf 17248559293) (lf 17248559293)) (node (lf 876579) (lf 1004384090159480844) (lf 876579) (lf 876579))) (node (node (lf 6198790635083801870468) (lf 3457297) (lf 76972793921548) (lf 6198790635083801870468)) (node (lf 1368103) (lf 15033172003) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8264961092519480180776) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1004413778584485924) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 3473729) (lf 6936723459416915230756) (lf 88520417976457)) (node (lf 4362461225) (lf 1117015865977405536) (lf 4362461225) (lf 4362461225)) (node (lf 990910679573217428) (lf 138551351017536) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945346069) (lf 3211625) (lf 9002857875967457067046) (lf 48929945346069)) (node (lf 12282306713) (lf 6198808653873847435288) (lf 12282306713) (lf 12282306713)) (node (lf 8191345281055680184474) (lf 9150566958536455831630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515480) (lf 1004421477716131914) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 4630683653) (lf 2023647) (lf 990866690986770440) (lf 4630683653)) (node (lf 1269903) (lf 878297595318222876) (lf 8707836083671761879100) (lf 1269903)) (node (lf 56630687948871) (lf 95667980976156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1597603) (lf 76972794044428) (lf 1597603) (lf 1597603))) (node (node (lf 13624270987) (lf 3522845) (lf 747678908983590932) (lf 13624270987)) (node (lf 6715398561535624495238) (lf 878307492130979886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 981901278274338856) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1639378441399517284) (lf 1098983323445657636) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403094675) (lf 3195211) (lf 801730898994544676) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 7600761199080276983824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1062952873400983612) (lf 2007157) (lf 2007157))) (node (node (lf 7969714099905612644488) (lf 3178869) (lf 8707836071577133973542) (lf 7969714099905612644488)) (node (lf 67624059232307) (lf 8855193843688383250456) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853205) (lf 1117015867118256224) (lf 14832853205) (lf 14832853205)) (node (lf 8255266907) (lf 134155384815696) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 2617434119) (lf 17249050865) (lf 6125057699778824273932) (lf 2617434119)) (node (lf 4362346513) (lf 819747502097350696) (lf 120953259130948) (lf 4362346513)) (node (lf 1769670) (lf 8265006121918684200988) (lf 1769670) (lf 1769670)) (node (lf 134156258156708) (lf 81370236354580) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 10537246853) (lf 3260711) (lf 9002812830075578630164) (lf 10537246853)) (node (lf 11342766245) (lf 1008911880586788928) (lf 11342766245) (lf 11342766245)) (node (lf 63228026183699) (lf 102266258800686) (lf 63228026183699) (lf 63228026183699)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243008891726479364) (lf 3195219) (lf 990882084149559332) (lf 1243008891726479364)) (node (lf 12685041829) (lf 102264245534736) (lf 12685041829) (lf 12685041829)) (node (lf 1549291054346977304) (lf 8855401021365870575662) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905641205973) (lf 118753631862852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698373275) (lf 3506557) (lf 93465468338218) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 954858788715085848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9298167940976811344028) (lf 122606552866852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732019261) (lf 120953259155548) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 90119) (lf 141304224522429) (lf 6125057697579801018376) (lf 90119)) (node (lf 121508719730843) (lf 981891930814890000) (lf 1062947375842721842) (lf 121508719730843)) (node (lf 532543) (lf 1008922874964869144) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 909801897895477256) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92918464454791) (lf 3211529) (lf 846753701128798220) (lf 92918464454791)) (node (lf 1400995) (lf 13087752250) (lf 1098993765584797778) (lf 1400995)) (node (lf 129207314800843) (lf 117659019165736) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 860280998322323492) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140973581) (lf 3506487) (lf 909808495569223700) (lf 1140973581)) (node (lf 7449468967) (lf 1008923975214694486) (lf 7449468967) (lf 7449468967)) (node (lf 8929206034056095482002) (lf 14228602938) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969261) (lf 122606955855914) (lf 8657969261) (lf 8657969261))) (node (node (lf 5838921751) (lf 3408225) (lf 765703200681836582) (lf 5838921751)) (node (lf 11437512784544503480342) (lf 963886878154211344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626072694859) (lf 9150666030031676768320) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781975) (lf 108858631249990) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 974943) (lf 8707664918298619166728) (lf 1335443)) (node (lf 221207) (lf 1008889885857439768) (lf 1062952873400762428) (lf 221207)) (node (lf 581699) (lf 9298275989428408090648) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1004393985764278284) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3277077) (lf 1062926485121990668) (lf 5033271307)) (node (lf 30239724199943) (lf 16107462768) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523106831) (lf 7084387486198430908456) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 1004418176631062564) (lf 15906726091) (lf 15906726091))) (node (node (lf 87970662170764) (lf 3178821) (lf 747687703466000420) (lf 87970662170764)) (node (lf 7583834159) (lf 1135043458626453624) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 123159127523406) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 122608163520572) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330320810210796666888) (lf 3441003) (lf 91266444984358) (lf 10330320810210796666888)) (node (lf 2040001) (lf 954848893110288408) (lf 2040001) (lf 2040001)) (node (lf 1810525) (lf 9150666037728258162766) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 1062972121162809418) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 990866690986868744) (lf 11074084997)) (node (lf 1826967) (lf 963877533110681628) (lf 9003074060844199149628) (lf 1826967)) (node (lf 12027664488512300269574) (lf 113260167282716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852597349) (lf 1099000914021089292) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 765693305077186580) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 1135014320159031342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1135023665605214248) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 1004396186532397094) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 3359055) (lf 846766894463025188) (lf 14161207443)) (node (lf 16308953267) (lf 9297861653864642740240) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 138553095848026) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675405039932162148) (lf 122608834625604) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3959660571) (lf 3309941) (lf 9003074048749571244070) (lf 3959660571)) (node (lf 67623924949019) (lf 100065759117336) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 16980599019) (lf 1062964968028889170) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 17249018081) (lf 7969732107153134878732) (lf 10134560903)) (node (lf 10805813393) (lf 927848736896958504) (lf 134148204068932) (lf 10805813393)) (node (lf 14497136776) (lf 8855364982673246896156) (lf 14497136776) (lf 14497136776)) (node (lf 7047274567) (lf 81370236452884) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 3244331) (lf 846758099175309332) (lf 5301739535)) (node (lf 92919873962120) (lf 963883580894396494) (lf 92919873962120) (lf 92919873962120)) (node (lf 12470512453668770955282) (lf 117659421818926) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16175194319) (lf 1062954526560845862) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3424599) (lf 891802891542118436) (lf 10537312403)) (node (lf 16443138213) (lf 117657408552976) (lf 16443138213) (lf 16443138213)) (node (lf 119311441764505) (lf 8855401025763917086774) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549861) (lf 122610311200836) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 3408255) (lf 1098971775352242218) (lf 33537051025429)) (node (lf 68723570860061) (lf 7084387477402337886232) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 14965932095) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 134153237332072) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 286731) (lf 139104127525053) (lf 738665112659066888) (lf 286731)) (node (lf 121508719763613) (lf 1080971122617221136) (lf 8707836078174203740210) (lf 121508719763613)) (node (lf 1581247) (lf 8265105198911463276568) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 972882532000006152) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3522827) (lf 9002857861673805905932) (lf 92918464454789)) (node (lf 1315106069458231330) (lf 13087801408) (lf 1062970465587101788) (lf 1315106069458231330)) (node (lf 14832722061) (lf 136350717116456) (lf 14832722061) (lf 14832722061)) (node (lf 13282196226605860028456) (lf 860290893927120932) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 18143082815497) (lf 3440955) (lf 8117513229723985657876) (lf 18143082815497)) (node (lf 131403384971431) (lf 1008926176385433690) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 138550948364346) (lf 134705007206611) (lf 134705007206611)) (node (lf 140753663541484) (lf 122607492431922) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159251) (lf 3514795) (lf 8707664934791293583398) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1117009265485086736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1080980472626806862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 2105583) (lf 846751502105542664) (lf 872488965)) (node (lf 516111) (lf 1116976278524944408) (lf 8117477222917199183932) (lf 516111)) (node (lf 1663171) (lf 7084306414808068325404) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 105012756250636) (lf 1990887) (lf 1990887))) (node (node (lf 5033385995) (lf 3408153) (lf 738671707312914452) (lf 5033385995)) (node (lf 88859811120685952419553314) (lf 16643981379) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197523471) (lf 954868685393625128) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250155) (lf 1004423674189283364) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 3293509) (lf 8707610890496253411364) (lf 1543675923)) (node (lf 7583637521) (lf 7084234350616960499728) (lf 7583637521) (lf 7583637521)) (node (lf 65426781003847) (lf 14631469146) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662547) (lf 122608163618876) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893321) (lf 3260781) (lf 9002920926362240368678) (lf 10268893321)) (node (lf 12953395353) (lf 92369177608216) (lf 12953395353) (lf 12953395353)) (node (lf 68725987057693) (lf 1080981572541087830) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114393) (lf 122610042732624) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 738671712145571973) (lf 8658067521) (lf 990866691792273416) (lf 738671712145571973)) (node (lf 1318945) (lf 1116999920441557020) (lf 1098989367538040900) (lf 1318945)) (node (lf 15503843527) (lf 123155772080156) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206980094170578948) (lf 3195173) (lf 765693307493105684) (lf 1206980094170578948)) (node (lf 57727112241189) (lf 981891933365026870) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271053890756686) (lf 8855419032465845207080) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 1004406082137194534) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3490127) (lf 7969840206738331500580) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 7084306408210998558736) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 136355548954736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320661) (lf 5369266239) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 3449251) (lf 846770195413827626) (lf 10537361555)) (node (lf 103916399583387) (lf 14228324376) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 9150593984532266614870) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315707) (lf 990910678095855704) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 12953329817) (lf 1008898686447255592) (lf 1098987168515031110) (lf 12953329817)) (node (lf 50033081278475) (lf 1135023664799907868) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798663) (lf 1004421474092253204) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 3178801) (lf 846758100785922068) (lf 9731956875)) (node (lf 10994736881380117200906) (lf 1080977167783411747) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211795902611) (lf 138550143057966) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 1004400584847409194) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3227993) (lf 990882084149657636) (lf 10537345173)) (node (lf 2007229) (lf 136349106503696) (lf 2007229) (lf 2007229)) (node (lf 15101272277) (lf 9150566947541339553850) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 129755190755396) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 107212852977692) (lf 846774593460338738) (lf 33537050976269)) (node (lf 12953559227) (lf 9150422813661565763608) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 1004379691844468744) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 5460866824533992112136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 8117315064743311228936) (lf 1204357)) (node (lf 121508719730829) (lf 878294296514854936) (lf 1098976173398753330) (lf 121508719730829)) (node (lf 1581121) (lf 8265123213309972791320) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 122604674154504) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3260685) (lf 76972793823244) (lf 92919001391241)) (node (lf 11342749829) (lf 1736899) (lf 11342749829) (lf 11342749829)) (node (lf 14765605004) (lf 8855220874082240544808) (lf 14765605004) (lf 14765605004)) (node (lf 7315742795) (lf 122606552907812) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957257) (lf 3350935) (lf 1098959680724336660) (lf 5435957257)) (node (lf 1071961176664260774) (lf 1080987063388209187) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237781) (lf 119859653066816) (lf 121510599237781) (lf 121510599237781)) (node (lf 17181843694) (lf 972882534818578482) (lf 17181843694) (lf 17181843694))) (node (node (lf 14429905047) (lf 3260771) (lf 846767994779959334) (lf 14429905047)) (node (lf 2039991) (lf 8855419019271705673744) (lf 2039991) (lf 2039991)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122649) (lf 945866978798223434) (lf 70926621122649) (lf 70926621122649)))) (node (node (node (lf 1409392645) (lf 2056431) (lf 9002857859474782650376) (lf 1409392645)) (node (lf 1319055) (lf 1135014318682636312) (lf 1062952873400860732) (lf 1319055)) (node (lf 1459221259480481796) (lf 8264898035527627112476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925315) (lf 76972189941772) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3375389) (lf 9002749779680795328532) (lf 10403029131)) (node (lf 96218610196615) (lf 16912449603) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 8265069178910537269288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408036) (lf 122606553202724) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422740499) (lf 3227975) (lf 765702101975515172) (lf 3422740499)) (node (lf 1369155862459121680) (lf 8855121781696298680336) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 103367511432038939215151126) (lf 16913170556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315731) (lf 103361073111100) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563877013) (lf 3285391) (lf 1062940778772955174) (lf 14563877013)) (node (lf 1116998272919339160) (lf 954855490180153368) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 123709890978005) (lf 1080983771564343386) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615731) (lf 14966128720) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2617319431) (lf 8657969249) (lf 6567707499954620760076) (lf 2617319431)) (node (lf 6509830173) (lf 11274838056) (lf 129749620490308) (lf 6509830173)) (node (lf 15503777927) (lf 954865386053386268) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 846758098034458644) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246859) (lf 3326245) (lf 801722102901522452) (lf 10537246859)) (node (lf 2751766537) (lf 963877535123947578) (lf 2751766537) (lf 2751766537)) (node (lf 1513271053890756624) (lf 9150666016837537234984) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182728842672787832836) (lf 3244369) (lf 909817289648930852) (lf 10182728842672787832836)) (node (lf 1548467) (lf 8855193839290336739344) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 8043645202929371578414) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662549) (lf 115461539381316) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 3219847) (lf 990885382684442666) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 131951596797976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353237) (lf 8855446081551400173658) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1062968272133914712) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3195139) (lf 9002758782482003574796) (lf 1122313)) (node (lf 15101075617) (lf 1116999921246863400) (lf 9003074068540780544074) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 8855446047466539712540) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781959) (lf 81370840555540) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3162419) (lf 972858889278619668) (lf 11745222795)) (node (lf 837765199679471754) (lf 117661971955747) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 14228570166) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 122606955561002) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3391835) (lf 945846088681275428) (lf 10537312389)) (node (lf 12684927125) (lf 9150368766067990708240) (lf 12684927125) (lf 12684927125)) (node (lf 16711950553) (lf 8043708263219759530048) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 134148203995204) (lf 7986798647) (lf 7986798647))) (node (node (lf 85835946946058649289785356) (lf 878294295977984016) (lf 990889780730953778) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 9298023787849274884120) (lf 16980091067) (lf 16980091067)) (node (lf 70925010313297) (lf 1004393985495842824) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792886373586534460) (lf 630578719186059272) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 666607518621007880) (lf 155653)) (node (lf 86322065875085) (lf 878297594512916496) (lf 9002902918560800620594) (lf 86322065875085)) (node (lf 16980091037) (lf 9298086838244058185752) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471083827036192) (lf 74773166587912) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 9740061023700435124228) (lf 3318163) (lf 8707664920497642422284) (lf 9740061023700435124228)) (node (lf 417827) (lf 12214362166) (lf 134148204068944) (lf 417827)) (node (lf 13893197963) (lf 105564391079976) (lf 13893197963) (lf 13893197963)) (node (lf 66527500754985) (lf 1099000914557960212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842263877932630150) (lf 3326259) (lf 8117459186528457113620) (lf 7600842263877932630150)) (node (lf 1433647) (lf 131955623747696) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 138550679928886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695761) (lf 972882534281707562) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 3277149) (lf 1062939679261524004) (lf 1237015)) (node (lf 1499191) (lf 8043708236831480463376) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 8855401031261475225664) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 1004418178912763974) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597575) (lf 1056863) (lf 6936777487219280986120) (lf 1597575)) (node (lf 8117414155484147122316) (lf 878304192119652376) (lf 972880879511175228) (lf 8117414155484147122316)) (node (lf 1153027620231151776) (lf 9298167903037351002136) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 860277698176778252) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3178773) (lf 1062926485121794060) (lf 1138699)) (node (lf 30239724216359) (lf 15033720928) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 8855256902879259574312) (lf 44535523139655) (lf 44535523139655)) (node (lf 109412288176133265261412394) (lf 90166329475108) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 720655664502898824) (lf 3506497) (lf 747687702660694052) (lf 720655664502898824)) (node (lf 3154452497) (lf 1135030264486920288) (lf 3154452497) (lf 3154452497)) (node (lf 1098997070630109332) (lf 14228766798) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679219) (lf 1098976173398679602) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143619751945) (lf 3228009) (lf 909818389160558630) (lf 18143619751945)) (node (lf 16711606441) (lf 85772107743256) (lf 16711606441) (lf 16711606441)) (node (lf 9224371956933029675162) (lf 8855446074954330406990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164312) (lf 990902975072010314) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630814725) (lf 1958111) (lf 74773770567688) (lf 4630814725)) (node (lf 1564827) (lf 878301993364799516) (lf 990895279094595644) (lf 1564827)) (node (lf 47834057990151) (lf 100066027552796) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 122604942589964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3359007) (lf 8707610881700160389140) (lf 11476885643)) (node (lf 8486322024707362447522) (lf 981891932828155950) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 1008922876038610984) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1639378441600868452) (lf 1098968476817285156) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 12013707411) (lf 3244363) (lf 801730900605157412) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 8043483056850111528976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 123159932829786) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867123) (lf 1062972120223285308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 3195253) (lf 990883184466690086) (lf 1269787)) (node (lf 67624059232283) (lf 9150341748868272947224) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053766869) (lf 1135030265627770976) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266875) (lf 972892981051457618) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4764917767) (lf 17249050849) (lf 6936714439023520940044) (lf 4764917767)) (node (lf 6509830161) (lf 878301994170105896) (lf 1062970465587003460) (lf 6509830161)) (node (lf 14497136776) (lf 954876381169827868) (lf 14497136776) (lf 14497136776)) (node (lf 1892455) (lf 122605479165972) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3309863) (lf 846758098370002964) (lf 702640716170477700)) (node (lf 92919941079177) (lf 1080971125838446656) (lf 92919941079177) (lf 92919941079177)) (node (lf 12470512453668972421186) (lf 105564793733166) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 110620845065368920025317422) (lf 105014501376038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1243008891927830532) (lf 3227987) (lf 90166933356580) (lf 1243008891927830532)) (node (lf 12685041813) (lf 105562780467216) (lf 12685041813) (lf 12685041813)) (node (lf 1549304248956297240) (lf 9150666020136072118318) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16712114405) (lf 122610042732612) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 1062942977796210730) (lf 8043618171440365453450)) (node (lf 1548349) (lf 8855220865286147522584) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 122606687084582) (lf 1826911) (lf 1826911)) (node (lf 68727731888189) (lf 122610311299164) (lf 68727731888189) (lf 68727731888189))))) (node (node (node (node (lf 155655) (lf 139104664527069) (lf 6936714436824497684488) (lf 155655)) (node (lf 88521223348365) (lf 1008895936393117712) (lf 1098976173398556722) (lf 88521223348365)) (node (lf 516155) (lf 1080980469002928152) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 1004413776705437704) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9731907719) (lf 3260681) (lf 7969840193544191967244) (lf 9731907719)) (node (lf 1466531) (lf 12885426211) (lf 9003074072938827055186) (lf 1466531)) (node (lf 120410416439435) (lf 119858042454056) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 1004396186398179364) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140973577) (lf 3522871) (lf 990873288056635412) (lf 1140973577)) (node (lf 61026049777679) (lf 1008923977362178134) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237843) (lf 123157785346106) (lf 121510599237843) (lf 121510599237843)) (node (lf 7584194641) (lf 1062972119015325738) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268893331) (lf 3440993) (lf 9002776811174164250662) (lf 10268893331)) (node (lf 12282388647) (lf 981901276663726096) (lf 12282388647) (lf 12282388647)) (node (lf 50033349713947) (lf 963886882314960974) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781943) (lf 122608834904134) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 115457138689183988937637950) (lf 9002812823478508863496) (lf 1597587)) (node (lf 221199) (lf 1008889885857701912) (lf 1098981670956597308) (lf 221199)) (node (lf 614467) (lf 92369446043676) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1004396184787566604) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3293461) (lf 1098955282677825548) (lf 2885804043)) (node (lf 56628540203047) (lf 16107724912) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 8264979106917989695528) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 972882533879054372) (lf 15906726059) (lf 15906726059))) (node (node (lf 87970662170760) (lf 3195205) (lf 7969741127546529169444) (lf 87970662170760)) (node (lf 7583686673) (lf 6198790635077291409424) (lf 7583686673) (lf 7583686673)) (node (lf 48934106587207) (lf 131955220676686) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330573015638421454868) (lf 3178861) (lf 1062940778772856870) (lf 10330573015638421454868)) (node (lf 1384601) (lf 8043483061248158040088) (lf 1384601) (lf 1384601)) (node (lf 68725987057755) (lf 9298239990318203011150) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130777) (lf 1098989367538212938) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 10000375941) (lf 8658067577) (lf 74773770665992) (lf 10000375941)) (node (lf 1564815) (lf 981891931620196380) (lf 108857020432452) (lf 1564815)) (node (lf 12027736546106338197510) (lf 14228357148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258181) (lf 860277698713649172) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3490079) (lf 7453250299084138692628) (lf 1155085)) (node (lf 1384489) (lf 878304194132918326) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 8265105207707556298792) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 860285396503117862) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3408207) (lf 7305757420083579682852) (lf 12013756563)) (node (lf 12550824083) (lf 92368640737296) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 131956428636256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675407238955417700) (lf 111063492804676) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 6107144219) (lf 3252619) (lf 9002812842170206535722) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 102264782405656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 9150566962934502342742) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208302727) (lf 17249018049) (lf 8117306059743079727116) (lf 11208302727)) (node (lf 12953329821) (lf 116561320149032) (lf 1099008059235991620) (lf 12953329821)) (node (lf 1769608) (lf 981901277469032476) (lf 1769608) (lf 1769608)) (node (lf 7047274535) (lf 122605479264276) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723147) (lf 3326251) (lf 7748479269057321205780) (lf 5301723147)) (node (lf 1400875) (lf 981897981551394894) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 123156980039726) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 1062972118746890278) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670547) (lf 3490135) (lf 909817290051633188) (lf 117108525670547)) (node (lf 16443138197) (lf 119856431841296) (lf 16443138197) (lf 16443138197)) (node (lf 15101272279) (lf 954868686601584698) (lf 15101272279) (lf 15101272279)) (node (lf 16980549845) (lf 12818645060) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069845) (lf 3441023) (lf 9003074050948594499626) (lf 51129237069845)) (node (lf 68723839311901) (lf 954865385784950808) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 118760074371160) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 134148204068959) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131228) (lf 8707601867903835865096) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 1116999919636250640) (lf 9002983983354093436978) (lf 103914386137229)) (node (lf 1564859) (lf 8855401009271242670104) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1004421473286946824) (lf 876645) (lf 876645))) (node (node (lf 9731907717) (lf 3178765) (lf 76971183210508) (lf 9731907717)) (node (lf 10773348921001831055364) (lf 13825761358) (lf 1098999263142936668) (lf 10773348921001831055364)) (node (lf 15906463885) (lf 138549740404776) (lf 15906463885) (lf 15906463885)) (node (lf 1925227) (lf 1004406082002976804) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 3506491) (lf 8707836061681529323540) (lf 1140957193)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785941) (lf 113262583201856) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753663541484) (lf 1004411580500721714) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642899) (lf 3539297) (lf 9002812839971183280166) (lf 14429642899)) (node (lf 1581239) (lf 8043744265628499492880) (lf 1581239) (lf 1581239)) (node (lf 104576584825608357357895706) (lf 8043744299713359953998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393833) (lf 1099000917913403462) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1409359877) (lf 2105567) (lf 8117414143935113560072) (lf 1409359877)) (node (lf 86441664369572614215221262) (lf 1116999920173121560) (lf 909830485801779260) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 7600815248872875294748) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 76972189843468) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3424537) (lf 738671708118220820) (lf 5033517067)) (node (lf 88859811084653856798556166) (lf 16644595832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 8855301938875533361192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 90166933315620) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3342661) (lf 9002758795676143108132) (lf 1812111379)) (node (lf 7583834129) (lf 7600743184681767469072) (lf 7583834129) (lf 7583834129)) (node (lf 47834326425623) (lf 15034122336) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 1004418178241675324) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954912905) (lf 3309933) (lf 972868784883367974) (lf 88520954912905)) (node (lf 16711688361) (lf 6420223625954293252120) (lf 16711688361) (lf 16711688361)) (node (lf 1567320846489067610) (lf 1117010369560117334) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249018073) (lf 120952655151184) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 1105927) (lf 8658034801) (lf 1062924286098735112) (lf 1105927)) (node (lf 2214830105) (lf 1135014318951071772) (lf 118753162035268) (lf 2214830105)) (node (lf 13893165191) (lf 131951865233436) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 860280997248581652) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206980094371930116) (lf 3227941) (lf 8707628896098669903892) (lf 1206980094371930116)) (node (lf 2751782921) (lf 1080971125167358006) (lf 2751782921) (lf 2751782921)) (node (lf 1513262256791076880) (lf 8855446054063609479208) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211051) (lf 105014501081126) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 3539279) (lf 846766896878944292) (lf 1220629)) (node (lf 133603213631667) (lf 7600815242275805528080) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 138554572243056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114419) (lf 12818448452) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361547) (lf 3506553) (lf 8707709972986590625834) (lf 10537361547)) (node (lf 138001394393259) (lf 117657945423896) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 118760074444888) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208417415) (lf 9482761497348356702400) (lf 747674509326467084) (lf 11208417415)) (node (lf 15100813465) (lf 1008913530189774888) (lf 972888577166475338) (lf 15100813465)) (node (lf 58829979607051) (lf 8043744272225569259548) (lf 58829979607051) (lf 58829979607051)) (node (lf 6912794663) (lf 990873288056496148) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3211569) (lf 8707709960891962720276) (lf 9731956871)) (node (lf 102816082649227) (lf 1080977171206242382) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 102266795671606) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 1004406082405629994) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 3277145) (lf 90166933454884) (lf 117108525703317)) (node (lf 1351829) (lf 138548129792016) (lf 1351829) (lf 1351829)) (node (lf 123709622493337) (lf 9298140900131284402234) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147479) (lf 129749620613188) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 119859854393379) (lf 8707709977384637136946) (lf 51129237020685)) (node (lf 106115557187741) (lf 7896071238244798824472) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 860268901815189512) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 6051162634893771505672) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 747672311913824264) (lf 1335429)) (node (lf 6936696433977169445004) (lf 10939990040) (lf 9003074055346641010738) (lf 6936696433977169445004)) (node (lf 8657575997) (lf 9150566928849641881624) (lf 8657575997) (lf 8657575997)) (node (lf 942183) (lf 1062972116733624328) (lf 942183) (lf 942183))) (node (node (lf 10268844169) (lf 3293453) (lf 1062926485121695756) (lf 10268844169)) (node (lf 15369314469) (lf 14362632278) (lf 15369314469) (lf 15369314469)) (node (lf 15839346828) (lf 9150368779262130241576) (lf 15839346828) (lf 15839346828)) (node (lf 7315742763) (lf 1004411579561197604) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436088337) (lf 3375425) (lf 9003074038853966594068) (lf 5436088337)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 123158187999296) (lf 134704738771093) (lf 134704738771093)) (node (lf 17181843692) (lf 122607492726834) (lf 17181843692) (lf 17181843692))) (node (node (lf 7896026202252887867526) (lf 3309923) (lf 7969840207837843128358) (lf 7896026202252887867526)) (node (lf 12953510057) (lf 8855446040869469945872) (lf 12953510057) (lf 12953510057)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077785) (lf 1004418179181199434) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2483134469) (lf 2056415) (lf 909801896486141960) (lf 2483134469)) (node (lf 1564833) (lf 878294296783290396) (lf 1098981670956695612) (lf 1564833)) (node (lf 1459221259480481796) (lf 8855193845887406506012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925283) (lf 1004418175020449804) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3391773) (lf 6936723450620822208532) (lf 11476770955)) (node (lf 127005338443943) (lf 16913031292) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 8855364989270316662824) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 1062954526426628132) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422773267) (lf 3260743) (lf 7969759141945038684196) (lf 3422773267)) (node (lf 1369155863667081232) (lf 9297843639466133225488) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 103367511432038939215052822) (lf 123159664394326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315699) (lf 122608163815484) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805780617) (lf 3441009) (lf 1098969576328790054) (lf 10805780617)) (node (lf 1531963) (lf 7895963151853741735960) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1117012568583372890) (lf 15101305051) (lf 15101305051)) (node (lf 8389615723) (lf 129749620613200) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4764803079) (lf 8657969217) (lf 6936642381429482881036) (lf 4764803079)) (node (lf 2214797329) (lf 13087604776) (lf 134148203872324) (lf 2214797329)) (node (lf 127008023109831) (lf 8264979100320919928860) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 846758100181942292) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3162407) (lf 8117369114535909539860) (lf 86321394720901)) (node (lf 7046766629) (lf 981891933633462330) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 9298239969427482083368) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 122606687223846) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182728842672787832836) (lf 3260753) (lf 90165322743844) (lf 10182728842672787832836)) (node (lf 1466533) (lf 9297915697060171284496) (lf 1466533) (lf 1466533)) (node (lf 66526426882073) (lf 9150449847353957941294) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104933028069) (lf 115455096930372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 3375485) (lf 93465468239914) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 136349643374616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 9150593986731289870426) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084845) (lf 1062968266563772504) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 765688907030675468) (lf 13745036271623)) (node (lf 8265006124671490523280) (lf 11678277678) (lf 118754235842640) (lf 8265006124671490523280)) (node (lf 12175328519691862294538) (lf 9298167905236374257692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781927) (lf 122605479460884) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3195187) (lf 990873288056537108) (lf 13892706443)) (node (lf 1053944579064422562) (lf 119860995842138) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 117659958689846) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946281) (lf 1004411579963850794) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 3440987) (lf 972867686445547556) (lf 117108525670533)) (node (lf 16443220133) (lf 7896071233846752313360) (lf 16443220133) (lf 16443220133)) (node (lf 15101272217) (lf 9298086860234290741312) (lf 15101272217) (lf 15101272217)) (node (lf 7986667575) (lf 134155384815684) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 9663963152) (lf 97863514751026) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 954876380901392408) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010280529) (lf 1004396184519131144) (lf 70925010280529) (lf 70925010280529)) (node (lf 139105067245805) (lf 630578721601978376) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 286725) (lf 141304224719069) (lf 8707529810309797806088) (lf 286725)) (node (lf 121506572230805) (lf 927831143100301328) (lf 990889780731052082) (lf 121506572230805)) (node (lf 1135012671898730652) (lf 963886878691082264) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890961569) (lf 122604673859592) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9740061028098481635332) (lf 3326211) (lf 9002812825677532119052) (lf 9740061028098481635332)) (node (lf 1351843) (lf 13087719478) (lf 1099008059235991632) (lf 1351843)) (node (lf 15772377291) (lf 113260972589096) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642341) (lf 860278799299035172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3359031) (lf 909808493958610964) (lf 1187857)) (node (lf 3154468903) (lf 981902377450422358) (lf 3154468903) (lf 3154468903)) (node (lf 8929188018558074372242) (lf 105565599039546) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1004421475568648234) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691192343) (lf 3318163) (lf 1098968476817358884) (lf 3691192343)) (node (lf 11437260579116744491030) (lf 8855364976076177129488) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 67626206978131) (lf 9298122889031309770816) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577880279) (lf 1004421477447696454) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 1007735) (lf 801715505026449416) (lf 1204363)) (node (lf 8117414157133615890572) (lf 864780748853870616) (lf 990895278289092668) (lf 8117414157133615890572)) (node (lf 1597507) (lf 9150666008041444212760) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1004392886252634124) (lf 1892581) (lf 1892581))) (node (node (lf 1812045835) (lf 3195157) (lf 972854492306014220) (lf 1812045835)) (node (lf 30239321546759) (lf 15033172035) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028331806795) (lf 9150404808059149271080) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960235) (lf 122606553006116) (lf 16040960235) (lf 16040960235))) (node (node (lf 720655664502898824) (lf 3522881) (lf 7305658340891777351716) (lf 720655664502898824)) (node (lf 7583686697) (lf 1117024657037197347) (lf 7583686697) (lf 7583686697)) (node (lf 1098999269653364884) (lf 117661569302606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896979) (lf 1099000916571226162) (lf 7986896979) (lf 7986896979))) (node (node (lf 48930482233365) (lf 3309929) (lf 91264834371622) (lf 48930482233365)) (node (lf 1581225) (lf 6862891440528599253016) (lf 1581225) (lf 1581225)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259417176) (lf 111057654505546) (lf 13872528070710259417176) (lf 13872528070710259417176)))) (node (node (node (lf 9463472261) (lf 1958079) (lf 1062924286098440200) (lf 9463472261)) (node (lf 1826971) (lf 878304192388087836) (lf 1062952873401057340) (lf 1826971)) (node (lf 56630687883271) (lf 102265050841116) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876069) (lf 1062972117002059788) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3408159) (lf 9002758786880050085908) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 1008913530592428078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 1080980470076669992) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177963) (lf 1099000915631702052) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161191059) (lf 3260747) (lf 8707664933691781955620) (lf 14161191059)) (node (lf 12550856883) (lf 8264843985735028801552) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 131956025983066) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867109) (lf 1099000917242314812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378259) (lf 3228021) (lf 1062940778773151782) (lf 1946378259)) (node (lf 32439015923739) (lf 9297915701458217795608) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 1117024663211278448) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255135803) (lf 115455701016658) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 738667309266403340) (lf 4765048839)) (node (lf 6510092321) (lf 878304193193394216) (lf 1098999263142838340) (lf 6510092321)) (node (lf 1622152) (lf 7896134290838605381660) (lf 1622152) (lf 1622152)) (node (lf 7449944167) (lf 1004411578487455764) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3162411) (lf 7305757411287486660628) (lf 1171471)) (node (lf 11342766217) (lf 1116998271643877440) (lf 11342766217) (lf 11342766217)) (node (lf 12470404365078690807826) (lf 113261375242286) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175194347) (lf 91266445205542) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3277139) (lf 1062939679261229092) (lf 86321931657363)) (node (lf 16443220147) (lf 113259361976336) (lf 16443220147) (lf 16443220147)) (node (lf 123709622509781) (lf 9298023804341949300790) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712114389) (lf 120959097602116) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 3359103) (lf 8117540263416377835562) (lf 1286173)) (node (lf 35738222026781) (lf 954863186761662488) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 122608163479612) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 129749620686943) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 286727) (lf 139104664527037) (lf 738665111048454152) (lf 286727)) (node (lf 121506840682645) (lf 1008913528579162128) (lf 8707809056576439468082) (lf 121506840682645)) (node (lf 516151) (lf 1117009266021957656) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 122604673957896) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10268778631) (lf 3293449) (lf 846753702739410956) (lf 10268778631)) (node (lf 1351717) (lf 12886237248) (lf 990910672257384536) (lf 1351717)) (node (lf 8634058124478159274122) (lf 123156577386536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282160193960349040680) (lf 860285396368900132) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898505) (lf 3359035) (lf 81370840432660) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 1135024766928781398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771155) (lf 131953878499386) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161873) (lf 1099000916034355242) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268893319) (lf 3473761) (lf 801731997700866086) (lf 10268893319)) (node (lf 12282290327) (lf 1008922874427998224) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694811) (lf 981901280824475726) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577650871) (lf 1062958370959122502) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7158066364012550996100) (lf 2105595) (lf 846751501300236296) (lf 7158066364012550996100)) (node (lf 188431) (lf 1008913529116033048) (lf 891816087292264508) (lf 188431)) (node (lf 680003) (lf 6715371533333206204444) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1004400582834143244) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3326229) (lf 9003074034455920082956) (lf 5033287691)) (node (lf 56628003266567) (lf 16643981347) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 8855274917277769089064) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1004421475165995044) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662154376) (lf 3227973) (lf 8117315080136474017828) (lf 87970662154376)) (node (lf 4362412049) (lf 83572547584016) (lf 4362412049) (lf 4362412049)) (node (lf 65426915254355) (lf 136353267253326) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896691) (lf 1004413780195098684) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573015638421454856) (lf 3195245) (lf 1098969576328691750) (lf 10330573015638421454856)) (node (lf 2039977) (lf 8264843990133075312664) (lf 2039977) (lf 2039977)) (node (lf 53332555816989) (lf 981902380738756694) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283609) (lf 1099000918181838922) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 11074117765) (lf 8658067569) (lf 1062924286098538504) (lf 11074117765)) (node (lf 1826959) (lf 1008913529384468508) (lf 111056043720772) (lf 1826959)) (node (lf 12027736550504384708614) (lf 117658213859356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1004392886789505044) (lf 7047258149) (lf 7047258149))) (node (node (lf 1206973497100812292) (lf 3522847) (lf 765693305882492948) (lf 1206973497100812292)) (node (lf 2751782949) (lf 864791194952532022) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 8855401018067335692328) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 1004400584578973734) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 3440975) (lf 7453331372673524531236) (lf 14161240211)) (node (lf 16308986035) (lf 6420223621556246741008) (lf 16308986035) (lf 16308986035)) (node (lf 8191327264458147414166) (lf 136354475212896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675407239156768868) (lf 111057050353732) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3959644171) (lf 3375481) (lf 846770192997908522) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 105563317338136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305045) (lf 9298140915524447191126) (lf 15101305045) (lf 15101305045)) (node (lf 16980598971) (lf 1098993765584724050) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 17248952545) (lf 738667311682322444) (lf 13355786375)) (node (lf 15100813469) (lf 963877533915988008) (lf 1062958370958999622) (lf 15100813469)) (node (lf 1663051) (lf 1008922875233304604) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1004418175557320724) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301723143) (lf 3359023) (lf 7969840197942238478356) (lf 5301723143)) (node (lf 10994736881380318601250) (lf 1008919577168183374) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953392339) (lf 131953073193006) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1098983323579875366) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 3539287) (lf 909817291662245924) (lf 14295408787)) (node (lf 1548453) (lf 123154966773776) (lf 1548453) (lf 1548453)) (node (lf 16711885015) (lf 8265006138411358617658) (lf 16711885015) (lf 16711885015)) (node (lf 16443547861) (lf 6980100164) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477269) (lf 3506559) (lf 846774591044419634) (lf 33537319477269)) (node (lf 1423205656064114716) (lf 7896044216647034552344) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843423) (lf 14966128703) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 134155384815720) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131196) (lf 6936723444023752441864) (lf 1106053)) (node (lf 121506572181645) (lf 1135014318145765392) (lf 8707854092572713254962) (lf 121506572181645)) (node (lf 1564855) (lf 9150548914451132366872) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1004423672310235144) (lf 942181) (lf 942181))) (node (node (lf 10268778629) (lf 3195149) (lf 972854491232108556) (lf 10268778629)) (node (lf 10773348921001831055364) (lf 13826023502) (lf 9003074078436385194076) (lf 10773348921001831055364)) (node (lf 15906611341) (lf 7084333443002902364200) (lf 15906611341) (lf 15906611341)) (node (lf 7449976939) (lf 105014366863396) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3522875) (lf 990873288862040084) (lf 44531361882121)) (node (lf 131403384938639) (lf 1117012567442522202) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 14228652096) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175186156) (lf 122607492530226) (lf 16175186156) (lf 16175186156))) (node (node (lf 12282159239) (lf 3162467) (lf 846767993974652966) (lf 12282159239)) (node (lf 1499305) (lf 8855401004873196158992) (lf 1499305) (lf 1499305)) (node (lf 121510733439179) (lf 8265105228598277226574) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393817) (lf 111057050402890) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2483101701) (lf 2105535) (lf 846751503716155400) (lf 2483101701)) (node (lf 1319067) (lf 1134990677302861848) (lf 972880879511273532) (lf 1319067)) (node (lf 178127595151426) (lf 954855490448588828) (lf 178127595151426) (lf 178127595151426)) (node (lf 1892515) (lf 122604942295052) (lf 1892515) (lf 1892515))) (node (node (lf 80396297311661228071944203) (lf 3490073) (lf 8117306064141126238228) (lf 80396297311661228071944203)) (node (lf 88859811120682653817520134) (lf 16912449571) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 9298023796645367906344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 105014367158308) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3162439) (lf 6936741473815424745508) (lf 3422724115)) (node (lf 1369129474180055056) (lf 954846693550129168) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 103367511432038939215151174) (lf 16107864176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 972882535489667132) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876937) (lf 3342701) (lf 990883183661285414) (lf 10268876937)) (node (lf 16711688345) (lf 6715371531134182948888) (lf 16711688345) (lf 16711688345)) (node (lf 1567305453124927516) (lf 1135024768069632086) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153058410315284696) (lf 122610311200848) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1006706695) (lf 8658034785) (lf 1098953083654569992) (lf 1006706695)) (node (lf 2214830097) (lf 11274616867) (lf 120952453726276) (lf 2214830097)) (node (lf 15503909063) (lf 136349911810076) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3260709) (lf 6936777493816350752788) (lf 86321394720907)) (node (lf 7046766631) (lf 1135014320695902262) (lf 7046766631) (lf 7046766631)) (node (lf 1513271052884099088) (lf 9150593959243499175976) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211047) (lf 122606687125542) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944596496403) (lf 3178833) (lf 8707709969688055742500) (lf 15944596496403)) (node (lf 133603213598867) (lf 7895963147455695224848) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 138555109113976) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 6375997508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550643867) (lf 3539321) (lf 909820588183814186) (lf 12550643867)) (node (lf 138001260109995) (lf 119856968712216) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304989) (lf 9150666042126304673878) (lf 15101304989) (lf 15101304989)) (node (lf 16846119099) (lf 118754235899992) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 7969741114352389636108) (lf 13355901063)) (node (lf 12953329809) (lf 1080956280485314600) (lf 1062960569982451786) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 8265105201110486532124) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911047) (lf 1004423673115541524) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3244337) (lf 909808493555908628) (lf 11745239183)) (node (lf 129205167055019) (lf 1080977173353726030) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 105565330604086) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 105014769516586) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108257235077) (lf 3293529) (lf 1062939679261327396) (lf 117108257235077)) (node (lf 2007205) (lf 7895990169053459496976) (lf 2007205) (lf 2007205)) (node (lf 16711885013) (lf 9298167921729048674362) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 129757338239044) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 123158389325859) (lf 9002857882564526833714) (lf 51131384569877)) (node (lf 139101174472891) (lf 8265006119719660945432) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 1004384089891045384) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 6124949611188743929864) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597573) (lf 9445872510601273245884) (lf 6936741458422261956616) (lf 1597573)) (node (lf 8117288054694580748428) (lf 13087473688) (lf 891816085010546748) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 9298140881439586730008) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1098953083654496264) (lf 942187) (lf 942187))) (node (node (lf 11342585993) (lf 3326221) (lf 1098955282677530636) (lf 11342585993)) (node (lf 15369281669) (lf 14362894422) (lf 15369281669) (lf 15369281669)) (node (lf 129757137682572) (lf 954863187835404328) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449960523) (lf 909832139095752740) (lf 7449960523) (lf 7449960523))) (node (node (lf 82209907356971112272592904) (lf 3408193) (lf 6272640672762163413028) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 1080987068958376032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 131954281152576) (lf 134705007206549) (lf 134705007206549)) (node (lf 1990771) (lf 1062947375842844722) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3342691) (lf 846767996390572070) (lf 1253401)) (node (lf 12953510041) (lf 9150593946049359642640) (lf 12953510041) (lf 12953510041)) (node (lf 120410684874907) (lf 8265123242996786741326) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943320) (lf 972888583004946506) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630618117) (lf 2056383) (lf 74772159954952) (lf 4630618117)) (node (lf 1826977) (lf 10940022812) (lf 8117513251714218213436) (lf 1826977)) (node (lf 1459221259480481796) (lf 9150341751067296202780) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990851) (lf 972882532268441612) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3440925) (lf 747678906567671828) (lf 13624254603)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 9150512894450206359592) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844329750628) (lf 1062939679261450276) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5570453523) (lf 3293511) (lf 765702103586127908) (lf 5570453523)) (node (lf 1466419) (lf 6198808649475800924176) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 131955757547606) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 1062952873400721468) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563942553) (lf 3457393) (lf 8117540261217354580006) (lf 14563942553)) (node (lf 33539064487979) (lf 8043537104443686584344) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 1135026967092887642) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 129757338239056) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2617368583) (lf 8657838145) (lf 666609716033650700) (lf 2617368583)) (node (lf 4362346521) (lf 783718705078321192) (lf 1098993765584617540) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 9297996768450533867548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 1004406080929234964) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940485) (lf 3211559) (lf 801722104512135188) (lf 9731940485)) (node (lf 57727112224777) (lf 1116999922454822970) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 9298275998224501112872) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449960495) (lf 1004418176765280294) (lf 7449960495) (lf 7449960495))) (node (node (lf 1243008891927830546) (lf 3293521) (lf 945846087204765732) (lf 1243008891927830546)) (node (lf 1466517) (lf 95667175669776) (lf 1466517) (lf 1466517)) (node (lf 66526963769369) (lf 9298023799943902789678) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104933028053) (lf 122609640030276) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627467) (lf 3391869) (lf 1062942977796112426) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 138548666662936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 9150666044325327929434) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732084829) (lf 1062972122102333528) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 6936777489418304241676) (lf 13745036271621)) (node (lf 303139) (lf 13087653934) (lf 1062968266563715152) (lf 303139)) (node (lf 99740291233317385788735498) (lf 95668786282536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3227955) (lf 81370840334356) (lf 11745222791)) (node (lf 1053937981793255562) (lf 123159530176547) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 123157516910646) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946257) (lf 1004413778987139114) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295474325) (lf 3490139) (lf 8707836070477622345764) (lf 14295474325)) (node (lf 16443220117) (lf 8855301925681393827856) (lf 16443220117) (lf 16443220117)) (node (lf 16711884953) (lf 981901279884951616) (lf 16711884953) (lf 16711884953)) (node (lf 16712130803) (lf 909835982755938374) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 1062947375842623538) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 7896134288639582126104) (lf 12953559197) (lf 12953559197)) (node (lf 106389051217826615441096736) (lf 1004400582565707784) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139105067180253) (lf 8707493781512778776584) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p38800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10541f143dd882a0f721edc41507b50b2614482c8858b0a2416242cb85120b2a180c28b0601142e21a850a8a0b10d428242c385120b0a2aac5f30aa9154e2f985528aa317cc2a84b8f882a2e3a1acc28d06b10c0e145830288bf10c422f4509886a14222a6c5f30a99153e2f9854e8c1b17bc30653e18dd62e4a2d4c5f10b5116962f885a48b4717c42d145a78be2169a305c5ef0c1518262f786088c1f17bc30753b588624ed29cbc65f26794e1e21a9386a6ef0a2c9bb46438c864e5a201c26d08054ba62f992e8a7bf1bb438d53dd825a01c416353db808e028a9ecc1ad27af263445ac9d311690c7616182c90cf20c72463c8c704694f56021843ca7a7058c9e8d36708794f3e09c93a0a79b242c4b6c99312d924264e98908a5934b241a153cba7821d2a9e4c0f7278f09c409653c58e964f0e21e93c19266272a9dfc13727414ef61368424a77709cc21253b9915a272a9dbc849062e09429dac0790cfe117a9d9c0ff01f600ba21ec42908794ec62f3885f0c014ebe20c80f725ad4eb6143804b2712189c15048c39252230a9d5cb4d066a32429d4c7cf07b918162f38604a74f1ba43738644a74b26344e8c9d313a14e8e036804901454e86214804302c24d9c21e539fa732315a9cec5f30f16115c2a9539b88661ad432253999a420f9c68853978c6a009416443df882a0f7a9cac04b00da028a476c91b11d94e4e0a38508a723007c01280a2a71f4e149c4538d8046028a9c5c5f30bde16029c4c06d05914e1e2f885f30a054e1633e867910910d0e14283429abb0cb46ae4507886a051c28353838f9e0f7a9c0c4350a0d4dfe335805d0d22021c9bec9a7111f261c44743e1882a0f829bdc4150f9e0f829bcc1d704454dde35a80c906010c7e20c831ea6eb1934348537386364dc637a86f10c8918464378610a6df193421e536d8322154221dc03f0875239e14180b505e510fe329869d08520a0c054803f05e6239c21f4933930e24ca456c98711594dae21481f525de4da698f9367926a22be48d88aea6cb18a431587d8a55319fc954536390e6183a9b0c87304f610929afc0f70255100e201935d90ce10929adc853083d4d6613b8424a6af10a421dc65308754b0632892c0a6ab195434e828301520a6417892c711a14d4e21885f50be6117a9a8c27926654d3e439934aa69b06a40b048fb816a0bc2097c9d911f504a6097823b02514d2e2f7827b0c214d260a8850a8713103c1c45347807210ec0419345911624b29a1c03908754d0621880730206117a996c4310bea4cb476e533f871a4aa299ec04f05414cee2f98199005e074c12848ef93d223ba99cc98b117b278445e53378abe4b523e5c7cb0f92191299ac277266703dc09642a1850e0a82163c289058d4aa614492a8a66309dc097532f839a1652969c5f502064b4a262c431063e1314996c07908bd4cae3e884f50b494ca6492899193262642993c27702594c960268141005d4c8e2f785d30c194c862f884150fae2122113c5770f6d08961128237044d4c2e312930b0d854c7e09b8162852f193c14b531d8cea019c227531b91a6222e4ed888aa6331bb438c531789ba148298ac9b111a94c4e30f874ca62309fc16f8296a61f25a44f488b0a61b1fac361530b935a27644cb53098fd61d3214cc27f007a0a62983c705260b1a6c35f530384fe0a62980c69d0d7d4bfe3f686c0a5fb10ec36192fb925e26c64e689b0a5f3084409180e4a5ef1fb43a652f38e0e1a3a473d2f311cd4bd616e8294910322044e4874c92832504979c9d912554bc638386be836b25044ec88d0836306d40d88250a5df195c021843ea5db04e40b152eb8cb20a62974c78f03361542973c25b046a180446289e913114b960b192e391ae22ae4dd88aaa5c307d406a52df83121dd40d787a725bb22dc4c989d4a5b71bac38c52d98d5a19140148300a5af1bb418f52d5881e061c3bb838b0f4e241c4f489ce90ff1f342d2481f817a039238ec5ef0c211b16317862d040a083440f46c18d8a185436047178e2e20cc38e487d8d361b0a0a1c7070c921fb419d88f511ee21f443f89af134a1af430d868e8283050c0a08250a59323ec4ec89c291bb4b2446e52d38dee1312967c4190639207e128818f00ea050495592ce903b2074417881ea5a301dc01752cf83320672966c5f5098924fe4c3893ea56f4adc473493793b2250243cc879126d4b2e00380010cda0ad295cc007000a4ae2964c9d913414b1e4ec88e6a58b24e44a152c3800e000c34e82f0a5831fb436152bf8322094295ec69d0d36475a4b3c88112cd00260048001257719ac22649a390fa268a95cc3bf0e4a0d12480c881120124e643e893891fb25144e6896491bf237c4ed88fca56f27644d652b593b6237a4a4c65f24d10c6620c8318910b22144a448e991be276c47452b390aa1e8a859d0b306e2452a958c9d911b94abe47f88eb939a23aa956c66d0d21228e4e088a2833306540cc802ea557065c0c9802e831f063c0c6802e884b104c21252a980f20b225c9c5f1090213125c7c3f504da1092049c90f13d22772045c08b012600ba5c5cb93171e15645c552a78472090411152a58476090c111429584fe0a52951c837105e075c1ef52a18e1a1c3c923529f8e1a1c3c90c529d80e201d41284b7b86560cd45bd4439885210e294dc267083d) (ReplayFast.packedGroup 6 0xbec35a9432a953039c44354a792d62632a52c45108c54066826900f05a64062a51d3770931528624b860ea93f25ec4c5549da88210f2a4dc07b08cd526611d8424a92f25a44c48604a92b0afc1a9802ea92721c49ac549181ae4cee06e933aa8db072ca36548f83a60754017546d87d651b2a46c187035d4d7613b935ca91707641115489913e26daa43c78710911ce639c8848a90b09b4a41c87108495206348947f9346234aa3ec725119d51ee419831ea8f32494a3bc9910c0951d601f80d2a8e7072c1f38200a8e316cc4288602a777219c9dd546f839651b63e083cea8d721bc30754698d5a0bf295fc5f3257d519e43793e2a8cb21c438d54638ff251864dc891ea8bf05c40b3802ea8bb266ca2dc96b0a795166070942a8bb321942ec54578bae09bc4f4545583b2504aa29c60527ae06ba0bec0e302fa087aa28c9a3135d513e43285d527ed513618c831f0de20c02a25c6cd0e2d50462ea88652821512632d9447808a511621b9443852a510646d8934a7eb107c9fa81aea87f03c425c543d8fae16a2a1dc09f26694c263be86e1831614f21e6c7c1039610342d9885104b6179c4c4898b121e22f44dc83cf079a07fc10087f90fee4c24054869d0e4a04dc35f89ad258e04bc46782f106861dec3708998a873026c1388124a86f04bc46783430ef61b5c4cc543581ea04b2a19c1e30b4d231e45e88c6a863123c24e542f8ff250b646189e4a857027c094542981f204b2a13c7c7079d509604e93c6a847114c322542180da0b1a96dc6eb01f24b6c095849525994fae9f58602a83f06240d745d984de1764307541d83b2169aa0dc6d9096d50661218126a82f07342d887bf0b295056230812ca82712042d3531585324c54361541184f6183aa07c0e102554f8e13793e2a81b078c3eb85a6a817114426388410aa5502645c8980a80f03e4095540581ee4b3aa01c6cf0ed22052a00d33904014ffe0e68200a7fb03dc9f953fba652180a9fcc021060125fe42f897ea7ef09e430748b3917a22ca9fac8b712494fce37692cea7e31bdc96753ef92ce24c29f6c7bf0b254fae3fc93e99372262a9f3c5730e394f96070821ea7c7175c30753b79266232a476c8ed119901ae034806b04a14e3e11a899ca6e71bac263536f8042028a9b5c65727894d8e2288552a6b71efc4ec534d90a24d1e2d98600a6872644300532f80864f12996c6ed06354c7e45a81aea61b033409453098fee19443fc44c58832131297ec419276d4b9e2f392e6a5f310a497e46c5809a1b1218ec28906394bae20c9372a5c30a249c752df88524d1a96cc55d25bd4aee01a934ca53700ec97049f185164b624f7c651261127b6328930c93d700e49b749e98bde4d8a4f3c40b26b527862f9932c93bf10a49a149db80864daa47dc6a311f527662f4932e93a710ac95d49cd80824baa4e4c65926050a5e13f82969383011c97c49bf80864c7a4c9c781044d261e32792f4852309fc14842ef85060bba179c28305e50bc614182f088ff10b423f46038bce180a224c42b0891113e215844e8717103c1c542b785020ada159c28105650ad614082b488f710b423d4387881e0e1a187c411061d0a4e13f8292868b0a141a2497f88164a6a20fc40b083d24a60218438886f10a421b44e9885e13a2225c42b08951136215844c89cb10bc27244ed885e13b2273c42f09cd16562f48594896f17b425b48c59252231205bc929016d249e4948926922f24a448b490d92522432478c92911e122e649488b8846b264c11a48c1932623024a9c99312a5246e4c9897e916f264c45b40159236005247cc91b11f1236e48d88da913f246c44f489192362242482c91b1209220e4c3888292ef261c4bb495f930e257a44ec987113926ee4e089be92a327044a8496b93a625aa4dcc9e113bd25ee4f0897a92232784488499993d22662443c9e9110d25e64f4897892d327a44b4494b93d2252a487c9e9121d241e4f48906935726ec4e44985937626124bac9bb12e9260e4e6898292b727344ad4945939a251248cc9cd123123de4e688f69133273444c46e593b61b924b8c9db12e125664ed895891eb276c47a48cf93b2233a43bc9d910ed25864ec8960905b27c4416499f93d620b24cec9ef1059266e4f6882c9333279c41646e593721b92352c9ab0d4918964cd8624932f266431248cf932e1892466c99f0c49232e4ce8624846b233411a48c9919608d2462c8cf0469224e4648234910f231411a40b7912602da00ac8870029220e441801490f721ec00a487790ee00521e6c40d07990f3e20683ce8b2717a42c945378bd614da29dc5eb0a7514e62f585388a7b17ac29e44bb8bda12ea25ac5ed096912e62f684b888f310b423c447d885a11f223bc42d08ed13ae21784ea8c03179c30045ff8bce17fa9d8c26727614eb617293aca75310549d4487f8be221fa308c5ef0c214e561729394a7130a249c4536d8be64db29cdc28b27354e0e20a9382a72710d49c9533f8cfe4cfa473c6a311cd4d7e13b935ea6931cfc9a452ef88524bba14cc65505314c8e1379322a63b10ac98e532b8be24caa96bc41925ad0c6e20c831a8643106419044c98bea132217dc28b05f50bfe14582fe85fb0a2c17e45a18be21682247c433091d130e2fa84c2898317d426044c78bea131a1c9c4170725140e21a850287c7)) (q (ReplayFast.packedGroup 6 0x3d52a04d409035d57de0228e2905a6563a7aace2905a60a4c46989a31c5219b41698f54abeb0c1c77b55f3882a106435695cc93db1a744f655f18e0a1a3aaf6c66b2b9d4df6042937d0d1d3d567aa95cf8e1e1a3a14bc2df052d38a6af695cf1c5157be335868ea8a31a3ca2886be970f1c6c095870f02322e1a962d2c508f52f86196833517c157b671495b108cd57ae3c983baabd304e40b055c9826e04e47478ee51d513d3605480ab1dee57247a65345807210f49a28084abcf067c9d055e5927e232aaf1c881127957861df8d06abbf577c327864d1d2d577e7b6865b1d6d57764848892abb731fc1948c84abb307dc0b155d7882a105c0a28358abab4b740d655d38cba20343b855d180ba021aae7c2e72af9573605e8302ab9702a406755c9882a1064ae3c6b501920c0aae2c96d1339570e01b8296ab8351fc34755bf8d3a233aadec6a308f551dea3b890aab77157c6e455b38c9656caadcc64f2903520414b55b78ab637729bfc64b0f3a4dfaadac5ed01e208d2971c13725c556ce39295a0ab63105c20c95af8cfe01e41654ed5842a2062714ce291da93a1e08c80ce9c5338a4ad48e86ab5b234446c88d5126e22744d8847b019e133c35f55a98cb656a2ad5c64f2b530114acf55a78cd61122ad2c7050d7d568e10d8406ab431e743a5559fa93a4c0aacec1e70fb6101aacdc3eb1a0d566648588b703593bbe46c889d01a53bae39987709dcb105420b8ed182a21cfc1ac4ecd852222640674ec98006001417992af0689394620a84192b1538a61b7837706ba0dd47688eef1d9a39447728e291daa07cc3928137085226fc45288ab025e24c41a2843b077e3bacacb8ec89dcb0d74766836f1da20ddc20a824d047a1064209959905d23b94acb8ec9077e338c6838329025a2d8aacbc415083251a2772cee51dde3b4441f8847106e565aaccc3771dde0dbc768883f108e20dc9cb8ee52b2f1c5477588170e0e56563f68d54ab27192497855918152034a44cc89911a9563ea4e8296ab1b24cc21e558b817a0beaac4c1f502c51a3646989a311aa26c432787070d194b8e0b092e3052d1a3635f861b0d19561e335805d089d5616020816125c60a52283c53f0a0d560e396813f09d15606392874aa79b4f3429e557f8e664e4aabec41708320b0e03682c2aa8f1574aa3557b881a1f044cc5579920e2472abbc28b05120c6aabac4ff0aa91cf643487148e731cf439c55738f821fe2ab8c041052155be43793f6aadb1d5c3b49370aad709e4308556984764b32ab3c1910385539e13280eb29ce1812ab2c0e104d6088aab1c0872ac34c6c14a555f80b600e4043934508714b46128814b25a155763ba818904c206b445889690a7a556e2208466aab3078c3eb85a4a9bf2144a6f555781e603d4017555584f627a2aa9c78d0725554642885ad0c05553e13c871caa9b1df4aa5c18b07152e3e18f944d10662e3aa8bc3eb1a1d190e07b86432a2e4cd2aa4c5b30401551e0c487750a7554fe3e0840d109e30ec6518cbb28de1ddc48885ed2a7d551619f87430705550e2d98ccaaa8316cca17553f8db2267aa17c3eb285d54f630295352a7724344ca4643872a50ec9af80bd051603dc13b953b084a20bc419831f0c864cd4023806d271200bc318830103b60d341ef553ba8764d7c05e80f707e65134180863127124cd2992c0bd05164c92a9cc5b11b89500612d81cd0b5e500430055379a0254d60c38777071554ce2ae8db0a9fb072c1f587c129f952fe3df94beaa6318cc9c4552faa5a352c2d78c58aa5b16b42d98c50aa57066c2aa545384c2514aa94c5ad17614fae3df93eaaa4f09840d755258eea1e8aa91c187031233f2a90c1872a31547e0e9821c8297053c0a58250aa3b30ac2ac8c18aa370624a8cc85704c2157ca295517a59e0c6437a83a7072a4e22a8ac40126b9544e0eb83f90439544620a81d704a1543e0eb83e0aa1b121c2d3550b905e1c6a0bac57902ea070a6d5c34d27052e7e070812897132e246f08ba1099a36aa5c4cb8909a2133c6d34b89973e132c5c455098dee040c263550781c605ec11254d583165352a82c0bd2a01540e04f812caa031ab417f54ff85fe030405e812aa9fb243c1e754fb8bc2206aa19c1d72705508ea6881e328660f82a09c5db0f9a1204a0994030b42126412184f50d92508c261417782d205dc01754f9808e0392a7bc4ef0aa10ade02d82b6a9b31bdca6c54f5863209241c954f38d660c02a78c7bf0ff153be0d794ed916e242aa75c31905ea4aaaa74c3532765539e25b94e592a2263a0b6c1d302da087aa71c19b0aa553861998c92a9bf18049f487f6a9bb243441653eb90a24faaa6dd3b3063d168e21a84330b455366081831ea9af075c11054d58efa0e22a69d2d326ee4fc2a68c48903c2169aa2dc5cf0ae6182a98fc481299907ee45981fa929f1df4a2d894e917f4c7c45f54cf83ba0942a66c82f1066169ca65c243259935ce3e087bf1ae550b6a168200a99321cc9f3542f83961f04a178200918f231c0ff54c78c9a10f2a62c04d103d530e02680e4a98306449b154bf839a164aa5ec2430b4d52ee27792e8a7e3040c9f854b9819e227c49a54b7926a10f2a5ac9a3125951ae137946aa9670124035802ea96306dc02494af80d6028aa56d3e90c0152ae121812ca8271f34a09543385fe) (q (ReplayFast.packedGroup 6 0x17c4b298bad02fe0dc479e87ef182157ae7f78fe50bde17c4b298bad03ce08fc123815504420d6c1b783ff1e3a3aec09b8725008219640ad88a5115622b409788d713960d0c14a874b070a0b34af5565b8be617c4b1856598ab23072b2ac2d12abd594e7f2883d106a08fc12396552cb220641bc82212ca559663ed835b101e0dc41b78f1d1fde39f475d81370e4a1964020965782c24ee69dc874cacab20f441a881b06e620525d6cbad2caa306c2d98c1eacab16bc2d88c24aca717bc2f8876d1812302c2d78baaaca314b47c6564f9f923fbc09c964d8cae4e82b25c51f0a2639f47e480432c9304e4b23c9292b3b567449a5645826e3c72b21d6310a4d59061c08ebaab1b00fcac6563f82e6178ab1ec6cd0e2958ee4b8892c97ff58e45ff52dfac6e3f225ffc5ef0be634f45ff963b1f7617d42f98d99049e08fc26692df02562e5ab1dcbff1f764b7c12785f3047e17d426584d11706027409352df9f7617cc2fa963b1fca125c2498fe91ee23ea4329963d099613445c1809d25be119ab1ec5f30bea366426684a5172e3e3404e92dfa76a386c774805b25bd58ee2f985f91fb258ec2bc8db2ac7717cc2fa84cb0af23632b1cc845106a1c6a5ffc845106a1c6c2fa85f317fe17bc6098c1509963eeab1ac1470a1558be37d86d0ac5b56344d34e318be617c4b1a4e2f9c8a58b4718864d2c5e01147178e26ac5f58bc72256378e664e1ab17d62f2c5a38c43268e2f288a389ab17d62d1c621934717962eac6b051c2825633915e058a717c37506ee0d747118e4b1c5e3d6e0218725026e10f44958935126204bc4578f5aac6310d49a4562dac5a0dbcb17c2dd1c4d58b6b16864d087a24d446d836f2c5d3a7e3478e9f010958be14a8e269c7338e49da8e2aac5b01140218e2706f6388a3fdc8510ff558ae63985ad18d958a63eb81e307c12fae1f683eb17d5589e34d86532bfd589639587c1068954a61fd9382975b2eb4a948baeac4752d4347562185c24bcaa0cc2372831587e32595a0ac3b0ef4180561b80ce0ad2ad6c0ab0d3656b244dc1631156226ab0cc3250529585e3ce8560ac2b07cc97656138f9a1682b08c79d0d15583e0cf8580ac1b045c06a560b8156033ab04c1d90b515816336805b056957d605595f4ac0319ac02e844cabeb1a6c23d55f3a5ee07cc4e588ad25d9577e1c682c8856f19b415b52b5a56a21eaacec8af02c154ae3b58816a55b031c06483e09ecf1e3ca954f6188be01bc23648df827e0d1446f930291c30ad419d88f711c13d6e4d58e61868a26fc719c3eb0e990aceb0282b291d72164177c41f1aea1e8a159d60911fa0d947888e331cc20acc09b8e2906e63de439282cf2b390ace7888e291cc20acc09b80411e523d6cb0086150c2e19547b995f31dee0efcab88345054a23fc47582ee9eb73ca47888e61026e010446888d911a6258445689a302c605840fb819f1ece57d41c182cd026e38a428985191eb63d8439684e90aba577c9568f6cabeb105c20983bb0ece0e0a159ce29059e010409b8e292bea0acab04d6052c113d5632c8725052a0d0c46fc12f11a10ace7aa88d1052a185c309834311be0aca7aad2b1025e3d52aface512be958267199609083233a2b04ce512baf575c77b559d80821964ace8294ac0b3aa447e5603910e2472acec4150826236446b88ad1356058cace874c9fd704fc7f555f98cb6573602293029fd71cb42754ec3ab6a267275ece29077e1a7418382ee9d6300441a24ea9808a196cb014e9f865a0ad2749c65b1d1f011421e4e258d3a1b0a6bac92713ad23f61b28e971c4a3fac47e4c5f9aea35dc2d78c5e9d174dd4726c9a718b724cc21b48fd9d1e3a2c7268c5b11f935b64d589b298b70de476187250cae3a4c1df8e9f000a04fc75493c3082a104c3f78eb1042e145462d83ed1ad93a7e1df8725068a23fc09788eb13861d343f68ebd11ce125474f4e8b9d263a3c0aa83832b9a079c021813702c62294455812f1262394474583bf068a185c21e4905868a241446655d7860e38a2ae6ce931ca23a2c1df84150826342c6238d070eda0fb46894feb86ca3a5c747841508260dc41b98e4d1d8604dc02187251fd6272c456816303ce57342034feb8cae010c20a84130e9a1f6c7f58406ab9b3b0c392865700861f6c9e1d3c30e99017e14080ad00be0052ae4c6390ee13d56159861d06850d967aa835d06ca0d847614feb83ce4f4a1b2cf5506ba38941b288fd9ca23a2a1b2cf5506ba3a5c7f58e2506ca575c7268415082e0d640988ee51d521c8cb0288fd1d7a4bdc1ad8e9286cb3b9475487230c72573474583651d7a572447ec497092a3ac474f80b50d46161427588fd08f95726ae4835f1c99568e18382f086cb18e4ae68e8b0d3a3b9475487232b4639341b28e930fda1d344e389b12581568e7728ea90e4657e44e5874d0fb6105420987ed0fd63a4cad18eb0ac0f57e44da86c2ac0b57e44e555fba5620ad2afbc8ab12624bba7f5cf551fd6195c1ae8e969fd73d547f595f706ba3b0aafbc64d06d63ada7f5ce9706d63de27aac28f2bbe57dc1af8f551c5239e47f582cf008a57ea7f5c3611fd5580e21e893511b60114b00c295059e38a2affc43d2bfb4bec35f556380b60b44ab155fb852a2364afcc93325dd57de7aa8f6ca5ef1c8c97b55cd882a1064ae64f55abee) (ReplayFast.packedGroup 6 0x1a6c21685f30bea24dc23d84a51f1a4ed40378ee926a60a0433288ce98db206c7b8865304323ea434d842d0be617d401c89df125624dc23d84a51f1a4ed477482811823016c43b4a39903608647d485f508e61c346c948c98bea17c46c785ef1b72211441a8fbb0e2628e240dcf71119214bc40d85791fb1206e464881b1c8a3fa42f985f1182239f40218c1f086a4d2478e81372c8d307e2ab84970a4530465d888c8971b22044984b37826e0582464c5f30be223247e48e310a0a58dc73e81311fde59347b84a39899636ea464c81b1c8a3fa410c8fa90bde17c424b8fe50b0a23247ec8db90bf23eea464c2191f52161410c8fa9049e17bc11f85f10bea36e46c78fbb094a13347c694151719206e7f482191f52206c4648fe51ee200fc59b96371f92161451c8e7d2c6e3f2421c892b12c20db47f58f1c966f3dc401f88c91fca17cc2f88c111f9210d49a485171e3a39f409b8b36982314bc464817909ba14bc2bc85229473033411f82470be205540fa821f0b0a31b2464cf71119239f401d880d1472144cb248fc8947300ec2f785f10bc6079c51c81649193203429785ef0be2147cb1f481b9fde206c7f288c9182238c47e487230a5e17bc2f88f71007e195c21e893113561d343ed963e982323245d8c1790a5d23267f785f30be239f401d8bb1086a4d2478e8f71026e23225d8cfef1cfa00ec7e4813902c257dc7b84bab82f238c240dc2190b5614c6066849a843317cc2f885f504323f242988e7d1c62051c288850b0c6618e4247802126a6118a298c5311c8a17cc2f8843304323f249a48f1d0bea206c7f486ab0922123c7b88fe5004e276c28587331fdd206e7b884290a62391401d85f30be210cc10c8fc926923c7409b959d087514c62f985f1086608647e493491e3a04dc24a8fe91ee2194c9d042198432391424a8fe91ee2194c29893cf1cf914c65ff85f50be2086472280bf091e18c440884931fca125441a852f107a15e4298881b06fe2052408c5f30bea3f647b096508a633fa40b985310fe21fac79e837f1fdd14c62f785f118e636fc2d78dc4843314bc2988e7d02e614bc2988e7d17563fa45d882191fca20440bc8c1106f63cf2608c7f103f231ca408c5311cfa2eac10c8bb1107a20d41bd881a843314bc2988e7d17563fa46028f0b17621a742178bff1822086460f87db10223fbc32886c31ee230a64da89330875307e6028f0b0d3a10bc14185ef0be617c42fa85e30a36147c7b88fd91fde194c21d852d0e4624ac7c688cf0cca3d82608cfe9180a3c2c34e8f3d183e304428f8f711fde10ec97d92c0983f20f441a8381102d2ec65d88eba982317bc2f8963e976300f45d58fe90caa301478580a90d3a2ec444a889f113a4b1c4db88d905e21afc1938294980b17c42fa8be381921ad42474bb1807a2eac7f495cb1ee210bc054869d007a195421d892b126a4b1c46d961905e12eae2f885f50d563eec2478f71014a00fc21c8b3d926a227c7434531827200ec2988fe909223dc47f28b3783ea057451cc8ab146f24c421c45318a6200ec09c842f02ba22ac498843b1ee114c60f98f3d0a620dcc7f7453183ea3f940f384dd0a62594c7b845318e86055429785ef0be21f6c2f185790a4914beaf5852f1fb214c428d850d0a3239f4b278f709193567497744ad8a6a14cc25784ad271d208e01080e48a6314bc7ec824f047e2eac72288231f5214c47c684611f76049c70d8117166d208eaf58845106a124441145318a6212947dd45318bea2ff2297c8c9146e4b7c2988bff119228e43df8a370e8617bc2f895eb0fb6178c2d58def108a093c2f9823f048e17942fa852d0a5e3e349da8c0b17fa214459e8bab043a0f943fb89dd13321b8c18f8be2975757ac4228835092e208a59ec379146d28e62f88c08946f23242ab965e9193155c5ff883510863dc44648fef2cb21edc32b8a370ab228d421b893113561d2c2f985f109be1c947e493491e3928de7b888c91fde195c2ab85ef0be617c45178437126a236c4a88e7d0a4a4e849a4964492a30dd4ae68eba91933dc4b2595ea8a632cf442288350a62208e7dd87130bde17d46058bfd09963032298cbab1cfa2cf47f495eb0b562ffc6f785ef0bca17c42fa85db0bba307c51b8a39180a30945d881cd04b6304428985191ee23f247ec804326ae04e429685311256547444388c91312254461484b91046180a614c5ef184a17d46028845106a132c3898c28aa3b03b40778876982357ac2ed8bab1cfa20d44218fef1822595c3db4c118bde3094af585f32a3a595c7ec4bababd620d42f785f310862eac2ed851b0a3e30947ec87b72a392eae59e8c112cba1d845d5565d97fe17bc2f985812cba3f625d5c83d106a0dc440b4b3dabd62eac24b8b3d1ee239142ed880d007e38c47f78fc90cae1c8c9e14bab975639f2b2fcbff106a17bc4218fd90f6e597660785591815595e2868f711f92010c32b81390e46595ab2cc5ef0be2306c5ff883510863f643db9658aca717cc2f880430cae4bbc49a8931115e26ac0b0874d026204e438f850b1f912eaeaf584971c8a2cf42ed85e110263cf40f98baa967b57ac7dd8497049e17bc11f85f5180a3094266812b167957aeaf58fe50bde17c4b298bad047e091cb2e8379044159761b995ea8feb51843fa55ebabd639f47f78fe50bde)))) (q (q (ReplayFast.packedGroup 6 0x1ca42c385fb0b6e367c12a81ed2a3a23122fdc5e50be217d42fd8999139e1e7c37f84cb0aee368a37fc5771bbd161e2f885f509521bfa253cf710be212547f48653180a3c2c34e8283108a20d438981a3015e0db47ec850f1f92139c28e8e7d008614647f28439016214cc4968959126226144958961027210a46f785e50bea129c4be88cf0e52161c2fd8811105a1bfe37f8da08b0f17bc2f285f10b6a376c3f486ff1059129e299861d0cde110c2758587105a17ec38484d2816324d4495801309ce06240d180af06da3f6428c8fe50a1e3f242f985f51f1a4ed47748281094e16144be8fa90ef202c44b7853c894f17d42f98f8d276a3ba41408931130a24ac4b08937126a004c27381891ee202bc0d1836d1fb2147473e80430a323f942878fc9027210a46f785e509d6187c39487270a7a25bc4b680b11f5211dc23e951d094e02cc4ce88c50bf609542db40b18bea17cc9da8ee90502004c27381891ee202bc0d1836d1fb2147473e80430a1e3f2409c84291bde17946028f0b08c2017c70d81a500b62314058801492fb139c0d180af06da3f6428c8fe50a1e3f247b884290b0a137c7d48c05092a3c2c7f4869d0ca6233a273cf71015e068c1b68fd90a3a39f4021850f1f9204e42738fa9092a3fa49ab892b12c213a439683611e39259e4e8899a89cf3dc405781a306da3f6428e8e7d008614647f2850f1f9204e42c284e712ce28da1b6c0af06da3f9457f892b12c20d8405781a306da3f9428f8e7d0a263f2409c8f1d12fa260257fcf71015e068c28f89291cf925f60d180af06da3f942898fc91e3a1cb4142851f048e092c0a980131cfa06a470d80471ee2010c214852d183e3e347f4843100de194c9a9843d0c6e1994495802f119e02f434e8f0a86db0db44be8935115e16ac2ab8f71034617cc2f88e7d0a46010c21a93491e3a04dc57f95d91e792bfe1b980ae92fb3dc40578439125225f257dc5ef0be6069e2af953283473dc405781a70346010c4bec0452c8239f20d3c0af0cb60ddc75d41a3834e068a408c4a90bf620b2258c0670cea11320d3c0af0bde17cc009819f0f6616020d1c43d126a227c49580af2c6e3f2421780131bde17bc2f985e50be217d47ec81a31b7236c46c88aff0312138426f852d2a3a0db473e81a7102218c433288cf08e21b747d484bb091e255405280bf118a39140e680d286db0de405741a39fb224d444f892b015e58dc7e480131bde17bc2f985e50be217d42ad8d8d15f636bc4be8db70b5a3f942f1836d03ce12c47d481a306f239f24c0c72d09d1068e3df88510ab609844b0842f0272068c274951d0e4e23144ca882d094e55424bec0130ab617cc2af8db50ec202ba4a8c55f1b3502be0578f70928b14149c380230c664d4a057c0af0086011473e83751d7502be7f78657087a24c44d589450e4602bc3a5436d8b1a07447d48c050922124c7858fe9087e3912057c0131fde25143918657087a24ac4b08951027213a40aa84dd06da067c3c9855d1fb24e2c057852692cb098442b86010d3f4e943d344b1980a124c78595911c8902be2d580130e46195c21e892b12c204e4274855d0eea062449889ab126a22bc49b8def0bca4bb43a682550f7e21343d381cd13aa273c48d82351332276405784b10d3e11ea4a8cfef0cae10f449a88db12a239f24a2c36d1fde195c21e8931135624ac0978935002637bc2f985e50be23f2421a93491e3a1c9448b8e7d1c6228e428a8fd90e963f947f78725002615742af85ef0be61d342d8817f18ed245e39288af0cae10a44df81370e9a1d2c12a81cd2c4a0d141a185b10b260fac0c3897d1302242448b88c52a6a017ca37436d9fde195c21e8931135624d4457892b025e10a40098def0be617c41b68fc9086a4d2478e82850e4a25147f28965147239f44df81370e9609540f68343175616cc3a64bab8bde17cc2f285f10bea37246cf818b2a8e547459bc96b112528e62888e3092cb004c41a85ef0be6210c2f88fd90f6e2594adb8dcc92cb17bc2f985f1147125167f785f30be210d49a48f1d0e4a24c44d58935115e195c00985ef128a1f6c4b2850d1fb21d2c51cc55d2b7525962f985f1086a4d2478e85ef1c62178c73e81e7137d25167f785f30be210d49a48f1d10371c943a6436d9fde195c21e892b12c21c8c7f584eb1e3a04e41b6452f8a364e2a1b6c35f1cf908660c482610ab621449ec8600802708647d4881b0d363dc40098fe50a5e3f242c288c906da3fbc39184eb0022001423e894126ad0db62978fc900263f9410c8fa90b0a3dc440d88c91fd63c74636836d1cf9232634d896512ce2514498847d00064d5a297c81b1ee217cc2f8843526923c742978e7d008604dcace93568a5f2eac29740139192004c7e48515166e39f2009c2191f522ec40098a391256232440d8f710ca61a6c2168bff18da39f428d851f1fde1c8c4678665102131b65d880110006567451c4bb1947224ac49b881b04323ea434d847d176239f459b8c6d1f912cde7b88043147224d445785f30be210d49a48b371e3931b66368fba97632ec44644d9380de4d4a51cc81b1ee2194c21b48c990363dc432986b7108a20d42f985f11f761c4c4648a3918da3f2471885051cfa04c49d04c6d90363dc43298bff09c2137c6368e1b1b2624ac21b4d9390363dc432982191f52) (q (ReplayFast.packedGroup 6 0x1244355848f014a27b459e897d1d1a3c2477d837b298e2c9c77a4b3d819a004c422824f106a17bc11f82470be200fc74d8f6b1eb204ac38d837b02321c3c5cd8b9d044616bc5a4497d8be217d4355848f014a1244009897d1d4e3edc7ac837b298e3ccc593c935113e2c9a4bec49100262cf44be94c6967b033411f82471d363dac1bd8f2b044607e408c80cd049e08fc0958b40964f07e406949ed9cae39b4732864d007e10f44bec935113e1a3608c95ca86c702bc60280130d1a19246148a371cae0a0c34e83631ce625f4593850d0a3239bc7428e65085e2cf24becc29015e301472b868d1cee27b44be8e8493db004c3468c29015e301472b81a31c9e0d8c73989ed1cee3994b1b8e6f085e1a7451b8649007e377a4f6ce770d3a19244be8e850a1e39bc7228e6492fb27b4732436398521a3405780cd002608fc123855706c62ec410f897c9763155c6028e570d3a28dc3248433164e17cc2f88e650a4a10a421d934912562ec472c4b27980a395c3248b2686c702bc61480130d1a37bc1b14b279cca00fc5934def9b4639bc2178c051cae1a743248e1b1cc9368e289963686c7068c6148e4f0d1a02bc6028e570d3a004c51b8649086617cc2f88da31cde4d2472c8e65085210ec21f892b077e0d8a6d1cc291cee155c26e85230d1a30a46d14ddf88764be449587f106c70d8c72f4da38026211441a85ef0e26368c7364c298d1a068c057801306ea30a26d1c7050bf23702614cc051d1a1a743248e9b007e10f449789b12b4a3a9a461c8c310592c9e21e869d015200fc5934b3d8e464edc21d49ed885230a44f64aff8d3a0a0c3248429087a24ac49788cf13621a0c35f48e1860e2382346c1a31cfe0dd47604531ab820a520d1c03d0026193c05785f10bea2e4446c889d1266068c355848f087a02947438f588347004c5c888d51362193c0578c050346395c2988e7e8347301442288350e2a004c5c888d51362236444e803d0c9e068c3468f0d1b46572a346c5ef0be21c1c97886c11a9a351c34e85ad1e1114c634e92f08347211441a871500262e4446c893305ba00f432781a30a3e146c21e8f7d1eee3d943ce868c83472e4446c8933007a193c0d140af8a622bfc59e80ae9b4704647df4b3d967a00f4009864f172223644999639034710f40d14b3d8026147c28d803d0c9e2cf421e893511b62e4601e8986967b00f4327879f1efa3d9416e879d290102be57f80af007e2cf20d1c0cd049e08fc7ac812b0e1e2e42057c0af019a1272057c53115fe02bc0d18b3d86ea3a6a0d1cc6d0026192c41e8247167a0dec1b483df1bb610f44958935126204bc44f89ab1b46068c0674ddb814a31dc6ed41a382323ec47998f170e46068a59ec0130c963a8c055843d167a3a9a258c4a50961376e05580a91dfd068e3a6813f07d60d12057c53115fe068c6ed80131bde377c0578fae9bbf377c6f7ce9b07023df26efc0ab002619340578fc3167a10f2057c64d094e02ba6edcec107023fc20d1caff0a62004c42288350d6e1c540d18ddb0a3e3ebc6f78f7c9bb71c1c69b41a3908a20d435b8715002614c457f81a31bb61c1c066824f047e3e640958b9182322e426edc7430026192434d8ddb113e26dc9784ddb815620d435b883d0bde17c406981e70bc6205c1bd8dde964f17bc2f88935125e227c6ed41a3802614c457f851b164e192430d86210d363d447d1870708761e740d1892c964f14c457f80130c9231b45938f9d1ea239162178e1b8e0e57f421d4b2790861d0c41a853115fe146c3db88450d6e1c540098c6d085a37bc3248f5f0f3e3d94391879d25e21c1c4d68b27119d37be38396269bbf004c3248ea7260e26d4499843d1d35376e4d880d30d8636f60f387db0bc536de336805b05b20ad26d1c0d32b2202940558eff18ef1ab418040af8bde17c4406851f0bc6079c06980ab015d31b628a8e30983f19b43358bff9d124ed474e4b87837614ba57fce6915fe39b42528e6d019a004c422824f106a08fc2fa8b8697630a14467872d0e4a39bc2898e8486c70d8c1be8e591d0a0a14a3e4aff95fe3992271c87709c6233a57fc03f0026193421e8e670bea17cc9da8e53125a268c51b8e6d05ae573a51bc5f30bea19b43358e5313034ed4733497d9d0a39dc00988350bde210c2f88e730f6e14a43ce8dbd1b8616bc63848118be617d4336866b1db64ed47c047e9916206ba270c4e1088a21da3cfc5f30bea19b433587799dae4ed47a547098be617d477093b51f0d1bfe2f985f51de24ed47ca45fb8be617c4b1a45879dc64ed47c444e781a6129e44f94b6888f1ab4368436d8b0a3faa0d1c9a30d1502be1c08ea280273dc40578ebb0cb6004c722803f2b3d02be1bb80ae816310e4b19893480273eec7b880af03460db47ec851d1cfa010c28c8fe5087224ac4b089370a1e3f2409c80b100263ea42c284a509d6187c23b40139ee202bc0d1836d1fb2147473e80430a323f9421c80b1125a25644958961126a004c27381890a1e3f2409c84291bde17946028f0b0506129c2c3861d088e110c27580150b1202b4462826104ba13522c3c4a71ee217c424a8fe90ca63014785869d0506211441a8713034602bc1b68fd90a1e3f24273851d1cfa010c28c8fe5087202c42998931130a24ac0098189027210a43a18def0bde17942fa897d119e) (ReplayFast.packedGroup 6 0x16662d8bff00b20ddc37f405982ba37ec2fd899705c201620aec5f30be2251202cc4310c6e316c5ff8363102217ec4cb80351bd217942178e670f261e743ca87092716067c3bc89eb125624d44b088af112213a4275815d039a0162733c79f0d2217ec4cb8e67134d2ffe2f985f517fd39a63c9938a98b717ec4cb80370c9e4c4462d8dfb085e17ec4cb88d91ccf24cc4f5877898b717ec4cb803705be17cc2f884352692022473386ff2c6e316c2878c2925c606a43844e678be617c421a93490112399c2fd899705be570c46b89ab006e20447aa88d31346234409787250c9e37a43cf85e50e961d3497187990f2a54d4b12890913361c0c3474e678bf6265c16f85f30be210d49a480892b86235c4d587250c9e30a451c874b0f3a1c2271cc6950d36260476d47798be617d43bc4e098a1e58da4f0c72d068613a4aa6877d2799204609c813713c237ec39f80888bf720447c188110bf638241bb8e9c9c131c3c3cf864f05ba570414949e18be617c409881390a1637ea408c5f50be64ed44088e8906ee17ea408c5f50be64ed476b881118521934021843d125a268c76e88cd8f3e2ec2408c5fb02aa37ba2fdc8110c6a17cc2fa86ff0c9618dc2fd93b508c21c2476b879d13c205541b188cd1d11278637f8637265e30a231bc5f30be21c8c3928dfb269202222fdc9e11d3a09fc76c806d0dfe192c40886370c6a18cc318879f1cd238240578c291c7201242fd89811bf63e0421788cf0d463bf405e802f0262051473380889c1327847048e9c9cd3234432582dd052a01147a549e19db2204431382e500960a82408c81113c20222733cc051f0210b405e8c1f825e0a1446783450d2a5872408cd931db2394c17394211022399c74e83770dfe192c76c8725183e240c49993d51e95399e4088e0980821e7c7c18b378c9e0b745d8947f052920463cf8845049e02bc1b18e391d3a193c9678f83102230145d88f911f0226944d8930693c3364c73740898be617d470440598112021c12b805900ae2cdc29e479f93c21e7a72cc13909d20584275874b0e9a06243cc87bf28b92786734866b0cda396438486690c2618742f985f513c21bfc3d98e73276a11844cb8e6706c23b3a739ce690086184c335866d1cb21c244f086ff0f6610f4495812f0cd218743328ed9183e394c4cb8e6706c23c52733c043087a24ac4b0812f0e1217bc2f9813727420d0c0cf81a107161604485850f12da37ec29e84e8983f0e141c68f15026e0d0a4f0ce690086399c60f866b0cda396438486690cce184c30e8665278a1e643428e731db24d4c23089e100aa265c73ec11b268939ce021843d126226ac3a693c51bd217cc2f285f5276a39cc4cd89091cee0d7478a4e77808610f4495812f026e0d0ca9a93a09ce717d42f993b50fc20dbc7964de98be617d46f493b51bc9399e309861d1ccd39a6335866d1cb21c24309861d06c630a460f8ddf008a1bfc733d3c5087a1a14a214bad907a20d42f785f106e205fc40c8bac9cb319ac3368e590dfe1e7c7338e6906c6307a737ced905ce01b4aef4e698f3a184c30e88cc9ccf1e74309861d265d39663cf83772b56307a72bc92f13621aea3b0c7610bc5382678a93b51d9d37ee2f985f51dbe4ed47c249978be617d470493b51bf5233602293c4902312544088e2f1bde0d8c0098845049e17cc2fa86ff0c96233435680bd05fe265c9da831e932f3a747c18f4b008a10f4a5a8bb0919b004c37f864b06c617cc2fa88cd276a3a747c08f151dfa09fc21687250d46265c4d18bb11f05233600983630dfe23343258c291d123b6c76c8ecf1d9609fc21693530d4618cc2fd8edf12fa0efc1b88ed293930b7cae148cd8c9617cc2fa89c9276a01b474e8f811e2a3bf4704827f085a1c9435182df119927263258e891db63b647678ecb04fe10b403787250d4638c46fd88cd919a236cae148119c5e37bc6148363015e004c33286130cda19ac60f86ff1c72204476c935300de38c46fd80372b862364499843d0f3d2046009883d0be6091c2fa93b510221ab405e830106e20f7a408c66b1e2a1254408861d0c363bf405a83711e5a0efc1798ec9258e23444e44e398be617d471c4e5385ce4e22722d2b1111138c616982df1bf5068e3ed81a29c5f0d7c6144c1f8be617d460f4e23817a0bfa70dc0af164d377e3d981bb1bbd37be1bc8c289bbf14749c54c5f8c9e511a62dc5171c6130a61b18a37802628dc727864f1cca011421e892d134639b45d8c64f05ba573a59ec7050d7526062f885f5017e123a1b1c37706ea3a141ba8bb10026192c51b8b3d06c6211441a8493092e39a47328e7f0e2639b4216869b0e0a30a42f985f505022bcc72984a5130130a662d88ca976317cc2f887230e4a2e7673796311cb12e6e7b08462967b02bc1ba8e22837306e42974b279c5e38da4f6c2830c9256fa1b1c3751cee0d8c73f83771d0a1fac41e8835102a39fc0098845106a1c543838d5486c702bc1ba8e2306c60ddc1ae8e851cae39dc41e82471cb20f8c4f6836f1cbd27b641e88350bde08fc12385f107ca1fbc1df82211032317a4bec13f0e5a24121b1c65f107a091c35680bd060225f41ef836b06c525f635680bd0602211441a83fb03450d8e05e95010d5a20f441a881927be1b420d1c71b0da102be00985f10bea02bc60281a306c6))) (q (ReplayFast.packedGroup 6 0x130a767c78f29c53a262e38e8887131ddc1c44ecb817a02e49674ec9923a247c4cc89b90f2e1fda75dc60329ca12e2744c4ef1d11161693a928f0b0a4a22744c1d90b493a1e137860a9cff210441d8741274d39ce1208239043d1abe357848e9cdf17742e5850880e701cc1284e6981e21b8c25d4e678cda0ad272cc35f06b6088271cc5f501f20942717c25f035938ae2d786009473156451c46ef8dde1912704c5bd09024c7c30782370476169c41d92cc9bd303ac26786d90971379605e83009bbf20cc41d8814997321843db4c5b8be2533a61ac279025530260e68bec97fb096c0ff4bed84b608025f3c25928e52eb619a8b6e975703aca8e8895019d28e642b952493d73ebc6028f0e93c31c941a1499790ae0984a4b9546928b129422447618a5a560a352c139026e3c6231bccc10ab233122c7c7330a150d9e1b3863700b10d9e1b38dee8a670104972829486cf0d9c1bb8e9b00821e7c59b8f58889f32e466284cb198d0db6b158c6e86cf0dcc1b68ddf185204e422783670086193421e8935115e0b741bb8e270a663a52227cc5f06ce113c1bb8e268a6707cc0b1444f80b21e7c32680af007610f449689a30d221a3c42a8935112224ac4b0887906da04e41b385570e86003c2f283771bc61a946fc805d2c02574422793450db206840d285332a4a03ac4e789d7118a26642c7872909d51a960aa85ef047e091c2fa82e7021e14647538eb3043e07d461a84cb187514bea92846992d2273a1b3c36706db11a4021864d087a24b44d18e090f3e0ddc7558bb11f610d9e23486a50a5e19340218139087a24ac49a8961115e236c0b18761092a125c4a282951d463acc0f6836d06ce3a424a2c2dd06e607b23b0d2f51d811a96330933d00b2003c22082e508cd14be1bb8ddf185204e41b9852e8bf7215ca00452f9bbe30a4021864d087a24b44d18935115e1ecc2f785f302c2058c0cf85810a3214bc16e81ec8a5f1e7c97941ed9d6607dc74a400f928a3b840078c29015e38ac1b18e8914723b7c327827f00b210ac3cf86a51de207b4391819f1dae17ec9e2843d0f2624ac2978961119e3b8c34a89811db638bc1b68ece8d4b2514770800f08d3377c61441ed928a3b840078c29015e38ac1b18e890c9e09fc02c842b0f3e28e476f8ef10e4620f42f982470be217d40dd81ed180e4e2c6048bfd0f260dc41af839b0e963b4c76783df17ce270c5f6954d119e1f1c1df890908e238e436e86a483db06ec28d8bad1dc5003e0f68ef1001e3b5c2fd864d087a24d44578997128a3b842f785f12742058c0cf81e708d24e2c3b08ee288d307b44f08ef083db003c76b85fb0c9a10f449889ab03da3b7c4cb89451dc21c8c9d0874b033e39a2007c00f1dda016476b85fb0c9a10f449589eb1dc607b476f89451dc21464778872317563b6c49a88af126e04bc422824f092e38ac76e961501561294769847b0d2a1a8c7658469063e0bf2234c997077a0f441a28ece801f07b476f80591dae17ec326843d1256251477089eb1dc61464778872317563b6c43c842b0f3e1a6c467800f08d2274a5d5c05908561e7c60284911d9627b477649eb83da05542d5852713c3016476b85fb0c9a10f44958961126e07b476f899713c23b6c2c284eb0c3e11a423b49e183da3b7c76b85fb00b2193421e892b126a22bc4f0892f136210ac3cf8c05092a26047658edd1dda1a544f687050d761cb43f88ecf06ce3b4a4f0c9972b1238aa0f6ced70be6265c4a28ee100b210ac2f7864d0bf607b4b1b93871de21c7c9e293a10f26583a0f6c43d126226ac49a88af125604bc2f985f1086a4d24767828509ba265c6f285e50a1a143c7718ef10e4a07b24cbc5f30be204e409b8edf2c623b3a4a2c0591023155c31bc44108c517ee021804506c63a22234c4a51db907c63af87b682bb04dc39292c92b65043e2f785f30f6607042c04089843a205c2f1405980b219343bc405980b217ec4cb8c5b17fe0d8c3bc80891bf6043c287870903520572087c0891bf617d42f98469276a1de421480590bf6265c4f58931135624d44958c5b17fe0d8c01a86ff03e2251477140898ef210a42fd899713d624c44d58c5b17fe0d8c408810f011218dc37f95b3175518de3bc80590bf6265c62d8bff06c6204431b85190e1206a49d0463798b62ffc3bc842900b217ec4cb89eb1256043c04484dd12c204bc1b1881102aa148c2ab89e102b9043e62d8bff06d613742fa85f308d24ed42188779085201642fd899713d624b44ac8931135624d4457892b12c2316c5ff8363102200d40aa8de90bca1bfc0f885250c6e155c27484eb1cce06940d093c525da1e643ca81cd1cb214f44b789691dba23144c48701021e180426d4e678ef2316c5ff815d06c511a63bc842900b217ec4cb89eb126226ac49a892b18b62ffc1b18811006a055423486ff03e23e244a28dfb0a4a155c5d5808918b60d745ff4bab885227ac4958961025e4e844f0c1a113c125162f985f1086a4d2428680892b661c220f8c6ff115e04bc3bc8429102205546f485f30bca17c42d58527086a13749a4863701120a140f6c9bf278a4e843a6834303da07c448b85b3175511a662d837717fd057640893a080b301642fd877908d210a42fd899713d624b44d1879f0bde17cc0ae85810f260b849ba415d98b62ffc1b188112bcd) (q (ReplayFast.packedGroup 6 0x24cc21e804306f242c28ccc68f1342269c958893323134b2c21e51438e1e189c64882d705c2448c8069029284244dc182869d2b2626b44da92c712664b0c9ab914a95ff1c3c3148647107620cc3308375102e2bfc64891d11aaa0b5c91887ed235e431c021843d06ba24bc8a189b11eaa46ca818c66d1c9a1a3a80ad2ef1bca1c9409b892b077a3b26097834498b71f04a6e4aff86ea1984387862919220b5c1708aff217a465c8d1804325de589c497919913620d74ac991430d3a4ddc8c44aff907620cc33088171aaa189c42286d32462343c20687c115fe12842d58c5b1f12508437b83171a5a17b41ca83990736347c5ed93951aa6097c429812b13ce09e44928ec92686353262dc1291ff204645b84affa462343c1ba86610c5a189c423883b108a20cc066804f15fe01b47c49421071e0e541cc83171a3e2f6c9ca825f01b2038409189e7005e315462d89251a8e23042d88be695ff400c8178aff0086124c818475d8e1e46848ab883b1066324416b82e122664cbc80a875d102d468638792f323414be69bb849ca5e720ec4198661102e0dd464891d105ae0ef491891cb235a4314977835d1256464c09792438e4a04dc1a252318c524be28d0c3750cc21c3c32386272456492c87a92ef125624b409789a325e6331caf6868f0d2648c4336879d2342490c03c8569058e1bdc9da52f386ea43d441d884510660b5c17092f32341510e0eb942386c20f7aa0ac66328071daca00c83b106647446aa83a706c2347c1ef83ed03ae31529f5d62308794f1641991d106c24bc29bac66d0d1d40a6314862720514d26ac689b4a66f31540eb914786ba0f7a80ac6290c4e405403694212bbe0c4c978914722820efc68786891a214cbe31486271066405403694212bbe0c4c9789147228247448f183bf0662341a988c01101a54c1e1358124a5f30d749785031ac4e40c2979d03900da3e24aef838523ea4a2609b89e0a2db325461683ed19093fbe1978d1e95ff40ec3f59034831b063493a916d25124bcc3838fef0c5220cc6aa91d10fda2bfc8bc92f5893a0d848a1528985ce0b8c094900f22ee41a408a870716e145b67f782cd0c8e49d494492f30e0e35543f687f115fe44ac8b9866d092645b434d945095ff1984174925d237a414476f866d15fd47466aa8d0f23a20fa49de8d1ea5e70b3432391bb22ee19b4174925b209e4b2601c928f9dbe3a7e02d892b126a24b4958889113463a7a944c2e705c645dc80787071aaa1fc48b9849322ba45b476f869b125e26c4ac94fef8c8e454491d82e305d2488c8cd90330cda277c57fd4b51f5106360c68aff107620cc7f782d7237644ac8cd87070cc2205c9474fef8c5220ec4198c910e0e45dc330849d102e3fbc1ae914390764ab41ee83df05fe078c37b86aea0530c4c163802105fd2bfe314883b10664b241708aff25e64bc481488170cc212748bb914326ee1c1c944913aa5e720ec4228833071a3e241ae900ea5e320ec1ee83df06264b9606282fe95ff0b8441d8845106640cc57f92e3871a3e22964cc910e0e429491d917706ea128488881f31912177461650298c5220cc8118fef15fe478c814831305f9478e21293bd23a20ccc13b8b4116c60fac5ba5029a0521c1c6aa8d0f07d2347a814d20b23ca0efc8148d0e95ff0b84313903328420c4c57f4fef992232546418fef0e0e4ef491d83e91909063693a818d106649d48f192c9107620cc7f58c91192a30b4383923b22ee0fb4642835d25c3109496fc23707bd478e8f192c985ae46ec895919b0e0e1984947cd550fda46f293ac83b106654aa0c6c627031a0b1ca10807908cd0636313883b108a20cc1898317031a0f741f0950f071a577c11b80bb1f12005c09680e4831b20cc8f182e1031a013c023900e831b408c419831323c60b8441d8845031a2bfc8e8870723ca413c81483951f11474662a95171aa940a638383312bc2482a57fc2e11076211441991f122a248ec8e890330cc20dd43838f89244648f41cd90eb1aa6010c3928afe8d8b06f4051418da0460c4c18b862d108e211407080db24ea1b140c650238c56189c1c695df00460d620c6c18d2052408a0c6c847108a01b4051802f037a06340a581d302a540a682790290e0e4a261df8d0ea4eb20ec4228833206601b405183991f11478e7f58fef985a324464a8c830e0e0fac91d4feb81c24eac9de8c84898b4d04262497d885e25f246fc72d11bd3fa641d950a9fcb0a34a4a46418f0e19027ecc6492be13f2632895f29f7f00ccb064fbb8c9256927d4c6492c413e662d693ea9f2b1334a734f9184b655227c6c7d728453e26abe92e09f0f3b8c4ff4e2b84b638aa604c5af1811265e2ac89969f0b00f414a4f818c9a4f527b8c03b2c293d8601f843c90fb194c43e4f558c924c1a79ec4112b6905d613481749e5b16bca9c417d8bba05f278ec5db28053c5642b9336856f0b6415b4f0f8f0e55d2283c5110a0d3c2e13d94c89e13096ca384eff8b96515221dc429087527a613b89e891f70a0c47d49cd84fe273228bc5172afd3ba607c9372801f003c7744efd874e101a77ad1e3060e46e2778c237048604aa776c68f0cda10f48d34ee3864a2962770ca8f0646296276fc64d13bd3b763838c909db702a434e82f09db3195c21e46418c8218fc0cc802f08b2154a769c48501fa) (ReplayFast.packedGroup 6 0xeac1ca827f169a321c52d94c9191e2ecc1e3829319263204075885b0b6623642af840f030e5484973807f00fa071c0e48882a5fb20ec4228833108254cc97e552b92120e22101c5b31e124ce410154c9969a133c64348bb917630b27f7d52b19222dc41928cee853b0a746488fef16e13786233846d0ae2375e9da93410631309e6f08c270ab6375a10dc0c90939084642388452992011c108806b0dee18b4314883b063202f440f95eb005e086c247814b0b4957f6064848eabef21649fa55f396b62d54af8c4cb16b1508e314862726be508c09553f584be4fd2af6c0671ccd57aea7c821b093153ae6f283f5103d371ea758dc6abc301e4163500ba0160b5c809553380ea54caa40c0fb2901577e170866d1b6e237646e868ea9cb216412f94e49aeb107c6ba87a6abb306240c38d6aa9d730342af8dc0a993090ca648318a9d353a412494eaa9d3211c422884104a253a41c955d18b8613bc2904e45806a3912ae6c88901095706383925aab7f5704adf55cb8abe17eaae1d27d0e0e49faae0c70f0e1a4462adfd1110e0e443a835c11920d556ee2af8d4cab6f4d3c6a655b587e610041ff83951a1e355462a8d01081a072c3e095a5909a567e3bb8187271d56768be82d72259563685c82d7216156261b98662aaff215c130855f0c09208e00b8822a11f0ebc1cb83ad1aa634045ed885904be107c49089092a6a0a8c175410b82160dcc8478662aaf32f642ac8bd4aaeb2dbc1998c8eaaa3157c2ae8d3caa932f746a7855b1a8154fe644953986662da2a95d52b064e0ccc5af553797920c9c5d9496797a22f7c5e58bd70bda103c3bb87bf12cd23a647482b4927f239449f931caa670e3c164552b969a0cb463f551781ee5092a85c26727f1539e5e7832b17915386a708d20a9cb54d4abc841ea9c74cdc04d8bdca9c30cac67851e384f218a4313935123c526f66908cf710aa26f2a67c5570abe553c68e5451aa3a270a79cd4511e724612a64c3d3018a5132a28c70728a1510e12f9442a96f2cbc1998bb2a96b2ecc1988bcea92f33dc1988c80a92b23dc497418f8492063ca40c0bd0631084611d8211103e0c62a3ec26b04f2314aa3cd3d90c0951ce5e78335165d51c6a708b72a8df51bc195833118fd51be642832719c9517615182b92a6d510e2af93f8a86f2da419a8d16a84703e437c5329a7624ca44bf53f990be51e44bf53a59a420cc464953379a424b7e19a8b72a52718a4313933523c750a437c51d1804e0392847c36f02153cee2ed881492932524196832b16c92526672833516bd1dee691833516e90636199868916e5042e0c6810b12911a7e34f8604821720ec419810b0cc245543bd8f3b1a3e10949de823718aa423ca1195169e7719848aa8f3b211f1dac6aa4f3b907620cc3ed83ed23a2510c62a477b8ef6042a45dc33316811dee3308f38821720ec419881702161dec45d810b1e7103563bb87a681a3035400180d09e731c348ba48bb9aaa1fb48c3477b821645523aed3b725dd1c2e64a83c706624d6469146c5899a34b214ec29d16ca0cc45a6429d86660cd4642410b907620cc40b829d02150a7e9d2860482170dd4314883b1066042c949829f0eba0cc46aa91d107da4cda154c1d707bd0a7e924922921e6010c14f8d551922589c69b87eb065e0c8c91a924519de1bdc249908f087624d42e1889f091e0294067429f8e1a48e2085c83b1066109411b810b0eba451c8f1410b9066109413b823b046e09cc314883b108a49240858c9117b62dc40408325206e33bc14f835d072a3e2436283df27f20c62085c37521e648a4419842504ee08dc12993bd26c2191c369870d0e160f1c3f587dd25de24ac49889ab02161ae48e99029233e0a04097922906ea43cc2148f3b1e7218a4323883b06ba0e548f983df0e4a04dca1b82fd119e1d2c4f0834513121bdc15486032a7d042e1ba90f31e763ce41ae810b23e50f1e64a833316e9042e09b87250d3a0a0c385870d008610a43f587dd25de24ac49a812f286e233c45789e1068a262445d877b137e05841e38603133a061c100823502162dba949cd1f1a461c3491c87ed250925260c689490cc246124a4c18d12920a748c2496792ce1e9a4dec7770e221e9c4e889bca46333cc1f48ce2a04703dc18c4949831a491c4a49184a02b263c4dd8710929320ec4198817253225246aa91d106ba0f7c11b81d7084a31541f68d1e92930dd488c875d129218a441d883306620c9c199902306ba486480a842525be478a80acd231a2e33945b287ef01ee4a4c18c9015215607cc2ee8c48a0471d744199029246247a481191e31a0e0efc90c5455865233baa28c70f22ed50566428c9507d2320a9e2c0f704d604b29a1cc4306563122997c9331dbd4b8e97192f0a5eb00e4722c05b1b6e391404252f384d608728d0c0430e4a4daa57fc18928a51d7641d8833192a1d746419147192a1d74641823703ae10948b6475d87d20fac64293bd185906360c6875d053a2bfc387866328060b3438786290c8e452c8d0900d05ce027c8918b7122ae0464182830720ca388c89b51a19dbe24b449789a313623f648ccc61b2b25455e3369198a2870ebc6a94aff8e1e0a74a0a91568ebb0634387875d15fe450c64882d70e1e18a432388330cc61dac6aa93c523a21fc4892912f25ea124c8948f55136a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c8f4498789965482450cd1d065633b2108c30711f506ae4478084823f06d40858211193a0b345b881ab023e04644c388a0a053157c42b8eed835e4b743d148a18c52191c67786f71a5a1334a238d4d093a12842de909d091e2ff4064907c823f45b431486270df20c1469680a117b6097416682e700f6191c3699029023e00f47c288d911a624cc4d18eec823f03ac08f9075114219b44a5868f097226849588bec8357042c0da8c9d16e206ac8b6c6f719de261e194876b874e347a0d5c10b051e06d417582a3193a18a432386270df20c1415c876b059a106c1d983b50355248ea9a8cf8914757ec46843159a2a0cd45b341ab97b62dc46808d5306720974a9a818711ea242c46988b7052a00dc02081aa842306d41d381b50216261c64e8d1f16e20ca48b68b7119de1bdc69680eb04c601ec06682cd051e191c41994470cc62ff4173948129f24f8c6a6885f099a047c8ec88a3062a248c1089403083d45b65b8832919de1bdc696883316e20ca467782cd0c8e511c92d84cd1a9a4f8ca7c82e72901327664e870d0e0e0b34814c647288e496264ec2cd1813191ca23925b0e1e49a24c3c1b50216261c147876b9a3e198c847876b06e650025fec69d0d7e26b44db92c711b64b0c14a4987859a2ff44c386470e1e415401b829511b224cc4ef926897fb191c3868707209a00dc14a88d91266277c92c49878c8e413c9418037130e236449989df24b52fb633a961a878f254c25c427f99ee0cd45b041b5878e06d413f827728452f9eaa89548975723d4469829493b309644c7c3ed13cd25ee3b18d1684ff09fc0da83c7107620cc4c78d1f064633bc07b8c351a9a099c42f812b093a1284135846f0b56315469b8f1d0b8635546a383ed0f7e107c4ec897b123d263e41d8833066251bc37b80f71a2a30d468e885b099604ac24e84a104a609ac23785ab1892180c4c48d1712f23c742e18d2326b6346a13fc1b5078e042c13f86d313761bdc07b8c35191e296c6488c85190e216c13384cb0252263c1f2809d025612742508bb304d611bc2d58c2d0c0626244c5894b117a12dc11680ed17da2ff401e81571755263e1e381b5137603dc4c7812b107620cc135962122d9263e1e381b5137603dc4c78c910dee321c3838c35191e132c91c49bba8de32424c7c3c701ee1bdc0da810b0c8e3244643812b04f2323c26590a524b600f4a2248c38996323a45fc26b0255226601e80d111320a52441c55f19391da60e6942d29e11c462ab846c8e1700dc02d86b9aac202120dac3c70c52189c0da86b90e16190c37c470b906609dc07c91e30c1e4d3c249846109851ae60da810b11060b3c16e86b91a9a0ea41d5839517b6354c78a8d008d73189c08583c7036a220c13b82cf05ba1ae4949942123721c348e346b9878e190c0da41c984ee4a4a0dac3c7039206d44198209a7ee080e2e78d368393042c1479589036a0f1c41981c9289e1c2a0e4c3c70216220c16e81b5066251bc37b8d1504060b3c07081c91891080e13c88330e1a478c307871d0926118493884a524ed0726198923907d6341c31492fd23c506d644180cd078e06d40e48d1f1a9a0c8c133885f19de1ae41f28203083e315449288c104122f9c1fd8d0e841320ec41985ab0412205235cc83b1066205c104c7691a6d0726198883b10663c7468b41b58216220c16d82cf078e0a3c0da8d1f1a9a56240e442038c4e08220e4c32319de217c1338d55019a18b441d80e118aa0fb42d9841f1242249448488c117ce3e44687822b038a0f7c1f080df067e40a41c390171a02048ca7441b585b60b3c16e80cd0c8e1b4c198946f1a3a348c37b885b1a2a132c0708c491e12096c4c4898b131e252c45e89bb0e221ae445f83e504063e446048041045a072498184b7036a11f245fc6d328de1bdc68a84cb10b63c244c789bb0e2203dc314883b117e0fac3f68d07118604b497ed1b925c720ec422883325c5230e11b812307be0d8482848bf9e12262c45e80cd1f2230240e58d1b1a0e58a4814919a91070f1c066888301c230b44198277084a0f9464886d32a2a0ea41d5839507e632545d98c931902320c4278255030e1ddc20781cb0f82230c64791e300f6183c9a785ab0aae22fc10048c38bce230c7c84883992251bc37b8c87190a217406683c70c4e20cc44183e506e608246168259083e24944c888c125fa323c9fb85bd0b564ffc64652fd8996180c78485ab1bbe3252104c0f704d6035c10483f925fa513293ac7bf1335220e6489275110645b47f5cfeb254248e27f5c7070e1e48ea441c8331fd50afe423884525565444128944d03a60afc01743c782160f1c5b88fef0dee34b407585ed11060b3c16e829d0da6588c62a825707520eac1ca8bdb1aa63404ada8f1526c235321e3c8831fde1bdc14e833316ce17b416782dd0da60ea41d58395296e51c45b08855081e1ddc78a953516de24249b0899b07e610045b187c1078d220e64895eb0ed6588c45d8fef0dee0a74323961907524d844415623853a20ccb06c3ff277957ae32395eb2c1a5862b10cf1d1911586614e83a907560e541f9840119223fbc37b86d3117658565a68c87078e320c5d98c931902095c2f680eb109e1034b07c1cb0f82567ab06c6472bd60ffc14e55eb9fde1bdc14e883b10664d8421293bd102e09cc6488c2d1107) (q (ReplayFast.packedGroup 6 0x26ec07b810b10664ffa767c09d296a01ec36984cb2a320f14a90822f03122624a4b8c8b129612e42208ecf0ad232223bdc72b053a26ec07b86f7062e1dec08549bd84d649c4095477b8cba1adc41986d31082345404e94b50ef64e943db857b0ade155c68e84cb27311dee41994cf190a1a2435b88330da61dec265811e8ef74ffc68e411f84c2047a395c10b0cba20cc42091e325fa1cac54693368e571cac97e91e3062e01ec085865f0cba20cc04c80a127c60e5c13f89bd0ef52a462e786088ef751cc0c383351682097c41d88332bee06bc1f283e707da22c45b1877b120e20641c485d1067e54a41c181db03051cae8f1810b0cba20cc420872b151b15ec3db472b862e028497e89490dee478c03d810b0d6e191c41986d328e60c545b2933701d6133c12e839704fe1cac4dec5570c12173ca1b472b8eee061c20788550bda2a4454689bd035e1a0c45889071296221c4cc8389096e0f2c09e86a10e56241297ed1e3021618a4313883325fa1be407b93ff986a125c9fb52fd84f220cc07c94a10255478e18b91e312921bdc18a93ff175a0ebc26580a128e601ec97e9336a7ff0284a39807b1a3a4ffc1d79336a7ff2d9426892fdaa420e5c13f51e3813e0c5a604c18728a50c5e18b829d23c64bf46048d4d062e4ffc14e80f7021620eca165445868e54a2a16c129025a11b411b826b0aae31543678497092a35542d383ed2a5a4ca29ffd2fd1a3d41361a394032a51403e82682e105ba403a97ec317053a478c97e831718121bdc1988c87053a03dc9ff8c8ea80709041c95401830e0e229ffc4cb04ce0cc408386d3278e04b4233846d296a09ac2208557185a0f144c68989116a252c25c822f01de03b49ff93a50aee32229ffca5714b65464717815910f7055c042888b10f54fee19f8388a5fb0c5c14e91e302161974420883325fa1edc2ab8c090dee345418b86b70da63474265856f0afe4e6297ec317053a478c18b93a5190a1a2460486f71a2a042c32f92fd1a394e666428d1d1a3252d442d818904c2514c170811e857f035c15f52fd899641368ba82db20994b5642f93fb12fd47a642b8966a11f1dd429e4de1923a25fa4b3c26123d10f1642d860483f709540fd81ac862f3024085831712ce0ebc5b88d1f04c61bdc69680eb0cbe0bac1d682b91a02354c3bb8d1f10b21bdc69685ed08160c4c41d86d317b651740c3908f121624241f28235133607141e292fc92cf0ebc604810b0cbe0bac15c831704fe189c99b8967066a215418982a30dee37842368467165e155c9da95351216264412f92d50ada1c3c3028b6e92cf3024085865f05d60ae4313831305461bdc6f0846d08ce155c9da856d1a910c5e604810b12ce0c5a9bdc5750ba218329add3b508cd0c5e32f82eb062e0c4c41d8d1f025a08dc135908f18aa0f941f392fd87c2343a93bc6cf1aa949c6317862d292145b60aa833f07053e6611b827104d645b47cc8d4f18ae542c1f2937b273145b65ec8ba52a160f941f3937b17993e66135823704a63e64a3e8cff2a6a241c48e841f07ca0f9c9bd8d0c9f33542c30283e5131a4dec4849535188a0f9c67a4d499a3a2f3c130927092cf3024085865f05d61bdc32e88331082259c3db84670ade4ed24b3cc090216197c1758317025a09ac11b8253278e478c09482b905461bdc35b883b0da611b42338557088249c442e86cf092e12542d3916d12ce315c6978d571a92132c7cc496790ba49dc38784cb12ce4b5467c527790ba542c302898d131224244e8894b24ee31141f68d04a4ef1ddca9a87a707162f44387822f097149c65e78d1d19ee3454690885b099654f28f4d5350abe51da7ccc3ed1f3145b6129947d1a8a35442d883ed13ce5184a784c09981226ea83ac94920ab2dc46d9d4551a3d26ee4dd946f1a3e0c8c6774c098c52189c37c810b0cbe0bac233845520e91dbe5e78bc906562f6a1e3c55b1b6507260a0819c836b037c955411f90b64054302410b8c5e047c085828f0ede34da08fc62f036a042c08f828f075a1dbc5e9411f8c5e06d41d781c904be0cac317810b051e047c0da809f05d60a8c8f18c09078e41548b68d4f19da0ae467f818729de54d28b6c28f013e478c604885d28a60e5c0c3876f19f530263b78d3512f7157c69c43c78c5e042c01b811f020e06d41668647052a2364447808500ba015c0e4885d06560a3c04f82eb0546478c369897b1a9e33b437b82b91a5633fca9a92d512161c3c1e3497b8c5e042c01b811f020e06d41668647052a2364447808500ba015c02a81c904be2174147809f05d60a8c31386d3072e0b2c37b89230e1a3022491c605131a2624484894b0972248c69741c98c5e06d408f897b013e07241d68bce92f718bc085828f023e06d404f82eb23c6041c1668833108245b41da83a51a3a49c482a91e90aae25ec3db52718c8e189c01b829511b2235444788f7010a0cdc02a8305059545b631781b5023e027c8f192710c5e06d408f809f22da157c0e48d20a2db18bc08f81b5013e45b482a91e924ed4156386870f20a949de31781b5023e027c8f19271839234728f4c62f036a047c04f839710b6514c0c381c919ed45b6317810b051e047c0da809f05d6041c16686470c4e00dc14a88d911aa223c47b8085066e01541829075872e0b2a3b7c76f0cc5327677a870d238e) (ReplayFast.packedGroup 6 0xccc0c68b6b28ab1dd43d35317a8e2157c13086f9299e263442b945d0ad24c5c1999454a62f280c4ff964b16c101fe37694b704c21bdc37c9471299e26244a588570bce1bc437a830502161b4c4208a591922321c5a68a5d192a37a4322844103e2322c3ba957b1906265c26e8261299e26344e8883b0da6210451c807f0e860d543a041f18ad213c42a6411f8dda1bc408586d128221bb4378810b0da21bdc41988412aea1be4b20953f03e21bb4378810b0da2176c37b95750df21adca5b86d328e2532498b811f2a354c5e52c8c8b14ba265cab69316a9931bb4a3886f102161b442ed86f72aea1be435b94b70dea1b4ca64811f28ab2aac55694552c971914b24c4f125d1532637886f514b22974ab6864509e2148237cd33929920ccc37c54b7a96e2f6ab20c6ed2aea1bc408586d10d6e1b4ca9f85770ad251c4b20811f17b6546e5b88d3f0102546ab20c5db107620cc52c8a5d2ada5902a9fc6ed2a7d55d6aba8d4ca8e351c46a95647880259163b68818823f047ca5b564188022062a9fd53f1a6d15f613a857cac7f0c8c6745615ac2a323a5b9cb73065233c2a88d51116dd58e62d585b30b5a312468d80e103b2087ab1bc5c90b4d4f8e9f18c8e8afb15f43084a8d951a30b2b1acb69064a322218bc317192958ce06082feac574ca4647562999e632541918d22ac4716a412085548bff09840c385feac4306249fa5589813e11b417584670ad24ed2aadc07b2ab532b62088cbb19ae17b44269477072a0fcc61d8ca32b1232b2a56d4ad2ae5586e3e0899aac33324c690832319e1585667683231a39407616e82cf2039583e3de82ad120956d61f68c52aac35584ada472b854a1f0439555fb864633b2af5cbb306462f22aedc833108232241138c92abab0e5464055b5a2ea0b3c8dc53dda8424f72ac4c0f104aa583aab0c2dd05ae44aaa0ec2e105aa0b6c89845cd8b9a5072673cd150652339aaa8ccf30652348aa9ecbc906522f3aa88cd1d065233b2a74d5d50f45533e2af88570c0952862b686108bff4f642ff54918d961c5aa42d48529222d941918b5ea9232d34a42d5db065e0c94672419b83360e4a085c10b0e2e1b2c085547da8ba072c449547787fe5212a30d11b05ba42ea9f1cb6f064a33b29a5c255109a16cc2af87fba95a1fea722cb2f064a2f225aacc9316e60c946784a8d96820c94621431796ea0c94679410b862e0ea4546810b17b52a3618b83a902160c5c5468643074e54da546c10b062e0e9ca5b4585a90251320ddc1b7037611b2085c3170b0a39145aa8833062e4d2c2b986f71a6e042c32e8b55151a20cc18b93e326c209ec2c286d3074e0e541f984011176516c0cf95392c292a36419884115192d562c283171c8a2d546a68317074e1bdc5aa8317075616141ca9454a8bb061c45a89d1035e0b8406a545596e2340499c8d5319224a4e040952096ab0c5c2c28b551c8b0e9c7f74b5582160c5c1d585850d6e1b4c37b8b55074e51c49498c8e96ab1bdc2c2831702161adc3698e4509a22e242659293074e2d52722d4550dee0c142c2831702161adc36983a728e24a4c03f8c8681673914a3c407f84c2216c2af86051312252c2f38b4d14ae296c6408f9501d637a42078187130e259c4438bed00ce51e403f813501664ad2a2ac395062d32362d78c8ca85b01ec175542389a21be2a07c1870312328299cc6c516e14a4e199811f16de1be62658b66823f0ccc3448b6f0abe047a2c2c317021609dc2c29555092e508a2c2c833062e09dc21281070216197c32e86290c4e16141d383ab072a190c1b886f9058a128c07c92932846125424b84c308c211442948d53034e4b8c26b8959125a331cace82dd1d264982661d3390c01161618b82770b0a027c9494585862e0eac419831704ee10940cf810b0cbe1974317862d0c52189c423883b108a0e5432183710df20b1407c92932846023404a849501b2125c261802f08c211440a585290b422f9c971870f0b0a45f48e082cf19854b8e8b895a924a949de2ad8cd0a4e326e43fd493f927e2fb24dec18710aa5484a93870f116e275406a472b881e1df4a6e954c862f0c5c3959271053a26f404e8bda937b49c44dd829d01ee042c41993ff0e56042c32e8833108226f43db85771a6d4136135940e937b50b4938829d062e26ec37b80f70e56042c046819f00f618a442386d3108234b46a68d530abe49dc69f9455077626f462a8d372976351c2d7932907ca0fb41f38d551a1e4b8c82652778abe217c2f6825f081606243ba95f72a4e40a445889990fc249daa2ac5691a6d50b63958d1ea73316f430452fd846e1692938c72b062e042c32e88331082347c04f80a116e22f6c1948cef24e2155c3db8d530abe35345488d36a4e3027c5b886f71a5a03ac2f6826301422f6c03d8833108249c46a693e318aa4bf45468d52a5fb102c1cb8d01030e57dc0d783e507da0f9c4588d551a1e241c4438389038a0cfc9c152718dee34b4419884110be13349388d53074a1edc2b795d928a549c6a9083971a01478e98781ae9d9f355462a877b8b660fb4994472b862e01ec085865d10662104395829d13761bdc3bd833110ba321c04e94b51d9e4e943db857b0ade155c6478c8b09962bfa767c77b0e560c5c14e809d296a097c4dd86f70662321c8f18c8f0abe3b3a8f1c72b053a))) (q (ReplayFast.packedGroup 6 0x2a5c059833700fe042c42086f50de253240c880f710b608245e78267078a26344c489d1081603dc42086f50de253240c8820917ba027c2f3883b10661b4ca8583e5072e2f2c3bb89990f461d0c3f086a117bd082604f8271041250e20c8ca950c8a064421a84310aa90cde37886f502162104a3980ef0ae208be410943681df1be419a8a8f15261912059c0ef0165047e21a84310a9903be1d7807e816709840cf885b152e1bdca8b80b32a462f9c077870f0996349c68a83151a5e33e403d80f701aa04b44ea89d704d6264445b892718964ec40d681f712fd03be0cf80b317ce545ca918a9704c2216c2f3807f059a1bc437a86f702161b4c1e29479131a262448480ef1a42350468188b908160cd4a85877d29aa1c7c4918999026e0f0c764888881df067c0598be704c20f144c689d12a2e548c42d8a9728a601fc16686f10dea1bdc182810b0da603bc08394c912460cdc444840b2a164ac408f89671b6e035208fc261150e33e467e84450c8903be13083c5131a2744484896b1312216ca3c85e704fe12d420789670eee03541c489972a4a14f44cc86872bda04dc39188e313562404b12874c81671b4c18286f700fe0b3454b95170a5612d4a6480f70de21bd40858841013e02cc2ab897b2a361914076c4f128a902ce37b8a972a2e216c37886f5021602cc38784cb1a2a34bc67c888d01aa27544c88d25276215a43ad84f1023d02ce36983050dee01fc1668a972a2e14ac25a810704c2216c1e2898d13a203b469780b319f103b636983050dee01fc1668a972a2e14ac25a810b013e0e1c8118261078a262407b810710b6179c37886f5107603bc6908ab3155e340c45c840b27f2061c1f2947928a600d4117834f07be07140eb888701da315a117d39f1bca4c1a077c6d3060a1bdc03f82cd152e545c29584b50216027c1c3902304c20f144c689d112122624a6480f7020e216c37886f50c82191419b80ef0167061c4de896701660352077c26127f20f94205894b020e179c41d8a81150a08bca3c9519006a1c841a783df038a075c4438c4501db03bc076887a8e4333d46f283e7024a09ac622422f8da6210411784b9088207c467d46a1902e206424b8128866f067c42d833719ee352447989bd01aa4ac4b02464184c220ec4208435086200a45498a870aaa51349fc818704820f941c4833f07bd0e1e13083c5131a24240cf885b0de21bd437b82a305c635249fc83e50c82340c45c8187070e1a84a3c833f1a2205541f483830eb2355a320c26127f20f9418982a301ee067c37886412a6a1a8467a83e91a0a3e6409646a1869e4bc225ac26110b6179c99b831504fe1ddc4c3855f0996103c0c383c512ce51e44c68989050224fc02d803513a2252c4cc8de9096a021406a87a30e421a8450088890d0e1a0c4675517872e01fa222c71f088952d614684350e7e1912491cbe704c2548ca299479006a021402b805d00b6248a98bc5e710761b4c5e88bcb165e2f54207818b0eee099407585590c0a3e544c6898908de25ac4cc88870a7616440e284dd0b522f5a95fc97b17a52a5e1d3807e952b287450f864491732ac455a8644911b2a5454b86448fcb2a9455486448c8319049b88a8312ce2872320ca1f12ce2a1a0c6ca991536191203fc6ed00fe0a74a8b818c857f1df40c5883b108225ac48493168413211c420857126da4afcab384ff01760134320418d8dda01fc14e8833031a0824376807f053a063413c94c901ee20cca5a954f0af615cc2b6935102564e9403d809510aa322419886891526346496c825507760afc624418d8dda01fc14e94c90dee042c41988412b3a06345568bdb1a5a32446a68d1f26e217b44468d010fca55b46a947e590be102c130883b10661b4c2af877728ba24844c6899b12fe4ec41f285ab0fca35543ab8818911b01fc376810b053a53245569371296e34fc1cd86ed17b606242ad807f1a3e217c648826102160a74a648aad26e220ec4208d530eea1d6c1a5874109ba551c4b789691172273c0d782e10f4d0636ace86ed00fe0a74a6486f7021620cc42094b5111a525c0c683311526347468a937110b6132caba8d212adb15dcab6557584c2157ca67945d131906360c683bb0f261d4caed5455aaea1542446c07f296a5674376829d29921bdc085888d06622a4c68e8d1526e2098442d84cb296e34642ad83c5131a2744a2a839b1a4151563449454911b01fca5a959d0dda0a7408386f702161b4c6428c8f190e063442e84cb0e3e52dc645888d0736324a446cc8504be102ca218445a99e26344e889890abe179c3ba84452a4a1e9c4cc888d0c961f84440559d8dda34dc644807f0662345aabac239025955b63a987b6aa7f15ccaa7551b886a10c4554854d0ab62a7aa64c28b0512408a8e0d1c12b39349e130885b0e1e132c69792d91a4d52de2b49648888b0984a67898d12d622d42af8775031214f4a8c81ad088a00d4042407f8c8601fa8e0c2dd23814c5e29d94d509ba0cfc3a051c1859e470203fc3a900fd2086278936c80ff01fc13d945b2a7d1ea62bd934e8f4b1ea441087a480ff0eac03f411f8b56148203fd53f0dda55d408f807e8df3280c4ff8644831b296452e937080ff1bb4a5b86f10dea1bdc085818d14b2297403f956d0bb6377a0c6c2610df251c4a67898d13a2157c42b93172a36) (q (ReplayFast.packedGroup 6 0x61603f8185129212e44b3d53d165d25265b98d20897301fc0c295110bce521404d810b0da6215c2af84b916e22d7c50189ff16ca10449d3839716c21ddc5b4875b12922d040bf85dd0a4e13c427a944b16d62db45ba82bf24e925262af944b0ef62dd2390c759129112e603f81852a22157c42b8261290a0b3404d810b0da636cc3758ce701d61334a67898d1312252c25c872112ce0ca44468d1692cf0984a67898d0abe215c53f8a7d19c24e9c4b38337127d22364848a8f152633dc9d38187066e0e2468c8889867e08ba390c07f072e52122bdcc49079b0ca4621418580fe06141d38b54830b01fc0c283a727c50c5e2ab855917aa13c42a8418590665834390807f030a0e9c546855f04c2215c2f3807f02163fbc375839511e60c5c5af8b6116c62d9c4468411030e072c0788892862f042c03f8fef11e6026c41d88330af622241e693a7062e1d6c20089498d9a205a479c83307e608b4450c237084922365a6945d16c10f362af885704c216cc300898d111a320c1f583cc911b0c94a2e8ce0879b295c6418a5b0799222653f832514b915ee7718a7c845b1b9c41d83df07c20a341a782ff00524e9a0c2c8570bce026c03f810b107620cc5ed8b2f1792287450f8ba50af61bac13280e9274e0e745e884cd262e13c40c289891e12180c5ef85ab1111061620886d31082252ca1f822d0882221c0c2855491131d5c36688148e430e9c390487ba57e34d2390c07f2c6a33a22bdce451765026e03f857b0136539c37d83ad13751bbe124812c8d431dd4abd457b80fe026c1d383a92a6d111641d83f92a1e252410e4209907620cca7d409b80fe082437d89bb075e026a1d9c57b2a9d09d69eb860084130eac04d41fb89ea12042d0409b80fe0824a7083b304ea01fc0fd88a1013620cca9f856a83f701fc37d89bb0d4201fc377887b0abe26f403d8187013615ac3b6892307ca0fec39081cb088a055498681fa888b01fc42a856b0dde21ec3b6855f0bb6149c29484dd0ad222244cb95470e1e1112377c55f137a01fc37d89bb059a026c08386d30d42157c13085e70eee061c20788550b6618044c68989116a2424abd8999035a0e24a9a87bb02ae00d41a2805b010a223c481427599c20cac67b420984ea20cc04d807f074e54fc10442759066026c13b842507fe01fc37783a704e91bbe419809b04ee10941d9807f0da62154a8a83a707e61bbc479888d0bce09842af85b30c0226344c48ab328ba1ddc5d6d57b19052ace670832719012abe35386d0952f075c1fc834707bd25ee2ee822492931ac47114923907620cc2ed881891e730b41938c42911b32541938cf2911333ac1958d1890f7348c1958cf290430e5c4dd47219a0e0cac67146ef991e0c9c67646a1a686516404d45758656310a1d9c07f072e0eca2b5cce90656345a1d9c6fb072a26ea13accf1064e324a104cce9064e32220f8c45103e1062e37986ee813701fc37d8fef074e252203fc10b00fe026c0c582090d41089e4198841044d082637b86f10dea20ec10486ed01ee2aac556937109e2210404f856928a9062e37b86ed013634b42f6810b15562ab49b8807f106621045b880eb0d421c845ed83b30746347c680840b04c615ac69f818b0772354c4108d4d04ea15d4306937b264616ec6aa8c551a8e0fb44f381cd2c0520865b882632672217c2ac8605066e26322b5c56b10411c8637687211a9a20cc18a47218dda2aac556937110662104ab686ed0dee4ce45b8825d15562ab49b88d5310ae157ca67898d0e4234fc1cb83371a011c8637b86ed1a5a4ce45b880eb0da609746a994cf1312252c25c844115562ab49b8884103e11a86376809b1a6d19061a783de8b2331541f68d54870f175c9fb409b80fe026c25a83868a7716ec99544b5813e4d42222c46901a90e1e04d8833152e0c54a1b433793a20afc3a19524862b15cc548427f86ee205a116c83b0da608b40e281cd096e2f5c23784fb0b5108be41d884109e21d6c3a040b3886a10c454f8f67150d026e03f83af013601fc54b8d1d175a027c07b80b3278e2f62059c07f152e026c68e8bad016608bc04f846c845f067c37b86f50de220ec2c08209813e03dc09682370252119cac48dd71bca06461b791468167026c03f8a971a3a2eb404f80f702161bd437887e5108202cc09682390aa213c469a40ef809a060a076c74106be1492059c09b0ad234d204dc07f075e02cc54b807f01da03bc07b82090322026c5ee94e3278d026e07b855901362f52104c0f700fe1bdc265809f278e2f420c8c10b0dea1bc403f80ef032208241178267078a263407b885b00fe027c13f93c717b909fe4e887770f461d0c15f93c717a908be07780f700fe027c1cb93c71795082603f80ef01ee026c5e7419181ee2a5404dc271013604b2077c07f0de21bd437b810b266e0c54a3980ef074609fc0c885591a320cd45b541918eee132c42d8191066a099c5b583c5131a274415f87430f45064620784cb10b6179c41d86d316ca346413280eb1f2a062c1e2846f131a26244b58999110e14ec0e2859109ba16a468d40ed81662a5c03f86f10dea042c4208337045e03dca6481910aae210404f820901da4afa117c5570de21bd4085884128e608bc077433781662a5c03f86f10dea1bdc0858841066e03dca648191070e132c1048bd0870f) (ReplayFast.packedGroup 6 0x20cca2b8db3070e2dc20c2c08b045e0614419953f0d4201fc419857b038e174439541c780fe52140858833088a213429d86f904aa21341f6841f1242274448e86110e3e1bac03f86d3072e0cdc19489fd14022d9c5b085ed01e21ddc06a957b0f46192c0e34337921233840c3833707122224675453b84aa1bac4198ce5151e2a4c68a8411274e03c429d86f90dd634542f68397111a33dc0c388928a7707140e6853b1a351cae2b986088df3155c54846a1813601fc4198db32a7e2dc20c2c185011608bca27807f0971184637486e700fe042c37c8611065229f22bdc57b1681184637486e700fe042c37c93a7045b0ca453f418d8b7a16920c2cc4d106620ec085807f045e022c0c286e7097209e4a7f8611031a101c1ad83e304864ffc38b418d8dd21bac3738d17031a34ec1f6822d04aa345c6748d2519f6342c20589e701e217b40c381cb2c05184603f8d2e8973345c674832916d11116aa88b74845b1b9c41d834f045908be117808b04f601fc41983a7062e54fc7f743178ae618420e3c777030e10444268255120e221c4cc95350712071cb07422f81165044045827b030a08bc375807f02160e9c1ca88f3189a34ec426825519d2349467d8d0b191210442f68bac845f155c3084185813634da045c09b00fe042c42081850e56022c5ed8a1d143e2f745ec8bcf274e57ac5e98317045e51645d2422f943a287c9d3822f16aa2f7a18bc31704722dca117c77b179d022e3958185013601fc085808b1aa65864117945918ad08be5588ab5274e08bc6ab8b551a7108be6a78d2115622ad49d38841045e1dec2ab8be716be13c4156c2390aa108be6a78d2110f61dea045c09b045e022ca258d4c81170614395822f055a512c202809b00fe2aac55689bb01c21784ab281d503a6022ca0c43098e6a4e0a15fc5e10d410ab6117872b0136042c15f82ad0972102c13085e7013601fc6778c551a0234dc0c3876d12460f941fd897f29ca343c48e83090396221a156cd1f151e0ab215fc09b00fe042c77182bf088a12e625c876d14ad1c8699e82a1009604a225cc83b106620841f28721097120862af93290b5612e43ac86a18d9a377a25cc6e90dce0632222c07f10410afe68f82ad95264e9c3ac8a571a2d08be3958185013601fc085822f1a9a2a9455496150dce1bac9d38d2b28b217b438f8d1d04be21642058d5119da2a8c553883b0da6314c1f6841f1242249448e890913a20e5c67f81870eee53941c48f3d2af62664156833f038a07340e38d0d0f7a35141f1890505fe03243a385a90f4613d443d422f99ea1cac0c286a1045e09ac722807f04d605fc222810b01360afc42b85e70da62acc7678a8709722a2a559c8570bce2a0c54484b98eee0fa46a0444583ae111215fc55f10ae098468f8d23111a58e4559422f8d4233d42af82610bce1cac0c2809b00fe042c6a486e70dd61ba411796291a0a348c62c8cf31a6212e4207818701e21d6c04f846d0ad2350c15f955d1242224c0f5897e845f157c42b85e70da637a4205877b188a290451f81870eee4e9c117833f069e0e2462d8c46845f28fc52093a70eb61b4c1178e7f189e13d415f927518a137a62af885704c2312444685b315651a8667a872b030a026c03f8de91d921a84a2c96288d4301fc771883b152e05fc135855f10ae09842f3810b0da61a84767843508622a2c7b383e9153e25fc3ba957b12393b8e53e83971dc13b3e135816c8d43215c2f386d3151e2a4cb1c8d07274e18041a58989045e1a82764c26b15562ab40b64e4595722af40b64de999ea157c395809b00fe35246f483972c5137a62af807f021637a43bd8c4306460e5c6164de98abe215c130883b10822a3c5498c49274e16cc1a5875b0c0208bc3a0898d1a3213744b595469bc30f7497283de9a933b3c68f4cf58e56061403f8cf528b2349a6a0d57b1bc133d62af8cf51a751a863508d189a5f0e5c693cc892c7e345a67acd1719cf1dec626422d845a0f74656c1df05fd1cae0c295150e552d563ab8a57907620cc52b472b96aa2f745ec88570bce042c50f809b17b628749d3807f179220cc0c28277084a1b4c5ef839517962f4c1d388f306b608bc5d98bcd0e562f525b9cb73062d2d560c28b55195a54546ab4cad96aa0e546818d4f0bce042c55a809b1aa62ac49d3807f19e220cc0c28277084a1b4c4288d39074e23cc1ad822f192634443958d4096bf155c5af8be696e7027c3774b55830a026c03f810b16aa35341ca951516e52f46a95889296e733fc3758d2b0bda2aa455293a719da20cc13b84250da635444268d35074e23cc1ad822f195a34343958d3c96bf13c404f86ef0aa12d56419818504ee109404d807f02161b4c2f3826110ae157c1ca8b550dd651dca8a83a711e60dcc1b8835b16e62d7c6828c5919e634c464a8d13081e2eb60c380f128f92d7e2af885704c2179c03f810b0da62d7c5d686010b5616cca968a41147e4e9c27a8526975b1ddc4c6898928ba2eb25afc6eb188a338467c8cf516be16cc20880f1039608bca9192e696e733ec69d8777081e157c42b82610bce3224a2e961b1a152d7e5438a83274d2d562af885704c23404a8a83a707fe35546488c550b665174559c98d0c0105b607085dd025204ac778816d043e0124aab4a8d849204aa52bc6cd1e7512e655c8abd0c89)))) (q (q (ReplayFast.packedGroup 6 0x4b52099c135026604dc5e84785882e1e1442454ad8dda0592a55d5690c1551f6202881ca53b4a74165545f90e24f7aa2cc78b0aa5515e21a84f3276551561ea94f2a8671bb496b9433063551060a58524a87f097404092d8a8730c6c96780ff05911cde39d8737109150de5c882dd11aa23dc19c543381f60c02a0ece932822134a5d5cbab067150464ad892ea80f1cc4397884883f71f440fd53f982d605ec9d9478187be054c3eb87d30a051dfe3c0877f0c894f8e3ba855d0f4d4f362e88608a7531e0c9bdc45126c64db612484c6a68f21bc38d508f83121574847498390b6260a9a1c4512a11325e066821c9307099426886048ea31d4465c45b9a5de260c2dc417182e2326c5ad832919692d3e355848e83ab19ec424417182e20cd41958b4e82e3325c1968b5282cf05c40b38419276609440ea945ea67355dc01793b300da0c7a99bc2890641163e294858f0a454c8e32e95c90da14c5e219863b0c5a1b4424c530d96d2345c19a8d36a5f7175c74352f78c4e18c436852f58d521b42978c5db1039479e1b38012996f21ac38e416590d21c6a0afc165000a057a618c3e9186132ae21891e698bb30cc65b83eb19552aa662e8aa8a5cb0c4c8a352d18ca24bda7e4c03b1f91374632d8dd0a57f1b8ca1f529180723b627c2c6551f090ece43583b285531f4c15445cd8f9a1732787c67f2bc1138e0ca8f0e87fb0ff4a19442f885e138a256c5ed095949de21892d089c310ac2704905850a241293ac5592ab92f9eaa48be72af1479e33b8644a38b215c30051bf8d7646e697d84369b87012c7664c0b9816370a2ccc59903c946766478c871902324c5d989871921370692082d7233906ce0d982509b03335c666855d17810f1e1e38dc09aff0b4c62f4c619b0231842d78d7ea28f01b46c550fb84821692811c5b51307260c497501d818e167c0f248c39186324278ad19722960b4c9144ecd8cbe0a82606c89f136e1b0233ccf151d9a0b7c16891c4858b19e416243c7878e3032476c6a311da23ea5ded01d178a15645de501d8abe49da80ac85b202a180a80ccbbb1992157c662500b9ece160235cc64f00ba1ae213fc83b10660dbc13f4ffd9902323c5d995211925230e4618c869fef14fc0a94f99990a542c6474f95816a56f279dc3bf188d22ee45d8d1e9e2b406c80882d320a53c2683782d120f13b8e7fb82d31ff93b3e83782d920c53b368c182d9225d3b2669b8d35099634926b7c3071add3916a0e901d201537a632b91869bbf0e341c14d27908e20ec4228841005e349c9b84dd18ca619348c24db58c9e195432d92689b6703dc9ee4d8b8cf20b1a6c4c2d32b7135de01c936a9aeb14445534d6f85b24bd2385c2d10e1535ae2aa8580995f1c8c3a64ae595ca40dc80682d3202d2b96572915505b2448a572c2d105be467a564c94108f52b0e65783e7187929a65348ac915ca0c9c5614ac986620c8c5644a6994f229841958a689acb0b7c35c4d63a032358c16c82df2255358e8ba82d123711ae601b86b89abb010c9b54d5986c2205a6a4c0a91d990a5e01c8edf28820a5a63ec76d1e75254e63e89529a830a1c14d802e92a7279c4a94d2f8296141245dc8bb18a9349e0a587409a171db42904c0f828a060a605cdb50ab6303a45dc3e71a1d069e0d388bb181506d606c81b4995b4ea4656938287131ddc9e6838899eb10c42324c7d93ce097c12c8bae98bb31f41f483ed18b931f66bb83e718f9330e493897e853f215c2ac829f147120562e2881498c7046ca774c5b82fe08924bdc17f12f52fe6426855f268d2f960aa81ac97c316cc9734093812651b25d0c5d110312e5e2b68608970320ec41985d12c892df613386048d3f215c3ba85590d3d15c62b894c096f71ddc52b4b7796fa2dec5bb4b7d96fa0cb41948d8496fb356419a8d6296f72df41958b9696672ccc5bd8d8b065235925bdcb7b1ab92cce5c08ba096632f945f08b3306562cc25f2cbf916760ca45f24b8196f62e020f8c84103e2062a613c1470a41301e3878f1497ef20ec4209622861f03c41874bad8b6652b25b9c279280d2d7ea7e891c96ab09848144ab5808a010487d4ab390b2107a554cc631ade0fac6c44aa7828e060a551cc27154a2a8c6104aa58abe15746e84aa38ab23052548c53f08cd2a360a88554951719dc22f4a8781f2130a52bc8591ae92806ae1870f0e1a4a424fec7750eee35aa4f3c26704b609845d44967a3ce0c1c8df46ef84721bba4a9cbf704aa318a491c653268923ce05d80b904a11ac635882fe91771564603488d804e060a444c5190a1a39fa410c23729551cd612183e28e57157c3bd46f984722a32049c0932ae51b4e07c95028d4316bc0e692e68c2310d4aac8b188af716cc6618f908a77013c40f44458b861692154c3f9069e0aa219bc28b05120a34a7a409b872a0a72045c8bb18a901fe04583af011601fc3b3822680ff01fc04d8d26830b254c492409b8756022e19b809b030a022c03f948504e215e404e93c704920e1e0bc81c2866f0eb404541858136061404543178ae24db2117c4fb0e81071e13284cd0c09061603f83ad1a4d026e1d4808b80fe20cc0458185038e026ca9f89668137026c1178bda838f2f4c0c2c08b00fe20cc0c281c7062e54fc4a443178136354c117c27b062d071e69c818581160614a33809b00fe) (q (ReplayFast.packedGroup 6 0x1f5432380310bd217ac2f380551b9100263ea86470062002402ac5ed0bd2179c2b48d91160236e4581845108ba2fdc27d818a80131f54323844b006200242f685e90bd6179c5868dc91b2e2c2c6d885771ba61d1c02a883b031613d449c85a90486130a02ac5eb0bce1f546d88b0b0bda365c2f48dc9161a191c225803100124b34260824308a624e402a8f8b09ea169c35486448fab15b426a85730ada38242f685eb1b190156225800908c224e47b780551c31117626092cd0a7e117412185a90fa31f443ea864492871bac96646478c8e12042f589430bda35d24a1c647090215b42f685e7127b15a46c846478c8e135249dc0f9098d24e62308e191ede3f1c01c865727dd223642084bd0aa9191e2f485e70ad215b46dc45078032223226cc8630e31112e32385070012112c26c87050c9617b42f384d312b2257c4d789a708c238147d4861b0d7d191e004844b09b23d2422587051279141e004844b0e0a17b42f3864709a6141c4ae46478012112c7b184d98c963ae2225c0090896192c7ba89cd1fba17ac2f38437125621e44b08e8329ea3e3c7e5853f09aa3e2c2de850d1b6113562f485eb0bce37c46d7444b8896136426a8495092e00c43238f691e9e17b42f485e71f5a3be423f8947128626144ac85b509a61f6cb174647892a3d3c2f685e90bce1a5476284768ac7013c07244d5892a125c004864b006217b42f485e7086e53cc4958935126224b4083887912c2236c4c289591d0653d426986fb09aa3e947bf8f9b0b6e16d429f81e70fb61b4497a863908c2387c70594d1139203940278ea089ab3c94004444b889613643238e351e9e158c4a1893912b2135470284611f4d191e004864b1cf5112e004864b0bda179c721800909b212442f685e90bd6179c71a8f6912763d242308e0509aa255c4ae8961130a53d42db8f5d03ea14fc7318511089612046c6450792ea191a26cc00909b212542838f631e4a3e8226cc0090c9613647b18e41023253ca26cc0090c9627343238e3509b225ca26ac5ed0bce13527d6c5ed0bd217ac2f38de51c4650349698d950ada367a283c5ed0bce141c3234d9b8bda17ac2f38d9b1b2e21ac3044f938d56191226ac11709a93c9632585ed0bce50742f685e90bce000c23c8ec59f5a250a4a0c03f0ac6250421e4971a82210f24adc971138924ee741893b09b3256c2f685e70e1e046426c447f8bda17a405a86a308fd3a662f685e90bd6179c6e484511b3d22fe06b88be92c725644a1493d9d0624ec4ad85ed0bce134a272c023030500c62728031127a258c2488f4e92c7197c74c8f931edd24f60188f75001217b42f38f6f0e0a134c4ae89750c8e3d8c7b785ed0bce3dd438284d312ae21e47418f4912be269c4ac89af2b26186c7d484611c09191e2f585e72c2d13960188f6f006200242f685eb0bce13947b1879d0ac2141e4b9895b1d8913962f685e90bd6179c2838f5d0e4613947d689628a0f3da47e7862b0bda17ac2838e831e9214fc7928e1e8a0f191c7ba84951c6a17a42f3893d130a16dc0fa85071cc53f3e7b486471eea197c74c8f931e9d3e9e7418f489f2717b42f485e70e1e134c4ab895f126e269c23b861b1761141e31585071e9219ac32f8e991d0621e44d08bb08c8f17b42f3870509a625744c294e08063191c0184eb9a9de3ae27c5c5ed0bd61264792c4811aeb35d46c64eb98bda179c79246478c8e39ee2f685e71c873f3c21b4e1f8bd217ac2f385031be315cc6e44d758bda17ac2f385731b2d27362f585e70f3a10dcb1d856089db1c3c27645638bda17a47c940318062191c70c811b29e501562f685e90b2e3e9c4ef892b126e3fb423c8fe70156125c72140318012191c01885ed0bce015421b444b8bda17a42f585e71b1e36bc6dc81b188a215b42314055925a256438684d2806300c470f8e93125621e449a88db0bda17ac4e68e7b03620154037844a8363191c02293ef1f8e051c0248df11d2624c44c2892b126e18bc31685ed0bd217942f38eb9005e3f8c05284791f4e031c06185630b6e06c47eb81e71ae9158e749893112ea17ac2f38563033e028c16694489d7318bc316862b0bda17a40248515028e4e4c0178597014a11e47d34e1f9fce197c75c4031820e00c402a806f0bda17ac2f384d512ae21e4225c44b1f1500c608386470bda179c0188e1f08794fbe21e93ef29eb17a42f5872309c953ce2f685e709aa53bea0884368063010c01f80310c5e18b42f28df11c8639ec09181210282036401754e18bd2179ca7054e7817e00baa71c0bd005d53863f585b49ef702e405f92cc801300247bd4fed8bda17a434d84769d0717b42f595a68013002474180430bda179c7f6864d283b10f47e7c92d1f5b25647624f93815611e2792c70509a500260048f7a9d8b1c3c2694e49828e00ba70fd41109a900260048ec50cb617b42f38e9309da24b44ac84d50666511a276c5ed0bce5072004c5ed0bd217ac2f3828700a2538c7248fed0c9a538470f870f09a6255c4ac8879126e2584496843d0006001400484791f263eb4218806f017e00bc0a381451f9e3c9439684eca9c700fc2f685e7023213544ac892d298e3fb2a70c5ed0bce046c26a8959125a3b7c7f643438e5a0d0aa6ac07f063e5402a67c69b08f953061e294a70a794b5642d860291db0a0c4764bd184ce) (ReplayFast.packedGroup 6 0x106437a8848831b4e9c38d4009801207740f885ed0bd606342b68d8c831b00242b981dc801307740f885ed0bd2002449c85ed03e217a40ee934f1af6182c304827910de255c5c2400983ba00240c6862d0c5e19740fd8231046e08e41568609091620c441785a7045213f42a984a108da11642a642ad8b7a0772118c23103b907ee0ee81fb046316f430541fb83e217b40ee8445046e07ec24585bb18c907ee2f581dd088a07c42f68c6709fa16f4004818d03ba118c236806f0cba18bc3168609105e169c2a684a0831b077422281f1001217b42f5818d0c6607ec11c8231273a319a118d39d04530774276934f03e200243a188290bda08a441285eb1af236741f68d8d0b7618246cd886f046236620c6c1dd03e200242f685eb055a1cc4399818d1b1a16ec97e860a888b1704743418d80121cbc399873103ba1544120818c855b07740f880090bda17ac156844515d613bc57444458bd617b400481f103ba0ab421a81fb046e13b43e88645088a16eca8644ed90ca16fc3044445801207743b8886b27310ab60fd8237088a122c2dd8771055a3632245c5a5105e1822222c5bf10fd07ee38e860b196e201c2dd877083bb17b42f381f103ba36420f0c1e1135d07762f585e70bda07c46cb85690bd2367c27784ed08b22bc4577846d03f607840ee802f0092122a0fdc5eb0bce17b40f88d970bd2367c27781fb15e22bbc27684570fa211122a6c04729cd13b62f381f10bda17ac6cb893d08c5122e2e1852285df0fe411241fb8012198432e81fb1fce3dd42768ebe83f71c340f880090cba17b42f387171b4907c60f8848b03f60024177931f100e170c3d88770890f21a4431877085df0bbc0f881fb001219742368833105e120477f92cd093a03e407e94f885df0bbc0f881fb106620bc00485eb0bce4c7c24085190982121c29f8db088bb11742c042ef9c1207c2118c70d0fea2aca0f8c54f03f620cc41880090e8620ac2f48229046220942f585e703e2372422887d50ae2131c2ab8c1b01f23bb408d8b9883e3153c0fd854d10e621943c980090e8607c42ab836105dd07c62f581fb10de17a42a68dcb0e1a0024323865d03e1191e2f585e9160e2c240fd88650a9e1e4c245883300121dc4a2d85cf0de6191ca55454f83f6153c2f485eb0bce37244358dcc8a9f15340fd8833001217a42f38ddd0f5e4ea22a6c1fb0ada1f5226ac2790c150bbe41585e9045220942f58dcf1b0637342a782ee8917122c26a854c8a9f17a42f583e507da0fa463a92a31ae115362f585e900121d6c6d744d583f60024399883310621176228845c8917002439981fb106620bc24084878982153c966445d88ba131a0fdc4870012122c0fd85190bce34d20fdd4a503f5122e0fd8451090e07ec24585e90bce36e4246c56908c5122e0fd848108a2112a0fdc48d090e179c2f58db116162c342f48dc9001213540fd8481093219740c594cb091513562f485e70bd6372424085e90bce17ac6e484530895122e3e886450916169a246c4870bd6179c6d885e90b863722243c4870b9e12342f485eb1c1236ba246c56d0e3a08e411d940a890f2e5c3048e0909a907c63878fe6823f078c3eb83de806310cc32e8f92801300240f8848d27321e1c24681f1001200c42f68831105e047c2a6895d139a182c11b82390b4e16949ce84fb15d2121a4e6c1f10b7a12324aec5bb29ee08e430547d5906620c49bd4787801212349a781f10bda17ac2a68d8d1af216ec304860b10de09e46cc8335170515362468e0903e112363ea81f1001217ac2f3848d0a9a11444ae8db08a9b12343ea80090bd6179c2a68db103e200244ae448d8faa07c400480310bca17ac2f38435139a11943c38b0b1b6213dc27a818b0982131c246859f0b2e08ec12694b30a51273621a87d503e200c42f585e708a2114c5858db10fa213d40c5864509164b3412185c30b4d1e1e27d84ef16021e1a4d7c1dd005d121e24386448fab17b42f385eb1b2e07c400495d10fa925762e185208fab17b42f38d908f0f062c26084c709160924a2c86448a9f090c25f85a883e300242f685e90bd6179c0f887871b92367c74c854d8a9e15341248841098d1e1e2f585e90f0e2572156ccb70f060ab23c3c7870fa925d6a31841e8fab00240f885510472182c2a685cf08a21f523c3c0090bda17a441888410c121c7411d8787259a24e62e78d8e8f0f00240f888310e3a08e42a784310c121e2c3c380310b9e17a43ea8afd0c8d07c62f589390bd207c44aec00912ba36bc4378dcb269e360c2e7860b04f20cd45ca495d8bd217ac18a8dae927300240f8893908a225743ea45d590ca1754304497390ca4f324aec5ed001207c449c84510bd2516c13c8b85269e35ec18a886f12af0cd46d049399272516c11c855310620c5249cc5ed0bd224e411c823b0aa621042638d8e92731c7441888330aa64db43ea46f38bda17a42f5823904764e746ca84530de6131a3eac5ed0bd2363a0f8c5e70bd22c442f68d9f0bd6372421a800900623a646dc81f1098e0924a2c936310821e1c26086478906191222ec2490aa9112e26084c3107652f202ac1e3287900263ea86470bda17ac2f38009089601546cb8d911b5213bc2e2961280ab112c00487d50c8e17ac2f38055161a2c2c6d88dd50b8a5334a0940558062191c3ea80548897))) (q (ReplayFast.packedGroup 6 0x33c3b480a52a0203dca6a4bfd863e4b5c5fbc10b155d2e6647d82d7172e55845ca906f007e10e449a889f0232033c0558bfc91f72e5c5ca91310c9a10dc4958935125a4b1c44f89591732448c8989561001e38a45ca82cd11f6447c5fb9063007e046425380cf03f202ac8978bfd89222e125fbc0472a0a02f4a6a8243179308ec07b94b1112a207a47dcb952ac211848e0868d20c62f2419288fb092a2e125e4d1310e1e2f2426d4b9986e62e625e4c5f9092e44ba5cccb9717311a3601f868c97332e54898864d226a10dc49889ab08c247043ce892d13465584387868b0c3a1d2a5cbd5a917290bf635682fc972b2e5489282d722c92e5616e82cf23552e165c282dd059e46c25c2d16f05ae44a25c1c657277d2c4616b906e961710c422b94b70c892c1e11d831e95fb10c422b819515f92c0e3928344960319348ab4afd8aa213fc3224aeb8c9a19b49f54ae990de1d8a37ac03f02321bd2564c16f28812ace3998030939b49f49ba91b4935f4d3c66a4971925a24bc4aec9a31362466434744a78c9a0464253495783d604d40b1493d8232429a49cc83110821c6a46fc3bf1d620bca17ecc7705fa030418f4895892e08823f3cecb26711da65b7934f16c919c602193d28cc345c4387917c8cab512492a46478aba06248f1908e8b171bac545451781ee0c7a273c0f9128513863568de4855f1f1c157415fa7a2057a0cdc78f033511f6228893a8813191c9da43c98cc20a82156c30705590e0615c831e86ff061caee940086fb1b0c95b88e686cb072c1f58200856316c43b442af84b616bc96a949f0b250a3e32a82cf060e1c345fe424580c60abc1b7837d1e360d9473882b1019a0a3c7ed95971e0a105411e82451e6e08740f98f3a86fb0d74157436586ea0aba158c2af06ea0abc1bb83651e3639c409b828f1fb60abcacb8f0505623cdc1df8e3f272e3f8439282e9068a3f54709932f12050ac61b782af9d523ab2147c2af1fc20a3c78d836b07920d92147c2af1fc20a3c1bb8eac851f0a3c96388d12bf10a3e1588f05055e3f841478ead1d7a0df479b428f85623c143298045260623544d88381019a0a3c15982af1fc238941bf8f37077e1fc446f88e71fa63f147cf85970a2d0e0671f838107933ab401f86530533527414c43819c7e00fc1588f05055e3f841e4837d1e6e07cc1c08e70879338a4ac88895258e0da61838eda85630ac401f8e511c7d0ac61588f3708321054ae38f9f055e3f8432983691ca238fc1e483811d590f26055869b05324c5446888d9126e227423e80d30b060fac28b88df1f890da61588f3708321054ae38f9f1ce239443298e3f015607cc27342b1855e0dcc7f042af8ca610a420a8419055e3c14ae38f9f0d36394471f803f087602ac4958935126224dc45789ab08fa57d41b48e7112c21a6c71482811bda10241588f1b1dca3f14391813909d232bc2c584e1119e1d2c0b08775211e1f9c33895c4856304bc1408725026e233c43b82b113c10da646d8e2905020a6475683691e361c94467866d1fa90abe49c869d0ca637b471484091ce224f421d95a907923ab41578f1a927b39c434e86531bda38a420483651e364bbc1e4c1370e4a010c2148281125624d4498812f119e22bc02f89ab13c20d1433889bf02c21d2c3a681cb07920954ad24939ab523ab43298e29127a10f418392c3258e26b449c493d925e26c449cc69d25820dec79b42af8d3a194c2148e2905020da477283651ce23f1401f80a9087604e4391892b10ee4b1c46782af1db523a62f994869147218c366931890d7218cb1e483f8e720d6238cc0f7186a21bcab784970e3120ae0248e489053103c0c388c4904b1e241a583928b2b180ca4f8594900f0b643d346418fa619023fdc27725b51fd61fb84248f5f016c3c3c64d26890b16162871a8ec701fc38d4343827e0d0a0e4c1c904a11d4e24d8b4f09411cc6329864d0cae4a62397c64d1bd11c76037948f0a960942253c4a701a11bd64b884da8de70a2c99b4647a5d24aa230ac41910de1bb44244613a91e0872156d2b5056908c601d81f301a5018e03182311ca2105497c423180c63bdcaeb82311e520dc41188f291ee60dbc74b9355056508c620c841519c6104c672883f106e0f941f483bf19e635647884063882a08f412284190826018c1f295971dee575c6728ce3077e0f9c7888c4306be325c1b240639c52018c70182d500b63ca4acb95d71dee0dbc74b803706e20ab4159406380f63ca430a836f1e52565caeb841908263bdc6728f4d0c263db47148e97007a2e441b9823111a2235c7bc8063258e26ac178861f2c3e0eb41d78bc92bee33c230ac36f06e20aca309ce291eda0b5cacb95d7083231fa118cef71c52575c16782308ae3187c30e8e4d0d161d148df45318ae2385c2988eb305d2184c25085311d664cf431489810931184e2988eb30ae2385c2e0c04b05d23b322b8c5311d660d8c01a857100263edc170811b010a224449a8edf1ed516fe14180a910ed161ea5c89de8ae317cc2fa805b00ba161a2a9cac91d2514c629880128a9f3d849e08cae8a631e7c7b58fb7008a2cda276c8510ff5122e3af8cb8888b1c8c27542ad815208c611886150c2623a41784231852a08c4468861b258e0bc2118c8a3052908a6020853083f716cc12d94de83e31d8c3a9864483bb) (q (ReplayFast.packedGroup 6 0x1bc143804b005e1c5ca4082e919351536025821b005d147e145806f0862011ca7143698ae2051438386490e2e005423085950cda1a3c4d389a512be26c42a6828b06d245748b0851f1eaa456a2a6c015028a1c1c2b885950c9219b434789a1258e4ac4178836922710bc6183869d1cce002c178451fa2ba01bc218854d20ce4c0435f811922721a5426d84d7019217e4251802f22c6123c04c85c3198d0da60a280150e0e19242b885950cda1a3c4d289b113424b1c037844108620a1c025802f014a0da42a680bd257a1abc7aa95a30a3d1abe927821123b10da638386490cda1a3c4d289b113424b1c357909506d247640649305249d1abe10d87070c9219b434789a513623d544d488f9134e257c44e8fbb0d3a41f408c86c109ae136c19d833d01a239a41f68cc312a91656324846100de10c48d391a9224a0a1c025802f0b2a1a4c4d289b11eaa4694064918b0d3a3eea2cac79d0ed115c60a287070c9200542b883d1052915c60a287070c92005423080410526234c4d186930d1e19b48d490bf0f3a0de48d7451f808e01bc218854d005e02f48eb43d191aa25744694145802a11040a28db507a2511c92c926921360464386803d1f0a226446c88d52b5a257c47b89b109ae0cec19e86c11cd206144ec43d1828a00540378431008e147c017828b07a1147e05e83d187a249648d59269051e47721e8cdb5288d0a9e855870d2145051600a8431028a0a1c02583c9086201bc143804b005e0f4423082a714021c5c00a8c9d0a3e027404f8bb513764d3c64c83ab1105147e38b82e91fdd0f4606480bd09390f269d983c780fe0c7a153c2a7086201bc143804b005e1c5c00a8461192234dc5b8807f01422f6c12e83c7017a520405f80b919de4b341948ef51a5a347c26695b6878f127425084850912176c23785ab0bba173c6968d471aaa31546a681cd0f7e2144266859486af24f493e42a7813e051e38b80151921051638b806f0862459479c91851ba210dc49789b10d7e4c040a2869b227e0254153916e828b45d403784310d7e4c0434d913f22de0a2c064854d005e41bc04c811916b50056037843106ae0f24ab08b951ba210e438683d10ae20b3c21b8935125a24bc44f8959136205140218015028e0f1c00c804720de0464b05929b0d7e135c5c291830d2a128c2e1848e878f10e46e8962726022e1489f82a78516032401741478e2e051a00ac3c9172a05141ab8dd10262579c00a419588be18c424741478e1a34da00ac0270262006c1e48b95028a010cab083570872374423091c107a215c41678437125a256449a82810e1a10a40048717059a01bc051810709b6135c2fb85f90946460c0a383c71b8e06545cc815109fa066c6dd8d69054a0a9c6b0801501ee11cc18f86af1709051e0988b95008605546e88437126226ac4958961025e24d475a91c12742156c0a384dd02a2144c27984f7228a461c48b8dca828f45ec292958306c245120a2c3c9172a55841ab84391ba211848e083d10ae20b3c21b892f136224b44ac892b12c23adc009870d0e2e0b340378431217201240db80a3020e136c2fb85f92306051c8bd851f028a4514ac1852b02de0f1a28fd0b9117e147c8c392ff06e2455245fcb05030600bcaab88be828f012421881470a2a2a9c58283c704d6555c38e457187a20f245cb913087a30f24ab0835708721c345ca8dd108c2470416b82dd0ae244d41e8836106e6010c4949121224624ac49a892f026e04bc45789b11ae115c6386879d0ae110e621c82d705ba44ca21cd185059e471a1e4c357079210e447d926906ea0ddc1b7835d22324a649238f5b243123ee1ab83c9087223ec63a836f1aea0ddc9424d758e1a10dc4958935125e04bc45789b106ea0ddc1ae911b2492486c02181371ae3058c35f86c107d6356630f834498eb11841ab83c911f610e4037804b06ea0dbc1ae8c750e1a10dc49789b1125a256416692ff1b8243cc8f980430e4a4efc9b5819f0abe028c08384da98eb48e488792090fda010c39293c291f710e447d92590e1a0dbc1ae922923fa1d3e3f68725192e1d3221cc4390ca6194447d4439a4d20ddc39843c986ae0b5c1e486490c9a46b21e4c35705ae31d41b784610e9e23ec21c8429008610f44958935125e227c4d88d27079246f48d1835d18ce465498095932c4e41ec09b918d0c36187c8d980bf183d0f2602582cd0791349e1bb91ca98eb1c3c38391ba8e9f1d0c16b874f0f3a31d48d491c30fda32de8dc86c08e9f0b5c3a791ad06ea0d7486291a123251d3e16b8571232e1fb43a78c979ada1b022b8c4370ae24f2a63ac2d723461e746e04c67823207cc0684c658bb614a25e4c9ad1f752e663c1855091f71da416b837724d51da61bb91ae88730ddc1ba90c687a30f4421c82dd21620de489a443987a2430c1bc91c887a30b5c16790b906f2461a1abc2cd1b8623ec5cb82d7059a11848e0956108720d5c89f830700fe0c6c24b91830bf233b49a7860910de26ea1abc0471d6e004c03784310516541405e84e1005e076c1e88bc903b62ff418f938302160d5c9b843d1886201bc023828b017a1384a8289c107a21da45fe831f101e042c693476989c2541407b868d87f2207a21cc8fb05ae2e5c5ca956108c24704837803f023210e449a892d113e2564346913f1732460c2fc84db0662) (ReplayFast.packedGroup 6 0x1c5c230844100f6042c5ed8d1f0cfe394c12f92e9073634fc088c6471aa5026e04d80bb8e3a02ecad48f388137026c0b8871700de044402481b701460b9ca6c814708c21c5c08881b700de012405182e7021608ec101860a828f2dc43628d4c8223044400a867f1ca60e540888717059a0a7208ecb5f131d044638b811105ce3242088c09b02e20c1405d889908c211040a38369113245f48c290b922ca010c9ab9627126a24b4497916f11f225644d8833b06721afc360811d0232044434b885320de124c0c29182828f0c14a23814721fe49a4930804117560a5446c88d512be23dc4d8833b0d7e1b0408e811902221a6c34b8853213649442499263030b17e43f884d3083e061425d4147a88e051c1e882950002010485f866d11ba399a0a3d1ad0452440204dc0bb01360b341738769028d08a63368228828f05c418280bb1132051ca2391a724b219b42b8868e828f02ec44c836922e9026e05d809b002a1da40a3409b8cfe394c38b809a85f30be43789404821705c4015846100de0514a6c831f10822a2c378810b15f90e9665e84cd19a905c605d81711e721c7448b80151132511a0b8c917028a006c00a871700de0e94050809d02e10e9648b81450036005438b846100de0e943be80a312aa33549a783b3077525562308717122e00543be8bc312520e94652844100f62554667855b0dc1255648b80150e2e1df41d2806f028a326c2308451197a1b8c4dd8bc31252006c051807b0fbe0eac66d47df8bce2f0c6528187081e157c42b8777035e3bb4a8a88b1116a33744cc898d0fbe47123bec3a70e2e027c82a46e18efa06248f186e0874b245c0a2871708c2110403d894d12aa027c1ce83a516ee2ccc598864704be09745bf495588c2245c0a2894d002a1c5c220807b1786333c494839b0c8e336a4a6c19b02a24ba249ecbc319b6191c1a4819b199d24a612f8261135e32d248bc2e71e1d23ee3058609047620cc96748bf9e7256a438e402b851200ac0a248999b6a37448b3864922c91da679c8db5288e1c7638e870f2b811c7692c870d24d11a4eadd8bda8bfb348496f8d528177012c38b806f05d202ec05182a787520a7205dc5fd0176057603f9404817717f407b82e90ed219fca99815d025609e4954839501764cfc04e804b050e1184037807b25ca0dbc1ba82a1073618a4153833114022f3c690855f1a390a9e07b812b04f209ac1298ef10cfe4d4c95481070e2e11042188bdb1a9a0f249da84c51546128ca6980c92a5200bc0a984dd04fe0a9c63c8dd907da36121e4c45125d2128424e85972bf90a9e8469237244a490426b864d28223d8213fc1890ab606bc987853882bb01bc33f935301ee1064025828708c210c409188f304a200bc0a781db29a6102205dc06f0ed219fc9a982e9267e4aa404e85fd08c20e6c13f8a0101764ed434992d316e609e4249860a81770ddc1748769267e4aa41c285fd00de19fc9a9827f08c228041ba95bf02ba0dbc7f5839b2a6603dc04e841900960a1c21892e90e3a0a9c0a58251025602ec01742a7824609e415381f3187630fc2af8ba284ff0e6c1b7837501ee10641bb82e90e2e1184220807b196a336c1e4825f0c8e333c974871d187a220c66e827f103a50142d5851f046e09e4a948cd51586157c994451f8296147c095471d80960a1c218826b0e39220e97484dd04be263c66389250a5252ec48d85ab297e334a0aec70f0e0e4a1c0ae920a8ed317f4357c0f7078d17f6174804b0bfa0a8234cc4f30a491a4e5de8d8082e3028c1d481708bfb0ba438b8fef05d21c5c4dd806f0c4e4d4c31482e91e1e0514013801506ee1184209934f04ee0dd41ae83ab0bfa090c12480f90242054c22f84fd286117f604e87171592331c80c8a008793027c04e8bc286d305140138131002a118422083c906d20464349916722c24494336868f1342269c4d489a512c222744af88f91362034426d84d7067a0cecac98f550d8216cc2fe84a307da39a434a869922b6458c4a6848f1372160c2cb87f7088a457a349c4370d2624b489989a326e90f268ae903122550da60a280270e2e00542308369086e459c8b0912520ce19b434789a513620f248b185f90d821fc48a589c11a6e516c6a643c98d1e26944d88f550926456a1b4c92d13461a3c33689712265051600a814506d21934357870f079225c421b43c9828a1abc38783c906d2193400a8769226619b434789a712663d84838851f22820c1c8ab4769828a56ac1b446af879205141b4864d002a1abc8bb80452b1d1abe32680150e0e317c895866d0d1e26844d392c7256224cc178913b0a3e3d8483443c987920da40a280150c9a10dc38389708d271c1c32689711ec1153633d878308bd0f26218806f050e012c017814506d2193400a8461079246ec93f866d0d261a444d089a7256224cc2a680bd23ca0c1c8c446938f3a0ddc943454d8c9a3d8485243c9828a0da4326801508c21c3c1e491c30a9a3934349454d8f3a349a1e4c1450e1e0da400a864d20610da60a2806f08620da48d6925b0cda0f248ef828b0a3e42742ca854d22cd16565d8947f17210f260a28369235a19b492d8015060e0f248b38db5176215c64d089a92562236c965829487930da48d68307028a496c3878717002a10c4143804b0ae2427408c83c91936027c5bc45718862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c13b812b1c72555c157894d07a10abe04d801502d20da404b82730826059c37c8ef104ee38e465e935f19361b8c230934f19aa02745e1892919b601ec3ef427382fa118404d8015012e02741b48169178624a466d8a77012a01bc03d84410862191c66785f30776105c49e819b2aae0d7c1b080bb097505f604d809702d254540bbc2af137505a601586cd01360054649809b002a025c230956b005601fca328c8f013a2ecc130871b10621b1ca48809500f611042188a590c8e042c645904d15fa555a07dc55f030e549a04bc16706d2026c00a846101f6025c025816900fe1c6ca32886f290a324c1828b4d1766323c2af83570a3e193c2628119212e455c83b41699786336c5ad829d27563fbc9a7830529b2335465e855f099a0d5c28f9437214103ee1b4809b002a11840be80fb19aa4d3c14e40fb813600541b4817d00de028c0b3802b08c209cc5ad8cdb14ee10c42628559199e331c03f8fef063e536c18d945701f605a40bb86ad0a46197440686d0898b0d5c85092550c9a00fcb1689cc84e7026c00a836902fa2d6c2668cbd29b23fba0bec02b0136005403780a30afa324c0b38461086252443638dc300fe1c6ca328831290a5364abb94db15fa05f45a6418f8ef62cfa0becc8f190e322c26685590caa147a0b3c18f00de011c26280a3013600ac218807f0e36519441a8863290a2ff4a40831b2aee090c11d824929f213840b383f902f9063e0378047098a028c1b4809b002a00ac2188a77053a01fc7f78273063e52040c7831b0486093ca7c86ad092e059ca758220898b026c09083c7013a011c00a846100de10c403f84c513761c6c41a883710c626ecab58a59021602ec1dd44c580fe02741b4809b002a11849a794651786336c66a83690136005403f946508c200ac04e8121078e4d3c26283e52a2a026c00a8cdd0cc2038461e46618abe098442b80cd00f62fe42bd898d045622d4a9344c5aa0a4d74a498cdd1786336c64d8cd501c2125c2af8c3d0b66259a1b4c09b098a1abc262809d06d2026c00a802b08c2370ca9b934f191e324c2af8661289249543879260898b1bec7f78369013600ac262886700fe0c7c18d823b0fea0bf2262c6fb28e20da41ca84c5013653642308369269e1bec00a802b00de01ec218807f17fa0c6cabb80fb0d5a1b4432e8735012e536c644817782ee1a6239acbb3191e321c4c38c808e572c1c21245f984720924a3d8424898b026ca6c86fb005601bc1e8d2f708bd0da604d86fb28de0abe357829c82fb225430941458bc61d4a04dd2a907324aa41ca8461255217e4974854b08a2131478786ed0e3621bc418886910c601bc04d80a3008e4e8c9ca814507a205f415794f7080e377c289875282fb11842628f0f00de026c0518047272a05141e8802b06d231dc9f98243047605f2362d32916dd0da678786ed0e3621bc43486fb06d117e678781450ae3534c9da451fa0d645c2262c09b053912ee66e8cb5110630f20a2d2a901360e5414e92a9072a0e6c1c8867f2a6601bc04d834709764e8c9ca93531e1e00ac23086ed1fd2185454b827d055e051439a92ce828b19fcad882890d5a0c44128814507a613146ef865d161512ee1cc92a887a301bc954809b00320e6405143c9a6e2191435692ce828b051455984910a450da6787836928be34da1b4c07f1e1e4aa443d829d0e3620bc1b493b5152e534a1b4c45116d20d5c644832f05ba345468e84cd22e10abe787809b055e1bb438d945f10c621ec1b4810b065e345a1b4cb751a6a2d943bd8b4085f319743998486855f026c088c29d072a4aa205dd48f04d6094409580d72555026e015809f1e1e03dc954809d00de19fc9a995b10512118403d933f2a660e4404d802700fe501463b81db04a2094c13b827904d602ec9da84c50222054c5599445028a1e041f2945510920e6c43a93e110f608a669a82032652345a101d52d1a7506162cb85e2828b12442944111804e3c3c954807f280a31dc1cd81db267e1104a94816f06e20f7c7f4810b1a2e0cc469f811117b502ee037867f26a6027ca998f0f01ee56c404d802b004e118403f940518ee076c128826b024609e405d411d8d4e1ab4a0240bb804e114495492e909fa2d3c0a784f31e1e01fca028c77288a178c24d409b813e3c3c04a806f0cfe4d4c1448431005e01fca028ecb019213149af8461013e4aa49748f0f086201bc04a8289005e0be41c8867f2a6600ac6e180f7013a4d4cad8940505da0bd428f825304f209ac97484dd08a21adc05d809b27be52b44258863023a312468e8d07179e3484691855f07d62eb208ec407030a05145ef8ba5023a2f320c2caa918a634346a88b5f083d05160a28c5718b2311c2af83e902e3454cad49224828b051443d86cb161505163bd8d3b1a2653dc1f38d4b0b5e4ca2085cbb3191e32146168c930e56325205dc0bb0662323c6438c83185a132c1f38c8917a253dc64640bb9892347468a8d070996072c68b94f7055e346a04dcd0f18aa347c6a683e7039625fc69b891d29ee243ca138d46805711840378431005605c404d8095028a05c404d80f7021605c404d86430176027438b844100f619fc729839b17b6347c0c28d5304be191c69f84f31a6d05160a2802f0cfe394c17c935300fe501476580c9079213120c2c1710136190c05d80f7013a) (ReplayFast.packedGroup 6 0xdae3d18a390eee25320fec7df13aa275c4c889271c56107c30883e715c107ae1b581eb003e29040fdc7df0ef507ae0fe836b060621443a185f70fbe10cc21a81fb0b42180c0f58a9313ce4ec44c6898b132a27444dc89270cde294c58b83ed0fed19be3ef898f0cdd07ae21a84330b4221443a185e70fbe07ac43886a7146a28a450c8a2114621efc71584110db626244cc8777072a288a353c43502aa148c428863f0c5a18ec31a88b90fbe0984300898d13a228e43d18777072a10fe2b48ad083d729043a1843f143e0f9442881eb26b20e9c3ef93910f761a9c4fd8a6101d2104497346a7a7221eec3ef82610c02263445a86a7140a02040d746a788221f7c1308601131a27443a193910f764b9c07380e901e2285450487a50d4e1a2450947bb8342410c1bb95a9202107ee2fb81fb0b46180c50f863f0c5a18ec31a88b910a21d0c3ef82610c0226344e887a30ce71dd43bb80b28cdf1e8c2cec431086a1dd43bb889483f720ec3dc883910a2179c2188433086a071412082430aaa13240fd85b31432294c5218a4b1492098420881890eea14720fdc431107210d41208555046e20bc3dc87430fbe07ec2ce8a9327620fb44c68a531496274451c459d87ca009431a8377072a0e9c165935929064e4433c89fb147a29842ce83eb14cd16762fb8433086a015419688dc8a3b1b8c761443f886610d40fd87b90f821efc3dd85a115ba2c5c5268a2907e64d2c0ab9227246648fc46484ea86d71d0c2ee843f0b3a21443ef863f0c5a18ec31a8a95154209843df8601131626e43f986b7110507f618181fd02fe0daa21fc59d0b5a2a821b5c59d06ee2a842d68a1b21f90c0e28c875083fb1d4428e837303f907ee3ef81fb29be098450c41fd90a217dc2188433086a07f487490e71cb643b487885b30efa28642d185a104c20714120824310721ee441d85550992292c2568a4883fb21443a185f70bce1f7c2188433086a2734301911321fa442488281fd077a0dac50c8a4d04c21efc3008989131626e418187f286d710c48828433221243f421a911310a21d0c2f387df04b618044c4898b13720c0c3f987bf15410c0e73a87e30d36194cad490b706d64374142897d0cde19cc4cc41fd8bee180c87e88510e861f7c014863b145e28945238add04c207341f68e2b003e262c18188bd137243440fe843f135d28be2fb860321fa00a431d83e9003e0c0c86883bf21ba0dac50dd5a9216d273642887df086210cc21a80550b46168412088390aaa286c1f58a1914a627345254a1b90a21f7c56f8a2515b627363ba818904c253a24e0c1790a45239e39688e6935f1fcc3e087bf15b926962058411003e2b1a4c3caf10e762b1a4b8c4cb0db240523fbc7bf10a61fda4b3c92713b1239e09f83bf068a4abc4734929819a24a24afcb8d086d257642886a092ab195c9a2494d95ae3d9c587493d881e104455f491f81e21a82450c43108662a1a2c6c6cd08661632441c43309311f7e2ab87518862118a330c4310866198200fc01f0c862a4a38cc6ed0e31180e3be888314a917e604f84668b1b176c24c401f95261d4400f893d28be25345208a030b560ffc1d5818704ba067c20783850e76009431a8431086610d49b093bd123e0e9c418882f10660b24b0485f9063e155407387df0bce228430189891296221c2c68a7925262ca22c6c33314d629bc5388a7b283616344cb494d94060ea451883a70666286a49ec01f1526280c1ca8a4504da0ffc1d38a650666520c56a43c787220b2200fca93078e517c0f38029003e0394316863b0da224a6219849c878f2a4c1d38867004a18d42008395084a0b2411d83c691ab3b3c16f8f088ea32a4c46a8750923f247c591885b1651247e42a8857163d1f7e53a8b23163e28bc3ef8b0c922f15a43c848dd94f22c5458f85ad0cf123561d380250c6a23541ca82c891ab00a45c7824304da18ecb0683ff1cb220cc95183010635220e4418b24914313342688af6912b29147b38a4a910716bc58c47f590aa1f7e344943e8f0310cc21a961287ef219c1fb88a127051df63be85b10b662c4a3beca4f0b5a29323b4c17f0a4d1d46014801f0866039424d473b8dee10c4219810309911cd639a832f0646281239ac9fb06522982353c43108661bac26446618dd613022cec1d90b4508b61168a028a9b09a40b982208a3f074c0b58220898b1cec28144bb8eea551c23487a287a309b41ff822084c709845fc953b280105f65a68c85191e30b464a826302f90ede95494d886d331241978b4086af176c29342afa88a534a139c65d0791024e1f5809283bb504426b4169a2aa0b5c89140c78382470204dc3e92ae5025e063848e80df01bc1678b1080df41e416e906280571b8c75d401d8b3a149a00ac02b012e118400e88690e3621043db865d0d4e10c404d80150dd21bb403787550c8901be52f83ab1dc10076139809702d2218404d802b08c201bc21894d90a9a32e43a8865d0ffa203c15783b726ba1094051823b047e00740ee83c8855f00ac230809701360a74a6480f706ae0c7a0b4c09b02d209cc157829c86af210441986a70f6e19743aa8caa855f00ac07b8bfc84e705a44dd417d8b66263c1f69271123d05a61d5809682cf1a9c3548848812f026c00a802b08c201bc218836902ce025c04a8ef10df205a453b817d04e6)) (q (ReplayFast.packedGroup 6 0x4ec209ac3e9265102ce2f6851c800f001c54d4055886217e2003c00703d500b64b0958280530984a3c4007800e01542b485db086a342c02a4007800e2a7a00fc64d1f0219ac9db4007800e15e402a84350bb62702003c0070c7e18b431d86351529001e1b58055087e1f7c21a81890eda001c5268255003e22c44c48603087e1f7c2d585d1238a2c4a00fc055087e0dac0038a4d04aa06242f5890712d200a400f8aed0e762b142088887038a072c56e94452a524fec569401faa8e1db421f8435005a007c589402d8fb61f7c016843f0996163458a402d90ae09540c49479053e1a7c0ab84450c9625844e18cae8053423caa38055087e001c4fa836b149a06243ba85eb0fb608cc0148b1310ae00b4abf898d132222d40598aed09662674394858924ea05540ab815881671cec45081fd158900b60738431086612ac2618aec80531db421a801f8ba215cc290400780aa1db40c4836b0eea17ac3ef843108660c0c003813504ba007c20588592bee06bc32383e5116222d448381c710ca17445c088190f721f3c4cd8029110e039c25984c915b20f9c5244029839a12a200fc25d03121f7c3f48a930802219c209801f04ba1db40c485eb0a5610fc0168025005210d448380b3038f293c4d28a0f039a071c4434135800e0c0c02a857b03121dd42f587db0fbe216412f81af1dda191c96c88b1116a22dc325866b12d2551c26f8caf138627144d589a303ca19ac205841b084e57bc16681350ea2072446787c313361b742b98af083cb216420587750bd6109c381899d0ea21f0c31281c98ae627da003c30306d61dd42f580550fb61f7c2138357116222dc4b489d52a8e423c26f805d0392041c2bd840b10b21e8c3d382e10c9619ac225874d1386272c4e2888f13460214af780070db2233c3e1899c839325a4aa384df211e1f7c03d8cf50eea1f6c0e488590f461e9c170864b0e9a27144d195ef066a15cc50741c984ba241c3b681890bd614ac21f802d004a00a421a801f1526104c43384010bbe02ce2f785d104f6149c40c83950f9e24f40f280b303920744a544357860601543b6818906d61f7c21a85a304ba0d5c54985df0ba2180e5f285268bbf283c04083a714e90d5e3b687df086a0d5a2d1c7df00aa1db40c484350af60d5e717815506ad15ee02a951515250c0e0c4836b086215ec450830308ce16263ef807b2a4d0c0e1308857031217ac3ef88b1116a25a44c69547211e4714abf8e2b0b120c0c52484ab112516769eb91c48af70dac02a826110ae06243ef857b02aa51e42ce89f909a21634528459d84c2215c0c487df27b238aa2bdc76d086a0d5a254c1c503a2291ca949445067e500452243038816104400f8a4282b3018413081890eea109c181829f0d3e0564325844b28a21d32225c64b2bc6274a21fc5c50f010e062b9897286d701542ef84350eda1da2181c7df086a215c13094e9035a1d0c45a8527131a16ac8e2425d84aa09744fc41ff83962f820fdc0f7070104d6218873b1dd229a202ac7510af2015409a863f0c5a18ec31a87e4839f0fe4a6b41c781d603a44c341358ae61d42059c41b003e2b041ca83a7159a299c152953480ab287c55e8135038e02cc0fd8a9300aa073c58b41fd81d2282a0e7c7df0b66214412d8601131a274448488b5072a2b4ca9a80fb01aa0b641d38a7080ab1f7c2d9885104b618044c588bd086210cc21a80550b86149c2d185a102aa0714120883903fe15541f5821915b502ce3ef80b30ef62a4a059c0b307ca16cc42887df04b618044c589b90f7e1fe435b81cd125215ea059c41b003e16cc3df8851039a07ac05987df0b66214412d86011322179c20d801f1406073ca498aac83d718fc316863b0c6a22e2059c7df04b618044ca85e714fe104407492e71052062405941cf94fe104436d8673133904d60e38435026a07ac50c4135838e10d409a81eb14a504d61308abd10a2071c2fb85e70fbe10c42198435026a22c445a8969131a55fc30085ab0a4e05fc2ce877d00aa168c2d0844b148e090441c8a492af61554254908f149504d655e81c7086210d409a8f6703d61f7c2188a4b0312526ca93413584c221443ef8435039e149c2d58601131a274409a80fb0bba29120e7c7df02aa05fc0d68187148904d613088510bce1f7c2138435121204d40e781fd030e1ddca0080d52a6a06b43d18285026e192c16c866d00b6055401a92ed0a4e22942d592b1025e233c3008e670606262436f957a83fb10d452281eb82fe177429341cf8e4e1d143d14135921225ac3ef807b19ea0984aa38135035a061c21f41358fbe01ec67a826110a2179c21a8155006a149c2d58601131226540fe813502c6229409781cf03d6074421f83038eee500458187a2839f109c219843500aa171c52389f3148a073c608953483fb25e42d580350fbe10cc21a93ed03d601542e38a470b3a2914abd87a7280220a4a9a830d0cce04dc02b82d9056a058c45688e483d701ec67a85691611071e3ef84330e8607ac595885703fa1774181849b01c24c5c50b8661038e2be2181c98d13a20daa0fec1eb165628ec3a18a55060607f400f8acb0c0627541b5460390ae09843ef8431086610d44c88e2b1632168c2d0844b038a090441c8af91e7a15540c48b0e86d7215c3ef8431086a0daa0fec85704c21f7c218843503fa) (q (ReplayFast.packedGroup 6 0xb341748013001e0a041bb81a300b6039409289291efa392c32681949253004c1b183750b56091c11f821f107a20d4593892912fa0dbc40c49298c96065608a934481cb25cc174837706ea249c2d58527108a093c41a823f025a1c6c0ca80e506de24a20cac5ab0be617c42fa8499130202fc31c850b0046065423340e5809e17cc11f82470be2197c1b786d1044218e407280270a15068e1ba89270b56149cb2d80130f3e0d8c42288351c42381c6ff864b0852010c7c08725125624c444788cf1356387434a874d0cbe068a4bec5ef0be238dc0fa811516962d142d68b4692e70ddc421824b06ba0e4c4b9892712fa263e2bb85790775261e09b8f2692fb16ac1ba8529124d25ce41a823f06de109231bc5ef0be618dc664493d854638c416c8df8924f249c62685f1127a16bc6994969808236224a8c5f30be204c428286a4929b1c7c3918725270e3c62493c5f11a66253469d8405124d25362f785ad1a69249e2f88927127a34ec2d68d32927b17bc69a49278b5608fc1238927044124a641e88352c890f460bf83d0924f20f441a8155015e37bc76a8b26920b062401448e580b6017402c48df8c96193c76348dd8e461c9446acf5f2cb63c4a3e4c5090e661f2440c459b882a17bc43287cf03a900762cd801c919353940c382a3285a57da45ecbeb174e0fa45d447658d8e1b2c32241b38032008406280a3037a06ca3aac7650eaa191245cc55b12a1228639286510fda1a743a689c3258e04bc46f4895827213a2447c6570fd62e349ab482b8b9e14a2225c55d2c410d4e4ff83530895069e2e581d9105501de0d38c0a80e701dc03946d98f9a1d7c43086d91326148478e86c909ea1912444c8672c8d220e1f99492909f032435a82fe90830d34017482b84d64f9240ac101005d1fee07092f28ff3133caf84001800200340b046e3abca113233bc13909d50c3e371830e87931efc2d689991312071a11cc5bb0ace183411c94f683ab19dc0ea4007800e0f2205dc007017509ce00382728fef001ca6d47e9800e20aa0f8c00703e11f4600387d083c3001c0f04613800e184a0c6c00703191f9e00393388fcb001c99d47e3800e523a3bfc0070efd1f7e00393f8836b001c0da47cb800e35020c5c00703151f0e003888882db001c0b647bb800e39fa3d2c0072aad1e0600393248efb001c9b84769800e3f923aec00729651d4600393a68e8f001c975473b800e1f2a39ac007255506660038198805f001c0174645800e1912397c007012a1f9c09547298b7a27a2393c1370e4a241237bc5a50ea51bce429809a8b47096c2d146df90ae55d236ec8710ff51b663e6881484bb076c12e46b990be2df2353c7cd2c6d1a4632b8f608ce7196c39746158bde1852337c0bd28a919860048e6a8c7f00247ab463d80123ee231dc0091f6918d60048f008c5f0024752462d801238ea308c0091f79180e0048f968bf300247e045df800e0c1414f93b28ba3103cacf45a390a22eb22c6c55f1379162601e8d488af70b7c35c44df90b20352264d3f11bad12ae7789564895303e4966448b8f06122a234c55f2afe08b44c6444b853e0ca454744338c1e08e41c94427853e109c03f843313fe4d74547832b10d62aaa219c29f020e0ca47c383a7151d109e2138433050e0a24175829f013e0ca44ff4427884e2a3a21fc0091e6110d63bb8187082217a40e882352b3e242c185838a8867109c218cee1053d109e146828b074e10c42138ab9109e10d41ee87b9086510d62188ab9109e109c1d38a890f8210ce14f8a59054a1b6c208828907560ea45588a1d0d121ddca9a8ee729b9109e14f8431074e10cc213832714c510ce541829f08621b6c1d38411051a0a240cd839f14b22ae450e8a89153a213c3e085eb07422ac43ba899b13a21a249f1443186a6524c5554427851a0a2414583dd07b620e4a014353874e0d4a1b5c26d29150d4e7c3829e84eb062442887752052549c3f78274866f20cca4c429f94fa0a7c19b94c906d60d4c266843114210cde53e8337299227fa19bc42714b229f4219957710820cdc21a83a7159d10d614f8433074e0a1c14483ad075e289c573942d2a4110ce53e833508622aaa1a9c35305120a2c9968af4853f0a7c53e842714e610c458e94c9141a0cd41d38ae288630a24145932c884f29f4144828b265a29f41a994c9084e10c41b58a11099a2bd2218c289050e5582213ca7d29920a7c58e833314190dae14f8a7d06a6109c1b58a0c884f0a7c53e835309a2133c577436b8996281a1abc8d51dc63fd21a9c1030dee1bca14fca7d2aee0a24145831904760a7c54c43038c5e18f4368429f90664f9a13dc5dd02fe14a212ec35307c50376003941901ba523a119c85701a908b63bb8187116a24244e881ad28021e8c0aa954483fb15dc3af8839197107ae1ef83db0d66388a0e4d3e308d2423a02ac66d0c9e0b4c3484025998a30dc659877b1995001e0038a93004a0cd4501833100aa2972003c3ab000d009655681c903d6009402a822c83d7001c0f5802583fa08cc556800704f60974012863505924ebc1918a7e84f7001c434827b27be1cd213dc00704bb0eac5494233800e10c4231857714d907f61cd800683d70ed454941e5907620620e4d4ad000d071e4288600838b1d1c3a2875c82b31ddc3d141579072206204dc09b27d2) (ReplayFast.packedGroup 6 0x17cc2f88b9c849f02bc2988c6d06be3c620b0c01f049e30a41bc81611d8d093e1d783b10352007c41a884300261edc1b38767127a2eea118c83510861d0c3db41e9815e14c47558c6d1c9d05864558f7c824f00dcab140878026479c04389c881130b7cadc401f86ee0224166836305c6003c09380130c9a010c3cf8161251e0b34710801f1c42193423a8725277e35740cf8afb0f264e2c70a416181120d8c171800f024e004c32680430f3e0dd44e68e2102c2149470a84dd0f3a468423a4161824e0224009864d05c6003c166836300861e7c4e680af0a621434708801f8e4604e432680430f3e273421e801f27423574495893512c222bc44a92ed04aa191a093c08900261e7c171800f06c60b341ba80af0a62211441e82470b1e381c472837706de0d7478983df026e049c2488f5102c20bf477d4161885a0a0405a82ac824f3cac7be8013108a20f441a87151eee26f440b959481130ddc0f48161024e11b41ba836f015e14c4044850d13ea3df20f4c161024e004c0578531108a20f441a85f506de0ddc7bb8f2b1c0e205c7be87ed09261c4c7ac8f510e0a33744fb8dac82c3004c1b1812702c20dbc1bb8835107a205c0f480af0a6211b428682310c9a010c2ab879f087a24b44d1824f027238447d48fcc849f004c3268363008620d41bb836f087a24c44d58935115e24ac09780cd085202bc298884502c6124c389824f1e8a3f343918e33068a0d74790424f925e26c41278f9d1e6a3ec434d87ed1679093e49a88af02c624c44d5892b12c21e7c2f7872325a211144f98f2f1e6617ec34d87051636233a118c0af0a6238847f88edf125e26c42498fc31eaa3eba0f4c0af0a6217bc2f885e303ce0d744a880b082c3049c0b0837506ee0dbc044c0af0a6220f441a85ef047e091c2f8808882c3004c214812708da1e7c05785310a3214340b08df31c96391c71e8edf0e4624ac4f68e2d180a12720b0c0af0a6211b4286851906c6010c2148127002607a44958161180a08c4472824f1e1a3f3409c85be849f004c093842908da02bc29885190a1a07a44958231125a268c3cf8fa884631e7c7108e111c3a37f439189ec83d33b7c21d8e1c82c30d8c009812708da02bc29885190a1a0dbc02189f911ca3b7c4958935115e227c1188961126e1934021879f1bce3d147978f471e6a57d4055869b0e4604e42a792ed088a22542178d5d02c221343ee825503d20a042568058824f11b41b1801306ea02bc29885e50d6e12441b793970b1e2c9c09384290c9a093c28c850d13f2239476f892b126a24dc4b088af113e08c46f38f2f1e8e3cd405587230272153c9768445112a59346ae8877109a1efc12a81e929e206843ba86230502278c4ee899908f601642598234846307cc0b18011046127e67008e111ee24d9c7c0424f86ea0d8c1b79397015e14c40938429164e163c11f8247043a197c2f88491002617bc2f194c7054224ac49a835d2a52006445789511bb631dc12788e51c0237fc0f989be849f21dc2df82851de5049e11f8247043a17d405785310922004c1278b271e56381c7a881f3024e3d6408b8b3f168627de16c84a50ef127d67958e651c6e3ddc7e48f5e93e73cac9b58f4693d31c1c47049e78bba16024edc42908563d2a4e6c2d7251d11d62f985f11bfe58c4708401f80ce0a0409c879f085617c42fa8f81003e24ac74f869512c221dc33b80a508ea123c70649c18a4a01da37fcf7d1c42595437f4087a636021a4d2c65d1349043e05785310a32043a043c03700b60b44043408380b6020c08b8ea6924f009c18048df9d5614b45ff48d7863e41d2455c2db2891163e2c78043007237da2c7ce65006a381a299ceab2bd2393a0f6c2d51cf903960709074815f03942f985f5015e4ed423141dd8f3e5842072c0af01ca17cc2fa935a81cb02bc15191e7124e16ac072852705ce15e49d1804900da0a24127823f0256036449440e5815e0a8c009805923ce01b417389270af216ac422824f0be217d42888c2901ca011c051810701b2077424c8c05091e4b3c318942083bb4e5c24a88df03ba01043cf82dd166e511c7ac41dd9d8e3a6c7538ea325de129438781dc81cb16ac127823f0be217d43a980190256028a057c8d7001e004c49380af01ca0de41b08c2903da0b4c2c7850f0a6507b62d58e9b1d2207b4326843700864da20afc04302bd14ce45586a50c9e511c29981f71e5526f63838f7691af0dcc05748ab8b56393c74d8eab03da04e4058c0430161163e2f989270b5617c42c78131015e0dccad48e651dae3cac02081f702c622ac46b82cf2ae126be296931c934b1ab440786d09303045c2c3497d8a220d7c3a04973874e41d2494c16f005d0846391872504223aaa46cc69b0d3a3a8c6028e8c851f1c9444741a38be617c479096311f9906563a6861f258102be072801311be003c49385ab024a068c16b81951d36389c057815513b6149c108d65b1d21065610881951c6d08460098e8f126a236c5c88b268347003c00980e5049e211418f82d711be1e7c2d58211093230140d1870f0d1e269c49984371d363ddc1478efa84230b5c3cf9505092a068c387868f1342269c9638933086e3bec1088f5083473d64a248ea6832b004c057803d03ea2e4446c8533113a4c42092c01311be3b1c7be82dd288d0396127823f12e6)))) (q (q (ReplayFast.packedGroup 6 0x4ca63892d12b224d4457892b10f21e7c092801f0e1e0b5c02c800f094a113426b8001020e067c9ca400d824a0b3400f80871b86049c009812505ae378c01680370086004ca63892d12b224c44d5892b126e21e4326879f024a01648f384a51d8e1134108800b001a0194030961f1aba1d3423c80b10d1225742694087824a0b340438ea3024f004c01680370086531c49689a31199049601b8043024a531c0094125925a268c016803700261e7c32695ce805b049c0168fb2821f00dc3268f81126a24c445789ab027d00b601b80af0a6204943c98577021e3ec46d18c6d2cb63f0c0168e6c821f007c0b0810f1f8505860928793006e1c8c6ae936b06c601147534125806e007c009864d08c23e0c6f5812700f602bc29885ef0be617940dc8e6d008604940cf85810a32143421e8fc31f6224ac49a89310e4604e443c8961115e26ac274844502c632bc29a81cd04aa06bc4588979110e505c03084af13a504fe01b804302aa02bc29885ef0be213749768caf0a4a36f2093c8111f06004c02c801f024e3a9c1748014824f35fc01b40ab8aae118a041c3ed17a100de0578531006e125c71b8f5900261e7c04180ab0b2a3a6a05bc4d1197502ae01b80879b86007a041c01f01060ba474d4083815e14c401b84971c6e004c3cf85951eb100de7ac80371efa23740418f65003e11844ed8f4b010e3d447bb86510d36129442288350bea004c389879f0e0a2bcc46586e3110a002c23d40879eb2007c0418f6508c2276c01b8f7d11ba02bc2988c0509223bec7bb869d00261e7c4f68bc8810700dc7be88dd010e020c0cf80130c961e743a5895b0ac9020e04380370aae20d42f785f3108617d40418d97180215743db8da681073d640438083006e3df446e801f015e14c441a85ef0be202ac3bc8f4b0502364c33289930026192c3ce8b210e9637744e189c5119e268c23881dd1ea21c142488f768157021c0578531094a3d4460284911df63ddc2f985ef006e3df446e82830ca21a74055879317cd02ae215874b1386272c467897708861582043c0370aae20d442187b7006e3df446e85f30bea004c325879d0e9627144d181dd010e02ac45c8c028157132c7ac4087806e3df4325879d11ba1d2c4e289a303ba1bec00f85ef0bea02745c48f58810700dc2ab8f7d11ba007c41a85ef0be6210c00987b70c961e7403b874b138a027405089a3171618dc19981dc806f007c0878f6506ee3a6c057853106f239940208da31ebe04e400991e70f3e193c1698969052a5614468855d06c22584ac18f12805b25346ae401f803e00dc74d801f006e37e401680830f261ecc76382111aed020e043801f006e389c6fc802d0026049c72784290066378c05785310bde17cc472864d027e067c0d285810a32143421e8ec71d5624ac49a8931042204e449b8961115e26ac6ae889509d61d340b185bf0f3207343df8e8d180a3a8c05588770c460a0423d84ad17fd00de04180b7010e020c71b8f59022e004c3278036810f021c7078087003e004c7ac82971d4d04fe05785311d3619349e78eab1b46596c7638b831d21049e0578b870a6104960578531279e3ec46d1965b1f862e0c78b40b7852e004a044c0af092614c2043c0af0a62007c2f985f50026119c22093b500b2391424b88990112512404340898f3e007c6fc92c91d35021e3cf80af0a62381c16f89c911a6268c7ec84971eed00de00f8e071d3623946b2402d805a3d9470a801f1d5e1194220870905a25122016c02d006d020ead48e06806f381c00f95a91bf100b60b08037005a007c12585ef0be608fc03b81c3075a0de431b8ec705be004a016c037003e00b409281610112007c2f98083182e06a451b408382c2022400f80af0a6220f42f782470be217d42c780871d8e393c74d8da30eda0dcc1b081a90d4a10a446f853318563a541ef8e91180630746118a332742016c45288a710a235cc5f983bf0ca621dca8e888b03a21fcc2398083016e2792043c2ad010d00b601b802d0aba04fc2f780890ab228ac2f88c1b0bea30045168775003e02bc298883d048e163c0438ec71c9e3a6c6d1876d06e60d8435288df0a66309474a83df1d224e8402d88a5114e21345f883bf0c9a21dca8e888b03a21e842398083016e275a043c087024d04fe00f80af0a6231b41bc8fd11d8e14b437f402d8112007c2f785f3005a304c0d48125146d00b62af8089003e02bc29881250b1e04fc7638da306c23aac2998e91005a229209fc0af0a6220f441a85f3047e091c0938da30eda0dcc1b08c1907be2fbc09f83e9084a2fd209fcf2b1e6a397c32d93ce824f3df474285250cb64e84b2d8986824b0de40924089849608fc1c34037846206ec118835f06e205540938161003e17bc2f9807702fe00dc0f48e911d363a5409f803925224dac32b892b12621e743cd812f12c226ac1a287612b0638cc0e48559175d00de01b80130f3e1e74044423184621d0c0b0824b0bde17cc11f81c3138108c6057853118da007c118824f1c9e3a6c0d48b82849f08c4057853118da093c156c1a90559093e12782ad91563992127c659026e0b6cac24231acb6137400f8e9111562352093c01f0be617c430b871f04221c94391824f055a06a409382310a1604c49d088dc8463093c15681a9006e37ec00982df26fd05861188160855b) (q (ReplayFast.packedGroup 6 0x33c0438382910b0fcc63b4849830e5664a9a467d810e19f238ac0cf0e291de63bc8406908b13e43a04843811a50d241fc35b06e2054a41ec7d307c51f960a086d081af035c3f248359da2149a413c6cf0d92196a3c0d50501b20384017840703b61e02373c4170482092437c80bb2a0a209a0e3c6b707ca0034203825d1de21be41f1839305da213c151849b0b56170c0e393291312262c47789b9061e53c46ad425daa0a036412e42278dce07c4113482787c6101a3ecc4852599069e0d387d880e7104c211801307e601ca10fc26b043d200e03f8875002502be01b80ae84bb097401746f190061bc2408c36f05d51fce97b8bf728711ede3db84668fd30d6c1c947b788da15bc54547ad8b6608623bfc6ed060a0a7c20c88690efe004a3d0d069289242523cfc25b04ae2d623cdd4a72a8d1e363f4816f1ad51e2613e83bb071e003a3c2c153005d1e061a683e28ef30d6c1f146a98d521f4c322476791d21e2c3224761956a2cda3aec4570d011a3634684e08e9713e427f85808e73150c00747378fb2004a38ac10f0a4d1c4e2648466893f4ddc24f47098ad211b2117c7d1045d07a631c81e88dff165c5f146f19016004a371ca910b011a96109860704f906160c2849c8cfb043c0a9465b8f1a1e24322464183c2169a2a2c545276918de3148de48c470bf418d46178d5a19122fac1530bbd17ce28d849a8be30f5400943d387a6031463b45ef860a0a7c20c88090d921b3c08786448bcb090c12485df1fee4d022d0cc0723d1166e4008809002516563d687b50025163e1b884ae8acb388c2b0c6292679154e17084428a9f166c97b45478de21df41548300849b08f4126812c820b03040824163a772058a2a0c11b124514de233854708d914d62a087908a67506497945318a62422a17dc0bd03d60bea298c119022a40ca296c65f088d0f1e33e83c689d7050432244e9830e09942af8c632a6912ce121823b044112be24a92d310421bbc06c80df08ce11b403c93b5005e14fc1a68152895b0e9c986447b8476147a139c41904e511e6320876484e7197413984730da111d60ce800e88e72014067446f860e2c02224c2eb088b0e1c23344438c9a4faa217c2eb085756bc23343f580fe51921ecc27702550e1e1cb95ae86fb016c336937c86cf26344c4896b12f214dc29c88270456164a1b1c2430492054a16fc0230a150b4e11e824d02550b463d280cb005d0ab63e885a085233bbc148429781b200ba14ad32b091d0a0e01d889b01a10a061ec830084a31a741be424f8fa2169a125c12b1de2054c3d2424780c200ba0efc1df047f076c01742318326054a108c49509cd07a69cd86ad093907762ef832080eb01d4038800e83ab132c59c41d18e4622520e2c0391301070eaa981930a1506e64df93671db106ce37592cd25a658ca081c10326e5068e2af885701aa4b7407d416d84da075c1fa821c80e74d9497a4001800201ca0b3c001295d058600081d4829700040d941418002059a05dc001017504fe000883e824f00046974125800223ca087c0010e6d033e0009406815f000494e408980021e12043c0010e7101ae000927680cb00043c040618002052a02cc0010eb90156000806a806f00049c2402d80023e2200fc0010281004e0008848801f0004128400d84d605b2005c011000a033a000c00d0026000401b802d008a1e7c59b4001806e0004326801280030224000802d006e007c0578531002630a41b1879f18da3a8c21b892b126221e449b89ab001e01648f384a51d8e1124005874b11be1e4c0dc8eae801f00dc016801300020d8c21b8931135624ac43c81e901123a8c614801f09623a742308eaf06f23b1c39195a0801b000470d400b8c3e187423d800b089900060928037008602bc29880130c9a531c49a8931125e22bc4d589b1000211bc602849100aa0b4c0308743001a04fc0074061806e1934016806500c23fc41bb8ec080cb27ac1bb8e8c80ab00040578531092211bc01680370086004ca63892f136219348f380551fe227ac030c7052601015600991e7000202bc2988491180a00dc02194c7125e26c43268125001a043c007c0550d121e747ef93011e0d00362ab8001015e14c42488c05006e010c00994c7125e26c4092801f001a01540e0800e80ab02bc2988001092200b401b80430026531c49689a30c9a1e7c3458d5d0e0a1c940d1400f806e193405785310f261a249c5850d1e064c047e6400d800211bc01b80430026531c49889ab126a22bc49589610c9a007c03d8054800300b401b80430026531c49689a3126226ac49a88af12562584326879f003e01ec0578531001a00047d587050d161e4c00791e71f5e1e747d181c1271614347ce805582721c8c9768445195e4f3c44a8255282e0624a04400f80260b5c0924001908a20d40068713006e010c00994c7125e26c449689a3126a22bc326879f024a0554214801f015e14c42f785f300c20154345800100b20a041698ec11d3a236435d8461038a3abc7638aa51b4614ca000c00d00c2015401680370086004ca63892d12b224d4457892b10f21e7c09282cd003e12c4252800f089a135c0368001093a041c0cf93da80ab00b401b80430026531c49689a3125621e43cf81250e0a1a24760805500b2479c2528ff1089a3574005861f0aa5018601680370086) (ReplayFast.packedGroup 6 0xda062c09b019e512c06240cf84f21c6443794a1006e0b9c369935a806f0a8c71493dd1fd200da062c09b051203141738717025220847f4817527fa4f1415e84e108da119c2ab80cf092a4ed42b4853f0b5208a41f2847882eb026c1738444818b026c0ba80c5176632146498c8f018a0a5464a417590d20e6c1d794ad0589026ea25809b0752094c04d80c5075a32540628c85013602742be86ef191e05e43bd8c8902ea30b2129c57f0135089e1638bd88167355c1f48d108137512c04d80b3018a0e6c1ca8397021621bca9f8c888167089c5cf409ba896089c9d780c50252208438b8fe9019a541435b80b304a609dc13c826b0ef20f8416883af092a139c24b85a705621c4404d42b19a3a354462981b51a8a24f4158409b858e0db4205893d013633cc6828c591a62352c0c3891e86db348c6248d0706470fac2d142d1992a32146478c2d1906214caa040b38e2e4ebc11381292a0a09347f486ef104204b409280e701ea02cc1758811075e0d741d387cb06ea0f840a987170cbe0a1c0948495019a3fa441080e1092e119c23685a70a7e55bc2ab87170d6e254c3a5818d10960b446a88c53036a0ac46a242d1858e548c1688cf71a46312468d840f12b90b46205809b18b21a846a5409baa5a1dec04d8c46816704b407a9429018a31fc05988690f6e1c6a163cbcf17be1dec5d242278e2e1b34113839b013e031464a80c519262ecc52c94910e2e0e546428295191e21bc9ff818d0492209214ac0c514b2157c3bd8c2d001a3222113d3af013e031463f8227016703141dd80b30dba321a059c0c5176632040c3841119260eec3bb88832a2a51dc6418c95185a1f044268255039602ca113c0c514b221a438d86e9044e322213ac2711b6650920dac95b1a39031613a80c5279206d41668f0f04ea119a0dac275059a06d47224275813a031212ec075058d0316a25807f0189087e2c085e309fa3d9a101c2031a69071e14a8644836b1c5c9cb8128818b031423382cd018a1c5c09493971c8a51944b4838d11b220847f48f0f27fa3b2c63b858f07bd031638b80c5268e519446c82cd1b861c6c49c8fe900f625e44b484170df6041c0468095038e087c160867f05a2048c09084952a0a03840da80d904ba003c4a98463005e155c0a78f6704ea233416e84a485a319fc4b482c111a2025404686330c4e23644bc86f91de20b4423188d9059a1c5c6e189391fd201ec1b6849b109e0f84191436d89220be46ef85f30a0e1e340c1432388c6155c4a9884b1fd20b341b68155090e123428885a507c609d6554939f06462f3c13a8d2287c758a41f1952d11e5121e2838aa70ded0db6231855712a6212c38b86b71fd20b346ef8743090e143c24685a506da2aa49cf9629064622f413ac2751a310db64a9962906da0f8e4c38d4e86db54b427642d19de2023413588cb0ff600342e593932016118a10fc6810eba26020e3c095011a1c5c062934728ca236438d884b12723fa44b486e7058219fc3c08969012a023446c81df07ca234410f8407068e1c5c20388d903be3fa41f1884f12a60f9449c8969059a118c24d85570b5658a41b682d11a3a071c68a436d9a2e4ca469a421f92f225a420b80bb001a1e9443d8d1702d6087c2d582d1a65257ea062d34728ca23644bc871b1fd21c5c4b482cd012a0b44a1093fd023a03141b688e909c20b34a1093fd0e2e25a47f48095023a03144748c77004e4ddc27f88d9011a105c07b80bb12f224e4a4880071b86126c47284630a2a0be628c82f9201514561a58ddf0e8214540c145018a922f3a27fc4e729a64ab43b483de86db02540468417284203dc05d8717023a4ff4062871b1096519403d934707ca101c17a802f0e6a20fca4880070a0213e427f887b1a2e0db469c9329130f34745ec844b1a792366166843085a31c5c04a808d127225a4a4882d10246048406c88d885a31be4778882504220e4c32289f106921aac168498188c22f9c8e046e7882e1fa412486e70df125e61cd896992d201fc1669465077525de3e78c7686470c8c20d82cd2c521dec62147218cbe1c824b4c07f02c9259662b83ed1aad258e3e680128a3b072c28e495bab6a35424a8cc4f07da350a4a6c16b02f600ba49ec85910a6355a2a4cbdf07da2e920bccc9304e2155c2ac8c8b191205e4ab34523a01a56a481744658a46152423246bf8ca646e435f41df8fc6077a491ce29006d23ce9948d19179e086469148ef8c960df2474c3df05ea1da2472c4610cfe4e249da84090c8a2c2c27d85e2894b44dc8a8914d094a453a466d22f23a648e425292349197109c111822500921f8a1b6c8cb18c223341b648dfaa8630da3d5d46713cd032e12080cb0e69037621380dd04411d563d5875491bb19743b848d9882e1cd4017800f029a0e4a46ac3832a260d62468c4531dd12336796877b1b7d15fe04e857f08d91d560a0875488eb015423a48cb9b8a36e42d685b118dd069e0d38406917319143c5c78b0eb922ae37691468dcf1cd405d8ecb080e0d1c37348a7880e0d1c1f1489b92022c0a1bec2d906f9077e0ef840689af189c3198770894b129426b89631f2922662af89648d47449c252912889631a8c05a84a5258a12c2445c7350fd10bfe925922b21ea2e0c8fa4211868e0e4a062c0c506020bfc0ed86ed0fcd033e1088716810f))) (q (ReplayFast.packedGroup 6 0x3ec130859c818b01fc4dd829d2a1212740b69404812b01fc00a80e7084e01540578095072a4d8406293ad00960d7415081ff0c523fbc9ae8ef10df209dc1ec893b25e603cc12540c581ce015404a9361072a02bc03d8185067e22fc6808d4d1aa62f6c0629400830b4d8402a80af00f60e0c3a188bf1a0235346a98bdb0eee061c5aa409580fe005405783bb137605dc14e9509280a0e3424e80951de2069c06482310fcd03ce07984a107c606120ffc643081611e42ef859b289905b69bb811f17c5039e0b6837306de01540578fef13760e541ff840107e60b0c00a80af07b2039c2318557117e34046488d5317b631546aa8d0f081e10ac0c3884d03fd095e5b084d119fd05d668f8d5317b6112c69f416d802a05b4321808d00aa02bca848174834f127437f84a082eb03dc61a841902ee01fc1e39405093a12849bb8be30de221d4990416d802a0dbc02a80af05f20e541ff840107e6022ca3894d308c622fc2ab8c911aaa2dc45ed8d0f1a0234b442680eb04ae10340e5945d030e17b4449412b89ea0ab2039c7b10ea901be31586d080ab015403f80af07360eac14e89bb0a2e4e2497b8861271219fc161802d2a121f3c3e687ff09361d4c9bb8487081501566e1816d00fe005449d81a704ee04ac37c9515015e4bdc1818643072a0b0c04a87a509e6015443993610e5215b41b8807302ea1e4202ac1a702da190c1ca82c3002a02bca8a830325ee01fc49d809509e6155c13b812b0f4a03cca8084131de2015437c86b700f610c427e8425106220bc3c683e10ff614d403793230b022a341c1406f8b0e01ba29ac58f185913f637c8ef12a2a4bdc1ca8371084613f4039883f02ea14d2279c277269e13cc43d91c1191113ce09587a50df205bc5cd84f304960d84292458f991e32541918c828b0f14643ad8031093505b66e1816c843f27f4300898d116a24244e8821f0f4e2fa460a82d72a950e966358b49099a31ea10fd5d92a4d05b60d3816d0b1d02deaf980b7074901be5ca806f0ce656a421b8169126a227c633958c816f57cc3fc80b682db102c44293610d5a0e5423c80af2a0231dc03f85a302da022c2d38383067e0d3c10f92f7271253642c3421f88162214433821f0e55161ea38835300f64e2432286cf0b8610c40a383330b0d170e5ba8b2f16c2098c5b745a78cba0d841fb86d08b4701241af859b8fce20cc41d92e08b1f069c1ca80af1fde01fc3f992cf0802219ca4c458789a2323a218d5611ff9087e433840b12ee00b20d3cdc3002a0eec20b82f9058e02bc0bb89bb00fe10c40368391071e047407b82c1280a09cc61a81a71bbe012477880bb043e51142c341a780fe0dc42cd8447100618ac0d3421f843e126c064858e843f146c10f81828b1f1e34017458798ee4ddc2f9850689fb20fc27b84fd0b0113ee0cd8580889721642254487aafa01b416180f7063911e600d938c88eb3c3c33f84c886db1ff403f801286ab01fc2cd41a787aa069a17cc0af05390bbe3498d52842345f4ad4926083c734d45b484cd1a4902be05789391fd21c5c36386cb006e102c0f1950118ee1bb43bf92d728ca092410883ba83c702bc99681c7806e01fca329484815f1c5c01b840b015e540418881c7002a4dca0e3c71705f2124401b806d0146006c7f4957d127222ac0098869081602bca80831118ee51949a393a3169e078c1b6955908c6071c16082ef04fa1ce423a41c7969e124436386cb006e0d4c27f81c708f10be601b8fe92afa24e4455801310d2102c38b80af2a020c4463b9465268e4e8c6e186c70d9a1b2c1a9849b259a121c23183bb10d21b3417c82c109fe0d543a0850d0b0213ec2f183f9070507b602d81ec8aff156c482400789da001a2a4c4270c2506e602181b882b321640ac448f90b2123a253c03f094d1476abb87f68a2b13b43a342d38fa60b4a287c25b269913fe3b2803706a513b6a64835289cf0264048809f06a600ba25dc2a3124510d63e38434894b00e42c3437f881e0dfa099c40f0265123e2ae84ba84ff098413f448d885a23b2243d2a9152e2392057c0371156519405793f1290902be38b80af092200dc455871b10d251949a38fe908162d3c1b68463290a0eec01b835327e60b0412187650dee4cac23cc4fb0b010db601b83530cfe4ed41b684fb0ec911169698f0e815f00dc24d88ab0e3621a44259465268e1c5c3668fe91b860b1c230948527e6090c11d80af05f21464a9895d2815f11842ab85ab274601ec057844507ca087423c83ba888b345c222962a815f155c2d5848d0bba254c11384792a4606bc45a898d0c0202bc6a74479914e377a222c32f0d8910aeab08b9500de19cc37a440b80324dba204c9651a41052e4a88d18818303040a543e3893a123c2e184a0874735b435e436d88c2102216dd03505c249120a6c14d001d0b4e1a783dc85a3582ca449304858f005423142c580b619b447042b1856231741f683e719610ac66208c3118650a5612c885312e909d62f68187109a1ddc12a87c10a39094e41a838284530f5c1c14179ab5e0baa0bac2d31de219f2067c2db23050316a7680fa815f06d44c3409b8ece004a01bc09b006e02bc17383a3278e03dc21540af813600dc04e82750cfe119a01bc09b054638a4062887104ee00dc173839d27be20847f480ae806f09dc438809b27be) (q (ReplayFast.packedGroup 6 0x91a05dc0bb0a6e081a2d1c07f0c4641d22cdd51f11a914f6173846c827f04fc009452f96de353419a8d1c885734d467d91e91a710dfe074837e812b10ac04a9449244504069698f0f020110e62ae8775031214bc29e4041887200ec0209068887342d401e905e848f1c542854105887219cc8b4864b22c903060608105048d16668b595a924990f663268e8a81fb03f426341e183c20f622c7c02f01fa1f62237c70f289244b4237913c8b13027c04e802c8b0f21949fb4423884621d219bc9d5139e22dc48381ad22da50020f6c65703d90c6618c8337063513ee2a884fa8ae3309c29445558e1e07222a8c51509f212362ef8318860f443c87c90cf2182441c336864d060e12322a4c4590a91152e61d8c3924ea2e8a1eeccdf19ae16cc61f439d84a6503423c40cf819e0b8416e9010819f033c1ee4179873a05e22a1d06d215256ac84c42cf88260b3c2e281568a634d0418f44c386be047a030c06108cd070e319963103850e1e1c38f0e8983432487290f3200635bc85e4101898613040808d8a8a4714fc9da45058ad21c4a27ec45b005d13ee18c8243049217d210ec24304760872279c5df259d0c060fc87ef060113969548b0b276907560ea8c01099e308200ec01d08f1133636d899c81fb03f440a4487a4ae51248b941e59066079223cd6430705055e4188156841f132c5a14207841e081c00743dd87ba404a036c4870a4601b423c912322aa1ebc8a544b18e6a0e4a21cc6730cb2193c935406dab5210e40364487a2a256a49114479a0ca045c8a8444b91be3312222d011022e41b2169c4fb0775053621382d307b61df40a64439822e4222218c01709c9053e0a7901c885702548a8440b874a2d1c2678c6887c70e6401643ddab5241121ebcd311a2a0fa4684413f8d660f5c493813e87b31f442d443c7906e1c6a1dbc0430072400a1d0c5310232046c7fc435580c6512447e401b80364742092c12529850c0e2c59346860341ccad4909e85872fec6b38d5f1b0e35f40c3894f257d0a5e6298b41099a312a13ac26108d104d65ac8b5316ba04d45a8427396b22cfc5ae832316a1063e5a98b59031e2d72065c2490195030e061800e847f00e4575421f8ca6395c9ab42138dda1472028c0511d99068e9a889ba8317511464141858cbe1f920bbc01302c21e42010c02100461664000416981c600ba0b3c6c90c8905361218320829315c47874123888a4ed208ec181125103ee0c584a881e70f741ef82f5047d01be31c806e818b176c25040bb8092083c1038166814712240174095812a56a490f9221232e12c48e74095a29a44dc89184b1229d01b6ad4806c811b345c1f68c4c80db3c548e78589211101a62668d1480c34b4c9da40558426082c007402d811a0eac034802d008f00dc35789ba805b023402a804700da028c091806110da0e84212802d0cde121a030c055008e01b40518121024600dc04689bb00fe1cbc1638055008e01b40518123024255f40a48061003e00dc4dd807f259e3b2c3d981850b2a08c4a2a93ad0705023604a805500d20484091808d008e0dc421380c50776104c05d40c5812a0dc4213805500d20484091808d008e105c05dc01f052d025608e805500d2005423185570242048c0468037008e01ec03f893b012a109c05d83bb0826190ca8a9361084a0b0c4258831233a03141bb80f301b203840178061029a160429385ab02d20c9c07d8cf119c2068c67641699aa631546a68255043d03cea9b8bda818b05a4ab084390e1a35543f880f2817701fc02a80690242048c0468037008e01ec20b8395017605dc4dd838f280a1cbc765800f00c2076c1aa8301018a18a499e88be812b0154034801500fe24ec08e81210246023401b804706de02541dd86432a2a0fcc1ff88bf19de2f6c6808d5318aa343c6aa8d2d082209d208ec055019a4e5c15986b700d2005423185570242048c0468037008e01fc49d84950606109c08e83bb0c8654549b084252a0a0b0c41780d901c200bc030814907ba14d40b49561172a2e14ad48273228a44fc473917a84e71c3c16b86a31a590476213807f006e0e540bb89bb023a377c1608272860701540669397056604840918037008e01ec1b9809507765454211830301b2125c9ff802f00c2149c5e98cfb1a6e34d42c68d38812b00dc1ca809502ed05360cc855108c215520a4c14902990e6e2a5854308c50d5697484611ecd025620b8289071e0f1c00781e103be01fc1aa83fb0de212649bb92cf1e1e508431883b680d30e6c02a8047014601a403684790816011ca7c8095171e071a1dbc499098e025a1cdc055008e028c034806d071b0a7496b9484830b01fc2ca8185259d0db6413836c85f319548b842cf90ce258a140c07f280a26ea125c5970a0908a68959449234d086e2de850483ff4974a24917883d31aa43a041d59676075459a411d8c620474a1041858d660a020b4c16905ba0b3c8cf417590c220620b6c3b72a1103ee678868918fd031645d8174815f18c431481e8812b01fc3f38fee80ab005404a83ab00aa02bc07d837106be031207dc055015e025416387b307560e6c03f89bb053a1064a0285170b2a4eb410d86b328aa08a418040e79a6a339c69d4095802a039c02a80af00f602541af8375018a0e549b084a10b5603ce23188bf0aae34046a68d5317b6) (ReplayFast.packedGroup 6 0x208c0a7849a80db0084aaa83e1072a11b41a9806d06be049413685a704a61602092d55508ce4aa443886cb08da155c0c6406da8ee0f8401086cb072a11b4233835300da208c1e4406d87065554365846d08ce0d4c1fb838302aa1b2c23392a908da0d4c3848511030205bc3dd85c5017604940fc820700da152c61f406d992a01b418082d4840f2d645ae8b2d16ae1eb459f41f98cf20d5c57281f9052d0086365841308da119c1a9820708420ffc1f9835b28ca1eec01083a4840f125c1f0846d08ce102c1af8053040e1eac1368548840f125c1f0840b06be014c1f184910d96119c1ca844108da0d4c0f0838928be081a0f0c56d08ae116429f81e087130cfc2ab838888170f8c1f086cb08ce11b41a9838307ef21c4a32960d08620e921f1c3e10d960e54438846d06a60f8c1ad87c328c90f8e2ee846d0a3615cc36584672552155c1a98383031b1adc0c68e45069e14d21f0c6cb08ce11b41a98ecd06ba005c1e4d465074b1eec29f858a84a705fc0e7825287132f4c6648c9f1982503c1c441259ac604921ced5391a6d0e6e32e932325ee01bc48b87e486d7345ca858d34866f051c19b846686c7525421e423d8c9a08f21acc7b305a50d562c594648233121c08c8542866f13242174179a8ca1bb40bc432da68e15b42c541e183c2178a190c3bb08660b4a0eec32106c6077216ac2d52892111216ad043022e426212bc2d504ad091e1458246847b00e411e42238aee088a178c2d705e10c764328ba0863315cc41542c5872e0f8a14ac28b0c2d0a461a98037155509ce2f483c884af1c1c16240dd84d60372123c5470d6108f633689cc8447172436c420f8072154a0ffc34f01e5079636a86d7119d007600e80b902a300b42364125985a079464940b9874e02e2077c4f1117102e605c801d041d02e60ff82cd003a08f424a8247003602e40778383072e0e9c29e82230c121754305882f106601bc11b823b06b20c7ca8283e08173091c11e81ff003a0e9c2948181298a148400d80cd059a0d540a8827d024a0e5c1cd80b882a318244198150848f08f4166849503fe007474383a7048d08f61d381ff003a08f4304860b106608ec29e88d6847b0b3400e853d030a21ec00e81ff0a7a126c2948571030208f42364185830a536483a40bb8176163a0ffc01d04e607fa107c20f0536095a139c2e908d9095e03f9075063e0c6c28e8623048636ac296420fa72a11b20ffc3a703fe173c98641ff89220b3400e81ff0bb6088a0ffc497092216ac166801d044625ec10785fd20ea4b4c05181ff0c261e743cb81b511321402123c27b044721ec107c18525a641d20c2c0a305f105b623085ca828f119c33f82ea803b00742b993612619023669d8c4d1a66345c04685b1052903f61c18053108102ee22a80fc803b007420980070cbe051c43383a7054210941ca835d002e006411d83f718ee0c7405d4147800e197c00e852d074e4bdc1508017072a0b2405dc3191fdd028e0a3942316de133c6954007803a0e540b68185005a001c2ab80a2816f119c9548e448147083c05b80a31712051c05d868910aa095c12a80d5030e0cda107d4710116403c0f2cc81191e2ecc3cf81e482db061400e839502da3fba103c467070e39120f2c85708d106161d3801d803a0a720abc2b1074209ca05cc82302de0674092401d803a125c00381850cbe14ec2b18157017207569679074830b4c3400e8495092e15a40c28511072e0e720c2c569059a00740668355092e001c13e852702de208c09283970339055e0f28aae81470e9420584d1074a083c205401d803a4c3204bc2cd08c20b9c2cc893f04510146680833519ed0076003827d06a615a400e865f05360dd41ae82e905c6119c04b849b0a4e014435581e502ae009c28e80a3195a053a013c02709ee1d2c2f9864481470614319845b0146142a0c2c1e50e76206441b80010b1e117a04bc5db25ee14b42829074803b15a4003827d06a60e5c04b849b003a14440c0816f0b5201fc0a8c4f320e9007624d838304a6149c23c801d02a21054956859f1f1a139c02985df00d6119a04bc3970ad2146c2ed838325ee01bc43a8791072e025c0138023069a31dc2e185a2812f0d6420a807f20ea04fc18d82e70a09014632f852d09f641d2003c207012e001c1d39396800f025c32f824700a2089410e85e125ee01bc0038fee8177051c0ea8b2e812f081c13681850b020d4c1238097092e038c06d851f005e11640168466812f081c0c28581048e0e54136841306a602eca83836b044a4a94953849b0a3e17d411186550d561164263809681770d4c2f0806f0b3602ec3ef8fee848f0e9c103423188b214fc3f1802f069205ac118423d89ce03242469074807b00f41484207830a4c320eac4d103a9074e1a88644830b25ec0bf856903a60a744bd817f03a6038c24a85dd0a4e061436785cd08f258c41fe82e309c2154483a418582fe4bdc0378875048e08f41cb839d0f2206120e9c26d092e088429381d3065a081c0374655a72601bc43387c88c27488ca2491508beb1f8c11145f38ea6114c23385cb85ce1a022e2c5a90935170e17385050595131e44684c68b534ddc064884f2ab22d3c01784552a11169e11280e304421f8c22c8466865b09b412342cf98860cb462a42478442074c0ec850a840f104c0f282cf10ce))))) (q (q (q (ReplayFast.packedGroup 6 0x469c8c881b9237900ae079802b023601a4821901b20a60ca4580402ba21a481c92b81b92501009e1bb85270ad20c641b783ad072e0e9c1a9849b044a009c13e814f00021f2c0ce80c28043155c7f486c70d9a1adc1a985ab092e1f0c2ee871b019e254c4258de1004203cc04383a1065206d41eb8069005503f600b84670cfe13fc2368079065a0b8c0bc82a31fd224e43668397075a0e1c07e870908a2044207ec4670cfe56c403c846d06a64ed403085812682534c24a84850eb60d3c154811d01fa1d0413e805303be01aa067c31f01fe033a088c1e300c903ce5ba8b6516de1bcc5b1406588562f4a00bc0170762005c1d5829d002e00b423687b50ec5005e0328111101e03cc00b81350059044600b92f701e6019416293890cba111c557831b1fdd03ce0328017022203cc4078135a7760a72088c46700ca03cc40287fd101a11b432e835306c21db43ac81670cfe19ec0b08413064103ce00b806500de4bdc0a28fee81c7188c1ea831a80cb01fc00b8065054e00b2032c017054e019400b8353003a202420088010776105c413801280cb005c153801708ce11b403792f701e614fc03293810a0616040118e0908bd019600b846d08ce03cc29f801d06e24bdc18c80e306e2119c9548149072a0fe403240f3802e00741b7846725ee03cc0888e451911044600b811081e70dc423385270e12124409180e38a623fba00bc07f10d6005c01681c1058d033e0798622802f005c1b0865d08da119c49c9465268e033c0718eeb09ae0d6418b8531038d038ea328fe9127211b41b98361131e0e4c12083df02ad033e236934728ca3fa449c8467002e0dcc1b0837906ee19743a18353070e4aa433f8399028a1ccc3ad845d0b0204d424a84971d960ab406780e30461033e35b817d0406033a09ac67f00f2155c1a980530bca03cc9679377093616ac0bd8135282a0e820bdc1e3201d0516236865d052a14143b840178d9a005a092c8630249032e62183251859005e00b80cb058d04962c5871a81d306dc01640cb802e02360e0802c810f03a40788b6680db021c3c884ea80d301a468e40258c96577a00bc01708da15e41cc8467255206ec1d487631066009403683f902ad01b623392a900da02dc644406da72e08741c64025802e15f41d4839908da15e42ab806d06de0092036c01708da15e42ab839908ce4aa41d4857d00da009605b802480db1b1c766939706ba00640e394d92866047c0a2405596da2dbc2d68b74804333cc6218ce3064633b200bc46d08ce0d4c01083bb082e005c02a946b00da0d7c0b5817b02fe0b4c2c0838f1e1e01e429f86ed0fbe1f8c007820d0b8a13ca036c01700aa51ac01083bb08da119c04685810f1e115c29f812509fe4cfc036408d80aa005c01083bb08ce0d4c38485270d8e1b2c32d808d07f2032c24a80db01c6048c44540cb9ce6126c3f4937708e9023662d9507272e036c1c1834909fa52d202ac01700420eec236846706a60154046835f0a0e10c4a61832d0a0e11b423385810f1e115c36580cb09fd023602a8017004211b4046835b03020b4c437893906410606010808d080e0d6c02a83bb08da119c1c880790cfe0cb41a985810a7e1b2c0f484fe811b015400b8021077611b423383530d8e1b2c32d808d024a21bc190834b19561c6a092c3bb0b020b4c22b834b09fd02361a9802107761b2c363865b00aa005c233846d0d6e4cfc787867f1bbe13fc76693970032126c0658581276a185424087b90119032e228822f0ea5015600b8021077611b423383530e1215cc02a836f06e2101c29386c70d96196c03287e90492064c0cb858b024a1254a0689430195049624d8053005e163c24480cb8386117a032c36f0776105c23383531e1e01e433f8061268212543c4805303bd0156010846d0ae609f400b83bb082e119c1a9805506be14440c0816f0d8e1b2c32d87bb017613941c982410492065c03283db02ad019603285c480ab11b42b98709002e00841dd855708ce110429384dd019604941ae834700aa2b94085405580aa0ac20abc623038d04961a986cb0d8e196c0ab40cb8042005c29384dd08da15cc384855708ce11047878061092a032c1d0818f05b62dbc5a085b316e9032e0858055836a089c0a5818904fe14e4040896f16ca2d044b38b74802f00841dd841708da119c00b836f06e20d6c352849700a6032c10580010bba0cb41dd841708da119c2c082d308ae14dc78785e500a9032e24b836f00a611b41dd841708ce0d4c203812503f221bc2b686c70d96124432d81230fd2065c065858b0be10496203849706de014c1dd846706a61c2436386cb0922196c09187e90e6a032c17a81c6802f00841dd846d08ce0d4c36386cb0cb6005c3d584570a7e13fc1a5806d9fd21d0200bc35300420eec36586c70cb6124424b841708da119c00b812500da0d7c1a5834700a632ac0f0858110de16f439b406d80420eec00b812506a611b4233838300da07e2092c491092e11b42ab84670d6e1c242b9851b02460e0c1a38124802f0d4c01083bb08da119c766835d002e063419681f987761b2c363865b05a616042f1867f045e13fa0c6c3530d961b1c32d849108ce1c240918157872609241c641259c8a055a036c43106590086236846706a6104c365802100da10841ff83f306b651943dd83a50002) (q (ReplayFast.packedGroup 6 0x3441081eb05f600dc05d808725e2010445d80b90185010601b81071fd601040348cef1a02354c15594e481df0b8c07b85170b0a20ec0c840ed874e0b8c04c40e388ce11b42c086e308b21e12020cfeb0982010419e80430e620d8a043c0871891033e01a88ee813300dc04c40c3ab36348a05dc03d006e1dba05cc32b18860f9c67140b383e64272052c6210c321b0a04ec2df08bd026603f8d171a6e145c1958ce8812f20cc41d8816812b202c211403d813a00f2048c037050100f61d48271075a00f2043c57518a901de2b58d3680db0a2403c802e80d749bc82791770af64a0a02ac73100aa49ac328926880ab192402a4069808201a49a287870ca6491a034d017206e407c81c866d13d10106020922a80ab192c93640538ca2581a020d229205e465c12b91ce807b00dc99989ba806322d44b5941f2ab6423a015cc950b66323a013c03f1fe50086015807f004e008400b801b01320b9c05083a7075e41d42d1831b0a3a076c1a69529088e197400e83710d324c32015c0210ada006c013852b002e0ba417383a720ea0c14a6c80a3012d009e00b801b00fe4d1c0b280a1005621ec38d9465004201ec1cb80310faa009a018c01700360b9c010807f0f1613fc01594650132118427182130971009e0f180268057005c00d807f00420b9c3c5802b0eb613fa015c0210ad2005c00d82e700fe1e2c49c8fe906a61b1c36584ff01de03b2013c36b1a6a33ec5e98d17083a3022010c017075e001e00b801b05ce0084013800708c24d3c03f90750b46153c2984007804e006c0108461000e005c17482e7014201dc16683a70309009e00d802108c2001c00b82e901220b9c050830300ee0d5497184b929b2078a010c021002e001c2564021800e005c00d80a1004e118a003c017075e00841c0801700360284003846100561d5c3fe880506a601fc5f3824506da05da015c017003602440108007024a11840508c6506e20072003c0210eda00ac00b801b08c600841c082e90142001c17383a707f6168a015c6cd0043005c1d78017003602440508353004215cc231830300de4bdc18a945b08be00ac419823b00624b32015c01d06e20c62010c01700360b9c0108463012200ac97b845f29b225ca015c02b002e006c048802108c6162c7f482e901320b9c05082cd06a60d841b983790eb6033c5f3821105f21b1c27f8de10cca51a4237876122c100ae00b801b05d2024401084631fd20d5404c80a1059a0d4c01e81df06e214a408286fb0d8e09ec2488779005606cc332845e807b005c1cb801b01220084231835505d2028403d844117ce05c413d8953044e052c37086471a05008600b801b01320b9c1a9803d0042197497a8aaf074e0d841b980cf20e9008601e801b002e0ba4050800708464bdc03782e7074e0e5c3c8807f20ea038c010403d807a0d4c00b801b12721d6c035403d802e006c49c8fe908c2155c174809901220b9c050807b059a1adc1a983a7072e014c1ad837103be01ac3a0850d09f213d4109802f014a3b4c01e868d01b61de201ec3e51fd21bec24d8be3107a1de40f3807f0e36212c01e804100aa54f4034952327e9010608c80f2807b01043d08599045200f433a917508864572029c017072e0e9c00d89391fd211842ab82e905ce028403d82cd00da18e44be8383067e1cfc1a78527286651a42d587ab092202544a9822700a64e7a036c017003624e41a9806b8d9613fc3a8816c80a7548c0d788b1116a241c4c69401238a33fa015cbe704221a3c4d389a91266236c149843722c1008603f90750832004a00dc02b00a6006c01080170eb21ff4402865d06a61b2432284bb05d5014e00b801b074e4c3400b83ad074e00ac00d83af01720dc440985270042051c83a807f0bdd00ae00d8017075e0e9c037802b0cba237422380530b9e15cc47d907480a7006c00b83af00560de41b98021072e0e9c1a9887500a6197455786d100de4bdc01888dd09360334159839b00da11940a04053803600ac32e844706c22abc0378017075e23741bc8021074e125c28c851300a614f40ee90748057005c00d83ad075e02e40158371063212b2015c46d002e00ac00d84ac8057006c00b83af075a02e41b88569010e149c00d8017072e008403583f900564ddc19b406b80364bdc00b8397074e0dc401083ad06a609f477e841508ce00ac2178337092a4d0406483d300a601aa043c01b002e0e5c2b48021092200ae217806105d5008600b83af075a0ddc1b780b88037005c1d7801701fa0bac7f4893908ce11b41d6835d06ee006c010802795d21602010c4570a7e1d0427f401b802e03f4175837706ba0a6c7f4893908ce0d4c00d84530dd602ec42284fe803701fc00b80fd05d60dd41bb949108da119c22083a7075a0a6c1ae836f063200842938569072e155c7f489390d8e1b3437d82cd0d6e0d4c38d80cf109620dc6f082fd004e1254088845f0c8218cc285801b03ce00ac04380552a7a548c061806902360ca49fa80b319e633ac3f784388187030c07f87ef0e4a47c207fc0ff2379044624a86c71fd2378423685690632119c220855729221b3437d86b706a6116c41184ff0256079c38f808780560154a9e9523010e046c034832924624fd2043c307010e030c07f87ef23e206e491140ffa50a497411f905081870b0c1948cf2810f) (ReplayFast.packedGroup 6 0x5c01b8b41023201046299293072a3112040c08918ae31340408c4f0ad20492040c09f185a010462988570206098405c869f15fe1a2404080e88173027c616804118a6215c03f80b9006e315434484cb0392312c220893a824b027c0cf815082430cc46244089820631340208c5300fe21840fe8577011209146228013030e1dcc3c18c4f0242242c1c582a30206027c6168c4d0ebe176c0ba836f238104860c3857712da22dc9849527088201ec2354103813e30b4626804118a601fc2af855b18ae313c43081fd0f0602240098c45083238a41528c42813f31340208c53013e155c2af855b18ae122c627409f813e03c61d38c48813f0ebc62b804118a6217c62680f10172027c01b8c550e12119c62784410aa903c61d78c570082314c42f87db0d72263448489d1072e31140c384df2a420564a008029006a192c062c725026e058a05ccb410082314c03f84d110d63152020c0c5188601046248087065202e2020c04126c1032e6218c2d01960c9c074404186e6031403f804116824d1c1674041806e315407880c51886021c1938413185a162402040f182060314621832901960ed462440c580fe03c49a380c481e303c43218b4081e3517c62a87a918ae03c462787f502330e9c616410387662d02078c56d00fe4d1c9a780c598aa3124043833506622d0425a8c2c8143314c050848118a2120c51f801718aa216c2688b41007a24ec23e8ba50882114c62782610ab60624300898d06ce22d44b584dd211e313462b81f10aee2f9429240a198a612a45a084d118aa005e6298037052e03c45d280170af2313200bc0c50dd600dc236846301421144616810318ae005c39e4103989e110401b8b4104ca15648e2898d12d64c241978c45073e3122062c6eb006e03147bd94f908d903c601b8297020611440788c4e82071baca328c49006e2d0408183cc81e300dc14b86eb18a62d04132844102ca315c08d8646818b16ac062848109350316a9786cd018a3132074cc55017300dc5a04049807a50ac087401f8092055413b803d006e041c1b8839507560de4321837501d2007c2ab802d2a2a10949b0884b106603c464c8ca319aa2f0461d8cd719b2104436d81870eee0954a74822d109233141518569017233343f085eb133503c601e81550aae00dc0788cdb07ba2f146538cdf043217fc66884cb08fa32fa078c5e70aae0dc401e803702322ed45e18bb717462f1c20886db0eee096c287827313122efcabd80f1177104660aa8119185e32a43d68ca10ad2327a08cc42702aa061c08e844b020a05bc3d2401f80920dc4213801f02de1e9413b8105807a00b4096401f807a09dc209804901d2060c00f8105024211b2074c37101d2038425540e981d2085c08240e986e24d841b880e902320124213816f0f4a4c9a08ec55f04c216740d6411987560e542d5804902aa09dc209803d0306007c07c803d203200f401b8c811766331422785fe817302e48069159224642cc02d89548173512491686590171044601e810f805a04a2082c03d005a4cc2024c04d009204a207fc69d05e503f632888ff120204bc4d8862513861aec341874881eb16ec27782390c1a20e497e4095812a03ce01b8020812b008404a8ecd003231dc1ae865f088e54a46e193972831025607a82e906ea10641bb835d012a03ca07ac2e30d5a4b5ca1982431fd20642079c377003b0eb41d7801c81e30dc426140ef974a314c62291e918ad038e1b48c2c81bf215c13a40d99a2a132c68f406d8bc22072032c3af008350ac020806506ea0384026803d00da303c1cb842f074e20849a8807f01be5014a9484e080db0dd40364065a8560e9c077804106ea0dc41cb806d085e0e5c17582a3007a21ec1668107060a03642c0934300c9037e01e80e281b3041406f406d85d60364026806c81df010406c8279025a03d49a88371084e047403b40e390f6039a06fc0ef11ea234c149917d22a645fc0a1918080db05bc036846681872a3c19582908173038c8a540418252030c05c835b075e0e5c02080d901be03c436486cf01720104233828d05d6051c0e9806c81e3513c03f881d25e2124c25482eb0546019601b8ec9007a0192077ca01067503b607085328187030c23640e781ce345a071d1970e1640ba061c0b9074e0ebc1cb8041018610bc01b88750252037c06c82eb051a0aec017834d29a6119c2a2807f027e5012061c3a726a215cc03bc03700ed02e604a8041089102560208383074e0ebc01e803709da0bac09488210dde4d4415e82bb0172030c04a849701b2037c017883f01da31f407140c380820e0c09482eb278a13b41d380ef018612bc20340ef80820e0c09482eb05760af4377882109da0e9c1d780d901be00bc41f80ed07f601fca51940481db04a405c9351278a20842768037080e1de443a82f70626043c331864481870fec03f84e1280902e641d866f280901a62c88d1e80830a1c17181290082197c1cb83af074e0dbc1ae807f01da003428b882103d6033401b84950952125c2948557017200dc05d831900d102e635392f7049d01a6043825500d24e7c45d88550172339467b8d071a2a346c078843480d301a4061870f1aa635342fd8d4681874924914903703da467a034d2392446466c11e9032808304a41718287059a0dbc1cb83af074e0d7441080ef01da))) (q (ReplayFast.packedGroup 6 0x43e43a68033138d009e013837706ea006c00587ed0ca20d7430f87250d86416c9a490d8806726c438686c0804f009c027837706ea006c00587ed0ca21adc1b7803300da02a44508097221643fc869887d103e26d42c4893313be401204bc37706ea006c00580270152228439282850d6e0dbc019806d012e21ac02787ed0ca202fc03190f7219643e4216869b103e3d54382930b01c226cc64889ab0d0a1d2205fc37706ea006c005802701521fb405f80cb220d02fe39287ed0ca221f444089b281530ddc1ba801b00161fb41ae80a921bd02961df82508067009c1bb83750036002c3f6865106de0d7401986c3136626ac052881b21bd02961bb83750036002c3f6835d014a1c9405440a58ca21b0c4d989ab15762adc35b930b0e921a0c38b8d5480671adc34a869b0d3a442c88390cd0e0a02f47118de51aaa00dc98c92a30ac5009e05f837706ea006c00587ed0ca20d74249803301521c94450874d1386271c4d886c1014a1b0c382861b219e443401390f88153436406590da80670dd41ae90df06ee0dd400d800b0fda194439288a10e9a270c4e389b1014a1b0c30d911721a643fc013c88f000a307a008c65107461d32005c00b06de0dd401990e900220ddc00d835d21ae1c9487283b7111e009a019c01106ee0dd400d836f0d36194487290f3076e0224875401180660dbc1ba90e500221afa019c58905d2002c1b783750d2a1a6c34e90e92192379429d80ef0059009e24990f080170dd41b790eb21e60ddc1ba801b0ca20dbc872905d007e10f449689a300160ba404487050c361a2c3ce808d21dd002e1ba836f21ca0dbc1ba905d00164324054900306ee006c32881150949002e1bb837500360dbc801800b20ba00cc08a802726ee43a2013c651004d002e1ba836f077a002c872402785a2004638690ea80170dbc1ba905d200600cc1bb801b06ba435c3928e5b1cba19444478027125624d4097889f068a004409d800b027a51d40848113118d04663a693c11dbd043e803902b20b206e482340f596060d14396928a81af132cabf40b98b1211b205bc56701e9004e01b8012813b0b3405b404984d6035a009c589002611b2015c58926a1004e015858900921064009803d104204a499a807f09c21f3c0328595017100ae009804908321624032802a810314fc04e4049aa0a0122009c5890cba111c4d2828b002604a4a8284e110420c243be40138cba111c40287fd2b2e11cc00982950cf6119a00dd11b2206006c804804b2b5642ea00dc01b223a043c88d401ba206006c85d944928c2006e0798e8100364e5c04083a701c241d200dc04b0252006a079c0f30e2d043e04791028097012c174802d0542524401e82a68207045c47740078ad215dc0bf851b298602fc0038498811f00e404740e9820603a420c841320e9040e42383c681e307dc33840ef83ae09a41fc854d0926544a074c5890499039e32b874c816702cc88040e384aa09645e7409589de16ecaac408785ce00b2033c40d050a0d04a9a8777119e24343e2882c802f005c8a4921b05ba193ca23920080330cec1828386802f486c1b7806701c640b400b9397210e48043268ecd0032021c8e680a9038a4832043c0952a01005e1b791f700ce038c8168f2301c20eb417183a7072e0ebc043807f241a252483a871b0236218c4378b2f16ca2dd45b0951104c6005c1f492a316c503060d4815e80cf486c033902d06ea438c01a921d05c21924383920d0e2e046c1be919505c63b72047c7070c92083c30d95fe80cf486c174802d011e0a1c90e804b007a06f40e0921500ce465416293ac80cf0054902866b0e0e1924791806705ae57bc4d092c710f24ac4178844d135e2fb48e684a324220c1406040e38b120082070c2e900c90186a8a802b804201fc01e80e1005a04a424a802b2a0a145c99a935108da01842ab856901cd00ae01e802d02524e5c126882125ee02440718e450055038e03f8091280a09dc12e40e1807a0384087402b807a2ecc016807f280a09dc08392f719221adc0708495092e00949ee84a92aaa00ac12a8c87191e230c4b891b724ae47846b7904a804f10f44ef80268197194c3828cb6817351141dd40a1ab225224712409f827200d4335887912c2079446796010cee11c4a8e84b6811740ac81287ed2059022638295fe810f021c03f8622810f0dbc32f835d012a0532040c65f09da4e5c02780870102138435680bd0f9e0fec04486af0ac6125c123808a81130aec15e81ff0c89021e02793970cbe13b40438ecb011200dc2b1849728d652b404582e505760af43f1802f09fe05ac1a882a909c24b3c12483ad02a61d2c236408b8c46147418f83f908f5022632f939700de111c1718514810f1bb4557408182ba125c03f804f1d964b3c27985630476101428f404185465362012c025174a010420d8025174a00f41d680e280830ea46244025804a31540208b4101120cd4078404181120e9c040808b01120094020819f00fe021c28b82a3057203ba045c3af0113009462a8c2d0242009404580cb04ee03dc0824081804a3154040804118a601fc2658c4b014203e45c9952e804b01fc00b816518ad005e0448041002e31240208c530abe1e4c01b8b410df6020462c885104c2067c302832f131a30b419489d1072e311407784df2a4200940ac40898082) (q (ReplayFast.packedGroup 6 0x48ac8179227006a124c233922324421a6c38282e10236564c1be89b7232e23e400c40038006006c932835d23f6005c008864b0112495a001c0050096006c0019047006a496c00b80110c961c5c38e82e102360df404691ac800700ec31f804b08ce124c0318011002e006c002835d06ee1c5c040871d0006493c81e82e102362dc40328edc80071fb434d8725085a0a1407e928900f20f0c1e083bd081a192c0528137015e03244d689b7136624dc46788f9135619a4336866725a21d243cc8685133a20b448d890d11e2164ca9a94cf08ee000c187815b07ce0ce2040c64b23f2409c94f803505c2046c0a1837d060a0e1c8c740798d3610b4142872501fa490a008c03b002e006c1b7922924c649a424987ed003649a4928869b002e0d748fe87250e3a004201dc36f00f200ec9148005002e006c1ae81f3210642ac32890a30e1a1d3a01dc079007600140f9835d2102020400b864b212a0226382874e807701e40408017009600141b7835d007640bc8f79089026e119c9118705022e040c8cb82e3070e4aa4182838513c223fc47b808a8103006c1b7922b00360dd40594079810200141ae836f23de04dc8449229003648ac025902f0076005c23392230e0a045c477919705c601e433f82c9070a2784481889d1f7d0206002804b0076006c1bb8055002e0d740409081213a1fb40624081800a012c00d835d06ee0dd4040810f23fe04dc92d811705050206002804b0076006c1bb8055002e0d743f68081018a47f2040c01b06ee0154002804b0076005c3f680a11f92018c1ae849d08da119c25080a7208240840d3850d0b2e14fc25f84bd024e1314281824b037e181c2ca874a802f012c00d800506de0ddc044803500aa005c040922d24d649b484f81f308ce497438281171f7e0df444b91af11ea0e1c182808b85c20cea040c37706de001400d808900aa005c9ea89350102025c1bb836f000a006c0448055002e4f5449a8081011607cc04784a7250d022e04790ae8103227c92490ad03e63efc942401780360ddc02a8089000a0d7400b813706de02d4040808b05c6032c078808f2491032e2d5881d245a49ac92e87f10e0a49ac38b82e119b9022e04080b500360ddc02a8005011200d41ae8017026e0dbc045926b24ba46bc38280ca811700d40789249247a03848d14081816a006c1bb80550112020449589ad13be49ac933849324a61a6cac94081816a012c233846d00360ddc02a8005011200d4040926b24ba499c382849324a610b434d808b24be14fc06880cb235d03461718122811704bc1ae8377002e0a143968343119e0e1433691af05c64aa2040c0d101a604bc43c92c7016a012c236801b06ee0154044800506ba005c09b836f24924a1494a849324f21a6c04591eb01de143404082cd0a8103be9ea892f136204dc07a867107d61b0a070c70501dd034e09780b506ee022402d80d3011e4722069c04b08ce11b41ae8377002e0b8c95483850686034494a928b0926040429140d18112023c05ac04b08ce11b41bb801b00aa0224002835d002e04dc1b7929924da492c9ea80f112564a5c4b08493016a016c8e582e30202148c9da928d0a561cb444a40b5826e492c0789297092649ec9ea892b085200d41428877016a47b406881e70a76041c170934481a304dc05840cb82360df2044c377009641441bb804b20ae006c82c864906de40ec002835d002e04dc82480cb019a022405840cba0b2192482493d5125e26c449889ab002e04dc06580b081931fb445288a9025e26c492183bd077e02be35d86950d3637948eb849323b5029e24e80350c961fb431f80a101c23d4c8fc91d9026e1c9405780c9120623fc09788ad113a24644d889c302b6034406983ef07e21b043a481a1034a042405383c310ba1bf43ca938e81930324b0e924281c31c146068fbe81170efc05a80fe810349e494280170aca4cf496986270c5218ac6f283bd023e0d1428180810c3a14ac4a2927281134f544958935126204bc45789ab011240e482c8033205502269ea892f136224c44d5892b025e010c382808b002e40ec09b808881171c1402180e10fd6022c5c19289248656cc12a8187035e22cc1b240859dbe24d4448892b256219b416c805b1b6e0adc1ec955f06fe0212004c0091dbe24b44ac804301de134c26d8e7701d65772089c01b06de044c047923a8227001476f8931135624d4457892b025e006c1ae8033011e482a077c2d915d5022636083eb1ab20222070d313043d032e0f98fff0072400205fd1f503e64212036c06d204902a6333957a812f023c925406d811e47ca029c1f503ee00ec844909321220a3c83f403b807600d40218ffa809f20a44eb80d480731fb43288194804f009c30f80528067195c09b87251cc1006e2e083770066008412680e08017192c036400586ea0014005804f200e440401c911922220ddc00d864b0e2e0b84adf811b06fa4314046c2e3192101b63f78118809f00cc002837706ea008408380e1002638a40318e551cf235bc6fa40338e420082002c2e9011a0ba4005837706ea006c1b7835d0b82445487090f52232440402a87250f3a56049b589c3000a00fc097834520c24ae41de90d50c6e4cf2013c6510e9a4f0421d400b8066009c1bb83750036002c3f6865112bd00ce013837706ea006c00587ed0ca2) (ReplayFast.packedGroup 6 0x17e025803700ba011402382a300be4e948f4949680bf324468086df1aa50176025803d005a00dc0d1405b809600f40a84059807a00b40888821288a3792025c29d00421c5a009c01328090106025891c80330164020801900b20082008c0110265012e008888680470044462401d8022266200cc05b09b20e5c00e805d080a178402c840300be0de42598063080a178400e83790966100c02f805d00b601641a98019009602f4ac582bb02d100660118405003a0de425980590806019400c804a80cb101400e8379096618c416594a3259d018e2c2907480bf00741b083fc80bb1784202801d06f2089202dc405041100762f0947d00b2017402d84050039017643182bf2c79016e02c804188060a744519484806b030c14f4009965e157c1308009006a26348e285ab00822dd420180250b5e2da45b687cd111101068e285ab0a1e16b45b4802516da07641e8403580121ddc0c388570abe22d448489d12a4e0e2c40383a7169900263bb818710ae157c1308b650012010445a890913a2005c0d694010716056406a880700b600d4392864b0e9a06ac4e5404196ca00245ba855f131a1ae4a2580408013157c3bd8b69004a05fc02e8b6d0b5a4ca49d883e5131a24244e8800880bb157c3bd802516d207642e3805f0b4a3a2402e84dd16d61e6c9d8405f80221ddc0c3840f10ae157c13087b90fae2d8c1f4944312fe4fd45bd88eb29ca248448e88b5133206b438080ce80bb157c3bd80250b8e07642d28e8909ba2dac24795470fde330c4b740418bee2dc483a80a300821682022cc8f1a9a0cc468e403f96de00f45ec4011802200fc1bb862e807f18fcad5863c803702dc418882f0035004631f803f0bf201743088651002218b4031862f008a017c21e4063802218b401f85f900ba18441ba866125de017e49589371fda124c301403f8bf20174308863b0c7e53844c289311d264bbc03140118bf20174308863f007e18bc1b7843f0022017a01fc63f007e194414c405d8bf2017431f86570c5a250430184910c7618f42f485e70d22019449a89310fde236c4c2843f0b6e07d4330837b172218ba032c5e90bce408c348405d8bf201742f485e7092a125c31a86030c7e18ec23f8947126e261449585b525de3a4c3f786610c5e0dec21f40638c5e017e1ba866080bb54142f685e9092a4b4c69484e1092e503202cc589173d015e02a8057006e34dc1988c8880af015402b80590836026415c8cfb007a0a8c5e980371a6e12d469a85a100ba34e2021c043260d01763d980b880b31624024405780aa106c03b40559a2e190c674405381f20412027c26103121dd442a83c52982514c4c6898900ba27444a581890eea0984a60899710aa549434f857f28a61c8c3438035013e5732025c07f03a901260748064808703a4024403b81d2026a01cc0e900e500ce0748074804f03a402c400f81d2003a00dd4f709de43ea000c0e9040a253410680008033379424f401784be5232004d40102b20cfc3a18008802b16cc04140058abe143c4c689d10db626444c485b30bce21541318777030e168406a957b2566001408e866d0d0e1ef4393400b859a002c00a80ab059a002c0168003018d00463f680268017000c722400980060e0a002c4110999000e00d800506ee005c001873127aa24c449789ab1362002401c836f000a012c00b800300360ddc398800900160d74036400ba7aa24c44d58935115e24ac097892d006610fc39280e70fba5604426812f25121ddc5c181870372095492181cb006610a400890372b66002c0d783cf116202a44f6401183722e0c12a812f2486072c9448725026e0a1402184292576002c1e7869d119e004402786670ba1004602b80ad10ed002e3bb840f030e04dc14280430852244c48a89111212274411a899f1cee0354a8e86670dfa1a5c18686e48013006c1bb80030e6200149ea8931135624ac0978017008610a4025836f06ba0dd40058f4323ea3d0479f903905fe04dc0dc87252486560412a81a103ce039c1de884d0022014c00491d50a763794032856080130ddc1ae836f000a006c0258003002e002c8fa81b90852010c39893d512563d0c79f9039026e04bc921837505fe09540d0893113561c940739581109a24d494492472b665894191877703960a1408980090d0607949c7805f00cd00460e59573285e024c4f185bf00ae08d2005c01b06ee000c398800527aa24c44d58935115e24ac4b0812f002e010c025836f06ba00cc4ab921920563c7c00581f703de02fc90b80850926464c236846701a214ac29f81d1241d002e9ea8931135624d4457892b025e00cc43c8043016203040af92ed0262484c0cf920f0016485c2868011003235743c9803b0436160201dc52b0a7e561c90140198a1a1c7c3a28e6f270215bc638401182321c7c73785090b9231ca005c0b102621fbc00585b90e3e160c00c850a8007005c025801b000a0dbc1ae83770006004402a922b208e47fc3f781f7006a0312008c01700061fac32880050096006c1b7835d002207dc01d8725018a27bc01a903f208a1c1464b403b86ba0dbc002804b002e000c00d801108ce02048fe40198ad21422008d22923de1c944f789c3138e04bc4d89243077a1fac32885ab2446126438286bb0d3a4ddc8e74003802e012c00d800506de00ec008864b0006)))) (q (q (ReplayFast.packedGroup 5 0x10249508014806b1624321802d007a04a4066802917ba1ddc03f940505da145c1518107278a2f3c5ef80250a02038c4ec8921124a247448488c1121e55341c5946d17aa08ac5e682011f2216c401f8bd3012a2f5a014c07f000a07ec0148d03005b0ebc00240298c86162403f800503f600f45e58cf7006e34040148517057603dc27684b519fe00d467e9343008633e401284cb005a542a01ac07f000a07ec25a8cff007a2f2c67b825f006e34040148a81150a041c1668775009e1c3c9e28a57004a00b61f68d0519f61db402440298abe12d467f402390b2215468f401b80fe41d418f8243084e1f7c00d401f89d2037a00dc26f0bae0882008c5690ba9002e2dd801a800b00d41d58035072a012c002800b169a0154647801f130626344e88909132a262426882650df651c442a8fef060a32042078777008a2ecc11992b32a4254d4a0081870e061a0c03e810d056a00a400e80110046238c1e5889a803f01540058c8f00961bec0029471006a157c1d48bb28017012c37d800528e2015401a833316de0ccc1ca8b6107520022002c0350c8600d4029935d007a00b402a804b2a6e011c0058a5b1926323c00f8c7f192a0e54640800501da0092023c03d009654dc01a805505460164151803d009654dc01a8055008d014e01e8055009600d4321953700a60a8c02d8047864e33b467885a1008d016e01a864300a60a8c01e804b2a6e015402ccc93191e1684aea4053807a012c01a86432a6e01540058c9318fe00d413b8053191e012c37d8c871186035c4c4894b257e11044c689d10abe00f4016810700961bec01a836f00b23b74030806a80b308ccaea40558096016c19386fb006a106c02c80550739016e64480599e1600d2025c04b006a0fd4648404b806a0ea4025802d00060272025c3950069011e1ca8ce0808b0ea401ac04b006e00d402d89bb060a15dc02b403580c6012c01b89bb00ba011402f803510b64e94387804701b254249a1844103923462023c04b006e0174022803500c6011c15193a50b4200f401689bb00be4f1441083311902230c157810a806b012c01e802d006e26ec9e2802500ba0114031826100b6155c02382a31a3e32446a98859006a3404a2e94e5109226340fb93b0806b012c01b805d008a00f402d8557005a26ec9e280251a3e1dec6aa8d5300c604440668821008e02441888105006a0b0403280592652572c31486b50b56093c6a34065806e08dc1358069288a22ea02fc06300be017402d855700ca3e64642804b006e017401e802d13764f14410802502160f9c0c54065809600f40168003201d018e025803d006e2f3c5d9833117b5) (q (ReplayFast.packedGroup 4 0x143b585f7002a005c20d8009004a16cc6aa85af1a8e34dc2d5826710be0a4483a8029001a107c49082230b12354c410887f09de008c69f400d87ca3e3400c40099a6e17dc148800d0011005e00b80270bee003c1774027800a0ee400b85f7005a0bba00bc5f72762263445a89d1000a106c00a83ad072e41d45ed8d01002e01ec024874302b2450a00cc41b1176343c00c83e91aa9003e1d68004800f15cc26a400182d6001c10a8427040a083406d8001004e11aa003c0f301b600b4003800f02e6160410b9555041a183c418804d06be08542138205129a00cc25883bb02d620cc01580e4800f001c10a8217040a5592007c56f003e0d7c1068205042a109c02680db0332003c1ba817302d62534013807103360bac1dd402b805e0aec28e4029802602ea005c5670015008e2ae80308013002483a401f874e001200ac005074e0026009800500120ebc2fe4009802614bc00283ad072e000c00a855f0046002400f83e51192347c2d0858d054650b200fc013003e037c15194d90145008e0288b60802b51cc5ed401380fe001428b803d010e012400983050eda015a009c005287600d40168029000a01fc28b82a3002600dc2c4804906e61d0c01593c5002a1ddca9a8023120e273c3d1855f1a3a06d4a724015804a354c6ab8d211a9e) (ReplayFast.packedGroup 3 0x2c0048d4d000e09bc00283ad17b60ebc6a9801f1a3e0034680800100325394151801a80034de400081ce801700246a68007000a003413785890092210c1b9837901b9001e6808005075a2f6c0c383af1aa6000c00f8d1f001a103c0048d4d004a01a44648d370aba34fc003800b16e100360048d4d001a174c69b400d801e2f6c6aa8d01081e00246a68005004a007c68f8069001a214c4ec8b71123a004c67783af1aa61ddca728d37061616ec00e87bf1a8d00360128d01001e2f6c0c3840f001235340028d1f00d20ebc0018d531192157469b8d3f00170964008800b036235546a38d2d13b2073407580408013))) (q (ReplayFast.packedGroup 2 0x12000c001072e0012000c0091a9a000400580070f9e34dc3b6831c800f00246a680010bb2002c9b08d1f1176001a005c0050ed60f94003c0011a0200246a68005075e0eb40018d5317b623242ae8d37002234fa000cd0100123534002801f1a3e0ebc1d680031aa62f6c003800107ca23242ab92fa8003) (q (ReplayFast.packedGroup 1 0x20342c387b3101e109c3fe88050cba1b2401e807f0eda00ec2c040078cba162401b8373084e000c36892f700de1aac01c877101f6119c38493b505d6) (ReplayFast.packedGroup 0 0x18005117e03cc00040058042162400380490009001e2c4846d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38800 : (runProg 6 (evenMask 217) (s38800,get4 s38800 0) p38800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h98 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3212,Z6730,(R u1 Z3 1)⟩,⟨Z695,(R (R Z3987 u22 22) u86 86),(R Z7596 u98 98),Z695⟩,⟨(R u90 Z1539 90),Z5032,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2477,Z5988,Z2477,Z2477⟩⟩,⟨⟨Z158,Z3324,(R Z6961 u98 98),Z158⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4261 u22 22) u86 86),(R Z7829 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z5195 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2645 u116 116),Z6166,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3559,(R Z7135 u98 98),(R u79 Z344 79)⟩,⟨(R Z1074 u86 86),(R Z4658 u42 42),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2128,(R (R Z5349 u22 22) u86 86),Z2128,Z2128⟩,⟨Z2865,(R Z6323 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u90 Z505 90),Z3741,Z7286,(R u90 Z505 90)⟩,⟨(R u90 Z1334 90),Z4857,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2291,(R Z5734 u42 42),Z2291,Z2291⟩,⟨(R u127 Z3049 127),Z6572,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 Z3233 63),(R Z6783 u98 98),(R u65 Z24 65)⟩,⟨Z720,Z4064,(R Z7689 u98 98),Z720⟩,⟨(R u92 Z1644 92),Z5051,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2519 49),Z6028,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3392,(R Z7017 u104 104),(R u100 Z187 100)⟩,⟨(R Z913 u86 86),(R (R Z4296 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5241,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u49 Z2717 49),Z6203,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z380,Z3616,Z7175,Z380⟩,⟨Z1181,Z4715,Z1181,Z1181⟩,⟨(R Z2183 u98 98),(R (R Z5371 u22 22) u86 86),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2917 49),Z6444,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z567,Z3793,Z7351,Z567⟩,⟨(R u92 Z1427 92),Z4901,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨(R Z3093 u28 28),Z6611,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3257 127),(R Z6842 u98 98),(R u1 Z43 1)⟩,⟨(R u79 Z747 79),(R (R Z4128 u22 22) u86 86),(R Z7724 u116 116),(R u79 Z747 79)⟩,⟨Z1765,Z5072,Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6083,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,(R Z7061 u104 104),(R u65 Z232 65)⟩,⟨Z961,Z4324,Z961,Z961⟩,⟨(R Z2024 u104 104),(R Z5292 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6228,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3661,Z7200,(R u65 Z434 65)⟩,⟨Z1248,(R (R Z4752 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2218,(R (R Z5406 u22 22) u86 86),Z2218,Z2218⟩,⟨Z2961,Z6526,Z2961,Z2961⟩⟩,⟨⟨(R u92 Z611 92),Z3830,(R Z7389 u116 116),(R u92 Z611 92)⟩,⟨Z1453,Z4933,Z1453,Z1453⟩,⟨Z2378,(R Z5847 u42 42),Z2378,Z2378⟩,⟨(R u63 Z3128 63),(R Z6651 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3291 127),Z6899,(R u1 Z101 1)⟩,⟨(R u15 Z765 15),Z4196,(R (R Z7760 u98 98) u116 116),(R u15 Z765 15)⟩,⟨(R u100 Z1853 100),(R Z5141 u42 42),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2576 113),(R Z6130 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3501,Z7105,(R u102 Z288 102)⟩,⟨(R u24 Z989 24),Z4512,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2096,(R (R Z5314 u22 22) u86 86),Z2096,Z2096⟩,⟨(R u63 Z2824 63),Z6276,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3697,(R Z7252 u98 98),(R (R Z483 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4786 u22 22) u86 86),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5491 u42 42),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u90 Z3004 90),(R Z6550 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z659 79),Z3875,(R Z7470 u104 104),(R u79 Z659 79)⟩,⟨Z1497,Z4955,Z1497,Z1497⟩,⟨(R u102 Z2394 102),Z5869,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3184,Z6686,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3218,Z6747,(R u1 Z7 1)⟩,⟨Z705,Z4020,(R (R Z7615 u104 104) u116 116),Z705⟩,⟨Z1553,(R Z5037 u42 42),Z1553,Z1553⟩,⟨(R Z2501 u104 104),Z5996,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R Z167 u36 36),Z3351,(R Z6982 u98 98),(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4266 u22 22) u86 86),(R Z7834 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R (R (R Z5201 u22 22) u42 42) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2665,Z6172,Z2665,Z2665⟩⟩,⟨⟨Z354,Z3575,Z7148,Z354⟩,⟨(R u24 Z1135 24),Z4676,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2134,(R (R Z5355 u22 22) u86 86),Z2134,Z2134⟩,⟨Z2873,Z6336,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z519 15),Z3758,Z7296,(R u15 Z519 15)⟩,⟨(R Z1364 u28 28),Z4881,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2302,Z5749,Z2302,Z2302⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3239 63),(R Z6811 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4104,(R (R Z7694 u98 98) u116 116),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5055,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6038,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3415,(R Z7031 u116 116),(R u1 Z200 1)⟩,⟨Z926,(R (R Z4300 u22 22) u86 86),Z926,Z926⟩,⟨Z1983,Z5246,Z1983,Z1983⟩,⟨(R u113 Z2731 113),Z6210,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3620,Z7180,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1190 24),Z4724,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2188 u98 98),(R (R Z5392 u22 22) u86 86),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u49 Z2929 49),(R Z6494 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z580,Z3800,(R Z7357 u98 98),Z580⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4910,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2347,Z5834,Z2347,Z2347⟩,⟨(R Z3097 u28 28),(R Z6620 u116 116),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3263 127),(R Z6847 u98 98),(R u65 Z63 65)⟩,⟨(R u79 Z751 79),Z4160,(R Z7731 u116 116),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z5077 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2542 49),Z6099,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,Z7071,(R u65 Z239 65)⟩,⟨Z967,Z4360,Z967,Z967⟩,⟨Z2029,(R Z5296 u42 42),Z2029,Z2029⟩,⟨(R u102 Z2787 102),Z6234,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3668,Z7226,(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),Z4765,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,(R (R Z5410 u22 22) u86 86),Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R Z6535 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z3847,(R Z7396 u116 116),(R u15 Z620 15)⟩,⟨Z1465,(R (R Z4937 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u102 Z2382 102),Z5853,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3151 127),(R Z6664 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3295 127),(R Z6910 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4212,(R (R Z7766 u98 98) u116 116),(R u79 Z785 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),Z5168,(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u49 Z2596 49),Z6140,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3519,Z7120,(R u15 Z308 15)⟩,⟨(R u92 Z1010 92),(R Z4622 u42 42),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R Z2107 u42 42),(R (R (R Z5320 u22 22) u42 42) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2837 127),(R Z6284 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z489,Z3716,(R Z7256 u98 98),Z489⟩,⟨(R u90 Z1322 90),(R (R (R Z4792 u22 22) u42 42) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2270 100),(R Z5635 u42 42),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3008,(R Z6555 u98 98),Z3008,Z3008⟩⟩,⟨⟨Z676,Z3881,(R Z7486 u116 116),Z676⟩,⟨Z1504,Z4988,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5918,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3191,(R Z6704 u116 116),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3222,Z6760,(R u1 Z12 1)⟩,⟨Z711,Z4038,Z7622,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5041 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),Z6008,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u100 Z177 100),Z3359,Z6990,(R u100 Z177 100)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4271 u22 22) u86 86),(R Z7846 u116 116),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1958 102),(R (R Z5205 u22 22) u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2671 u36 36),Z6184,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u24 Z363 24),Z3591,(R Z7156 u104 104),(R u24 Z363 24)⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z2166,(R (R Z5361 u22 22) u86 86),Z2166,Z2166⟩,⟨Z2880,(R Z6410 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z545 79),Z3762,(R Z7325 u104 104),(R u79 Z545 79)⟩,⟨(R u92 Z1376 92),(R Z4886 u42 42),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2315,(R Z5819 u42 42),Z2315,Z2315⟩,⟨Z3068,Z6596,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3249 127),Z6831,Z35⟩,⟨(R u15 Z737 15),Z4112,Z7703,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5061,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6060,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3432,Z7037,(R u1 Z211 1)⟩,⟨Z937,(R (R Z4306 u22 22) u86 86),Z937,Z937⟩,⟨Z1993,Z5257,Z1993,Z1993⟩,⟨(R u113 Z2739 113),Z6218,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3637,(R Z7185 u116 116),Z406⟩,⟨(R u24 Z1200 24),Z4736,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2193,(R (R Z5396 u22 22) u86 86),Z2193,Z2193⟩,⟨(R u113 Z2943 113),(R Z6507 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z593,Z3813,(R Z7374 u116 116),Z593⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4920,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2358,(R Z5839 u42 42),Z2358,Z2358⟩,⟨(R u92 Z3110 92),(R Z6632 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3267 63),(R Z6868 u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z757 79),Z4180,(R (R Z7745 u98 98) u116 116),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R (R Z5083 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2546 49),Z6106,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3488,Z7078,(R (R Z271 u22 22) u38 38)⟩,⟨Z973,Z4448,Z973,Z973⟩,⟨Z2050,Z5301,Z2050,Z2050⟩,⟨(R Z2801 u86 86),Z6250,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3684,(R Z7241 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1271 90),Z4772,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2238,(R (R Z5414 u22 22) u86 86),Z2238,Z2238⟩,⟨Z2992,(R Z6540 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),Z3860,(R Z7437 u104 104),(R u15 Z634 15)⟩,⟨Z1478,(R (R Z4944 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2386,Z5857,Z2386,Z2386⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3299 127),Z6915,(R u65 Z126 65)⟩,⟨(R u79 Z789 79),Z4236,(R Z7794 u116 116),(R u79 Z789 79)⟩,⟨Z1885,(R Z5176 u42 42),Z1885,Z1885⟩,⟨(R u49 Z2607 49),Z6150,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3543,Z7124,(R u15 Z320 15)⟩,⟨(R Z1046 u22 22),Z4636,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2112,(R (R Z5325 u22 22) u86 86),Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6292,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z496,Z3726,(R Z7273 u104 104),Z496⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z4796 u22 22) u86 86),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u100 Z2277 100),Z5693,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3012,(R (R Z6560 u98 98) u116 116),Z3012,Z3012⟩⟩,⟨⟨Z684,Z3886,(R Z7581 u104 104),Z684⟩,⟨(R (R Z1526 u22 22) u26 26),Z4998,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5943 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6712,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3226,(R Z6772 u104 104),(R u65 Z20 65)⟩,⟨Z716,Z4052,(R Z7630 u116 116),Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5046,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2512 49),(R Z6019 u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3375,(R Z6997 u98 98),(R u100 Z183 100)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4286 u22 22) u42 42) u86 86),(R Z7852 u116 116),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5218,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u49 Z2705 49),(R Z6195 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3601,(R Z7170 u116 116),(R u24 Z369 24)⟩,⟨(R Z1176 u88 88),Z4708,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2174,(R (R Z5367 u22 22) u86 86),Z2174,Z2174⟩,⟨(R (R Z2909 u88 88) u104 104),Z6428,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3767,Z7345,(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4894,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2328,Z5825,Z2328,Z2328⟩,⟨Z3082,(R Z6604 u104 104),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3253 127),Z6837,(R u1 Z39 1)⟩,⟨(R u79 Z743 79),Z4119,(R (R Z7715 u104 104) u116 116),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5067,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3439,(R Z7050 u116 116),(R u65 Z221 65)⟩,⟨Z948,(R (R Z4310 u22 22) u86 86),Z948,Z948⟩,⟨Z2002,(R Z5285 u42 42),Z2002,Z2002⟩,⟨Z2755,(R Z6223 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3644,(R Z7192 u98 98),(R u1 Z415 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z4747,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2211,(R (R (R Z5401 u22 22) u42 42) u86 86),Z2211,Z2211⟩,⟨(R u113 Z2953 113),(R Z6521 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z606,Z3820,(R (R Z7380 u104 104) u116 116),Z606⟩,⟨(R u92 Z1440 92),Z4925,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5843 u42 42),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3124,(R (R Z6643 u104 104) u116 116),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3271 63),Z6883,(R u1 Z90 1)⟩,⟨(R u15 Z761 15),(R (R Z4190 u22 22) u86 86),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R (R Z5087 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2550 49),Z6120,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3495,(R Z7097 u98 98),(R u102 Z277 102)⟩,⟨Z980,Z4484,Z980,Z980⟩,⟨(R Z2055 u36 36),Z5309,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z470,Z3690,Z7247,Z470⟩,⟨Z1287,Z4780,Z1287,Z1287⟩,⟨Z2248,Z5458,Z2248,Z2248⟩,⟨(R u90 Z2998 90),(R (R Z6544 u98 98) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z648 79),Z3866,(R (R Z7446 u98 98) u104 104),(R u79 Z648 79)⟩,⟨Z1493,(R (R Z4948 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2390,Z5861,Z2390,Z2390⟩,⟨Z3175,(R Z6680 u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,(R Z6929 u116 116),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4244,(R Z7816 u116 116),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5180,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6158 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3551,(R (R Z7130 u98 98) u104 104),(R u79 Z335 79)⟩,⟨Z1065,Z4648,Z1065,Z1065⟩,⟨Z2119,(R (R Z5344 u22 22) u86 86),Z2119,Z2119⟩,⟨Z2855,(R Z6311 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u90 Z501 90),Z3733,(R Z7277 u104 104),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4810,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u100 Z2283 100),Z5726,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u63 Z3035 63),(R Z6566 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z691,Z3980,(R (R Z7590 u98 98) u104 104),Z691⟩,⟨(R u90 Z1532 90),Z5009,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2465,Z5964,Z2465,Z2465⟩,⟨Z3201,Z6720,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3213,Z6737,(R u1 Z4 1)⟩,⟨Z697,(R (R Z3988 u22 22) u86 86),Z7603,Z697⟩,⟨Z1542,Z5034,Z1542,Z1542⟩,⟨Z2478,(R Z5990 u98 98),Z2478,Z2478⟩⟩,⟨⟨(R Z163 u36 36),Z3325,(R Z6968 u116 116),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4262 u22 22) u86 86),(R (R Z7830 u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z5196 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2652,Z6167,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z346 79),Z3560,(R Z7136 u98 98),(R u79 Z346 79)⟩,⟨Z1075,(R Z4660 u42 42),Z1075,Z1075⟩,⟨Z2130,(R (R Z5350 u22 22) u86 86),Z2130,Z2130⟩,⟨(R u24 Z2866 24),Z6328,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z507,Z3745,(R Z7287 u116 116),Z507⟩,⟨(R u90 Z1339 90),Z4877,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R Z6576 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3234 63),(R Z6786 u104 104),(R u65 Z25 65)⟩,⟨Z721,Z4072,(R (R Z7690 u98 98) u104 104),Z721⟩,⟨(R u92 Z1645 92),Z5052,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2520 49),Z6032,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z188,Z3395,(R (R Z7019 u104 104) u116 116),Z188⟩,⟨Z917,(R (R Z4297 u22 22) u86 86),Z917,Z917⟩,⟨Z1977,Z5243,Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z6204,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z390,Z3617,Z7177,Z390⟩,⟨(R u24 Z1187 24),Z4716,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2184 u98 98),(R (R Z5372 u22 22) u86 86),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z569,Z3794,Z7352,Z569⟩,⟨(R u92 Z1428 92),Z4904,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2343,Z5830,Z2343,Z2343⟩,⟨(R Z3094 u28 28),Z6612,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3258 127),(R Z6844 u98 98),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4132,Z7725,(R u79 Z748 79)⟩,⟨Z1782,(R (R Z5073 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2539 113),(R Z6091 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,(R Z7065 u116 116),(R u65 Z233 65)⟩,⟨Z964,Z4328,Z964,Z964⟩,⟨(R Z2025 u104 104),(R Z5293 u42 42),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6230,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3663,(R Z7220 u104 104),(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),Z4760,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2219,(R (R Z5407 u22 22) u86 86),Z2219,Z2219⟩,⟨Z2965,Z6527,Z2965,Z2965⟩⟩,⟨⟨Z613,Z3842,Z7390,Z613⟩,⟨Z1454,Z4934,Z1454,Z1454⟩,⟨(R u102 Z2379 102),(R Z5848 u42 42),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3138 63),(R Z6652 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3292 127),Z6901,(R u1 Z102 1)⟩,⟨(R u15 Z766 15),Z4202,(R (R Z7763 u98 98) u116 116),(R u15 Z766 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),Z5144,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6131 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3503,Z7106,(R u102 Z291 102)⟩,⟨(R u92 Z998 92),Z4538,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2102,(R (R Z5315 u22 22) u86 86),Z2102,Z2102⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3699,(R Z7253 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1319 90),(R (R Z4787 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5496,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3005,(R Z6551 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z660 79),Z3878,(R (R Z7471 u104 104) u116 116),(R u79 Z660 79)⟩,⟨Z1499,(R Z4959 u42 42),Z1499,Z1499⟩,⟨Z2397,Z5886,Z2397,Z2397⟩,⟨Z3186,(R Z6691 u116 116),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3219,Z6748,(R u1 Z8 1)⟩,⟨Z707,Z4032,(R Z7616 u104 104),Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5038 u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),Z5999,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z173,Z3352,(R Z6985 u104 104),Z173⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4268 u22 22) u86 86),(R Z7841 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R Z5202 u22 22) u86 86),Z1911,Z1911⟩,⟨(R Z2668 u36 36),Z6174,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u24 Z356 24),Z3578,(R Z7149 u116 116),(R u24 Z356 24)⟩,⟨(R u24 Z1136 24),Z4678,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2135,(R (R (R Z5356 u22 22) u42 42) u86 86),Z2135,Z2135⟩,⟨(R u24 Z2874 24),(R Z6340 u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3759,(R Z7297 u98 98),(R u15 Z531 15)⟩,⟨(R Z1366 u28 28),(R Z4883 u42 42),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2312,Z5750,Z2312,Z2312⟩,⟨(R u127 Z3061 127),(R Z6591 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3242 63),Z6816,(R u65 Z31 65)⟩,⟨(R u15 Z731 15),Z4105,(R Z7695 u98 98),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5056,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6040,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3417,(R Z7034 u116 116),(R u1 Z201 1)⟩,⟨Z934,(R (R Z4302 u22 22) u86 86),Z934,Z934⟩,⟨Z1984,Z5247,Z1984,Z1984⟩,⟨(R u113 Z2732 113),Z6212,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3632,(R Z7181 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1191 24),Z4732,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2189,(R (R Z5393 u22 22) u86 86),Z2189,Z2189⟩,⟨(R u49 Z2930 49),(R Z6496 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z586 u28 28),Z3805,(R (R Z7359 u98 98) u116 116),(R Z586 u28 28)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4914 u42 42),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2348,Z5835,Z2348,Z2348⟩,⟨(R u92 Z3101 92),Z6624,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,(R Z6865 u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z753 79),Z4168,Z7732,(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R (R Z5080 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2543 49),Z6100,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3464,(R Z7072 u98 98),Z244⟩,⟨Z969,Z4368,Z969,Z969⟩,⟨Z2038,(R Z5297 u42 42),Z2038,Z2038⟩,⟨(R u102 Z2791 102),Z6236,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3680,(R Z7238 u98 98),(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),Z4767,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,(R (R Z5411 u22 22) u86 86),Z2230,Z2230⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6536 u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3848,Z7397,(R u15 Z621 15)⟩,⟨Z1466,(R (R Z4939 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u102 Z2383 102),Z5854,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3152 127),Z6667,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3296 127),Z6912,(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4224,(R (R Z7767 u98 98) u116 116),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5169,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R Z6143 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3521,(R Z7121 u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4626,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2108 u42 42),(R (R Z5321 u22 22) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2840 127),Z6286,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3719,(R Z7258 u104 104),(R u90 Z491 90)⟩,⟨(R u90 Z1323 90),(R (R Z4793 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2272,Z5640,Z2272,Z2272⟩,⟨(R u90 Z3009 90),(R Z6556 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z677,Z3882,(R Z7487 u116 116),Z677⟩,⟨Z1510,Z4991,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5926 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6706 u116 116),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3223,(R Z6761 u116 116),(R u1 Z13 1)⟩,⟨Z713,Z4040,Z7625,Z713⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5043,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6010,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z179,Z3370,Z6991,Z179⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4272 u22 22) u86 86),(R Z7849 u116 116),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),(R (R Z5206 u22 22) u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2673 u36 36),Z6190,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z364,Z3593,Z7159,Z364⟩,⟨Z1168,Z4696,Z1168,Z1168⟩,⟨Z2168,(R (R Z5362 u22 22) u86 86),Z2168,Z2168⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6412 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z3763,Z7330,(R u79 Z550 79)⟩,⟨Z1393,(R Z4887 u42 42),Z1393,Z1393⟩,⟨Z2318,(R Z5820 u42 42),Z2318,Z2318⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3250 127),(R Z6832 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z738 15),Z4113,Z7708,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6062 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3433,(R Z7043 u98 98),(R u1 Z212 1)⟩,⟨Z939,(R (R Z4307 u22 22) u86 86),Z939,Z939⟩,⟨Z1996,(R Z5261 u42 42),Z1996,Z1996⟩,⟨(R u113 Z2744 113),Z6220,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3639,Z7186,(R u1 Z408 1)⟩,⟨(R u24 Z1201 24),Z4740,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2203,(R (R (R Z5398 u22 22) u42 42) u86 86),Z2203,Z2203⟩,⟨(R u113 Z2946 113),(R Z6508 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3814,Z7376,(R u92 Z599 92)⟩,⟨(R u92 Z1437 92),(R (R Z4921 u22 22) u86 86),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2364,(R Z5840 u42 42),Z2364,Z2364⟩,⟨(R u92 Z3113 92),(R Z6636 u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u63 Z3268 63),(R Z6878 u116 116),(R Z87 u98 98)⟩,⟨Z758,Z4184,(R Z7747 u98 98),Z758⟩,⟨(R u100 Z1797 100),(R (R Z5084 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3489,(R Z7079 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z974,Z4452,Z974,Z974⟩,⟨(R (R Z2051 u36 36) u38 38),Z5304,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2806,Z6252,Z2806,Z2806⟩⟩,⟨⟨Z455,Z3686,Z7243,Z455⟩,⟨Z1273,Z4773,Z1273,Z1273⟩,⟨Z2240,(R (R Z5415 u22 22) u86 86),Z2240,Z2240⟩,⟨Z2994,(R (R Z6541 u98 98) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),Z3861,(R Z7441 u116 116),(R u79 Z645 79)⟩,⟨Z1481,(R (R (R Z4945 u22 22) u42 42) u86 86),Z1481,Z1481⟩,⟨Z2387,Z5858,Z2387,Z2387⟩,⟨(R u127 Z3163 127),Z6674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3300 127),Z6916,(R u65 Z127 65)⟩,⟨(R u79 Z790 79),Z4238,(R Z7795 u116 116),(R u79 Z790 79)⟩,⟨Z1886,(R Z5177 u42 42),Z1886,Z1886⟩,⟨(R u49 Z2608 49),Z6152,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3545,(R Z7125 u116 116),(R u79 Z328 79)⟩,⟨(R Z1048 u22 22),Z4637,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2113,(R (R Z5326 u22 22) u86 86),Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z6300,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3727,(R Z7274 u104 104),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z4797 u22 22) u86 86),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u100 Z2279 100),Z5700,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3018,(R Z6562 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z688,Z3902,(R Z7585 u116 116),Z688⟩,⟨(R u90 Z1527 90),Z5000,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5956,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,Z6713,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3227,Z6775,(R u65 Z21 65)⟩,⟨Z717,Z4056,(R Z7631 u116 116),Z717⟩,⟨Z1606,Z5047,Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6020 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z184,Z3376,(R (R Z6998 u98 98) u116 116),Z184⟩,⟨(R u90 Z904 90),(R (R (R Z4288 u22 22) u42 42) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5219,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u49 Z2706 49),(R Z6196 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3613,(R Z7171 u116 116),(R u24 Z372 24)⟩,⟨(R Z1177 u88 88),Z4709,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2175,(R (R Z5368 u22 22) u86 86),Z2175,Z2175⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6430,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z3771,(R Z7346 u104 104),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4895,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨Z3083,Z6607,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3254 127),Z6838,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4120,(R Z7716 u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5069,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),(R Z6075 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,Z7052,(R u65 Z225 65)⟩,⟨Z949,(R (R Z4311 u22 22) u86 86),Z949,Z949⟩,⟨Z2003,Z5288,Z2003,Z2003⟩,⟨(R Z2774 u38 38),(R Z6224 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z420 1),Z3645,(R Z7195 u104 104),(R u1 Z420 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4748,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2212,(R (R (R Z5402 u22 22) u42 42) u86 86),Z2212,Z2212⟩,⟨(R u113 Z2955 113),(R Z6523 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3823,(R Z7381 u104 104),(R u92 Z607 92)⟩,⟨(R u92 Z1445 92),(R Z4930 u42 42),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2375,(R Z5844 u42 42),Z2375,Z2375⟩,⟨(R u63 Z3125 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3272 63),Z6888,(R u1 Z91 1)⟩,⟨(R u15 Z762 15),(R (R Z4191 u22 22) u86 86),(R (R Z7752 u98 98) u104 104),(R u15 Z762 15)⟩,⟨(R u100 Z1801 100),(R Z5131 u42 42),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2551 49),Z6125,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3496,(R Z7100 u104 104),(R u102 Z282 102)⟩,⟨(R u24 Z982 24),Z4492,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5310,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3691,(R Z7249 u98 98),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4781,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2249,Z5459,Z2249,Z2249⟩,⟨(R u90 Z3001 90),(R Z6546 u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z656 79),Z3868,(R Z7449 u98 98),(R u79 Z656 79)⟩,⟨Z1494,(R (R Z4949 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u102 Z2391 102),Z5863,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3177,Z6682,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z141,Z3319,Z6931,Z141⟩,⟨(R u79 Z794 79),Z4248,Z7817,(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5187,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6159 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3553,(R Z7132 u98 98),(R u79 Z340 79)⟩,⟨(R Z1070 u86 86),(R Z4649 u42 42),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R (R (R Z5345 u22 22) u42 42) u86 86),Z2121,Z2121⟩,⟨Z2859,(R Z6312 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z502 90),Z3735,(R Z7280 u116 116),(R u90 Z502 90)⟩,⟨(R u90 Z1331 90),Z4811,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u100 Z2285 100),Z5727,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3036 63),(R Z6567 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z692,Z3984,(R Z7593 u98 98),Z692⟩,⟨(R u90 Z1533 90),Z5011,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2468,Z5968,Z2468,Z2468⟩,⟨Z3203,(R Z6721 u98 98),Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3214,(R Z6745 u116 116),(R u1 Z5 1)⟩,⟨Z702,Z3992,Z7604,Z702⟩,⟨(R u90 Z1545 90),Z5035,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2479,(R Z5991 u98 98),Z2479,Z2479⟩⟩,⟨⟨(R Z164 u36 36),Z3326,Z6969,(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4263 u22 22) u86 86),(R (R Z7831 u104 104) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z5197 u22 22) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2656,Z6168,Z2656,Z2656⟩⟩,⟨⟨Z349,Z3561,Z7141,Z349⟩,⟨Z1129,(R Z4662 u42 42),Z1129,Z1129⟩,⟨Z2131,(R (R Z5351 u22 22) u86 86),Z2131,Z2131⟩,⟨Z2871,Z6330,Z2871,Z2871⟩⟩,⟨⟨Z512,Z3746,(R Z7290 u116 116),Z512⟩,⟨Z1341,Z4878,Z1341,Z1341⟩,⟨Z2300,Z5740,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6580,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3235 63),Z6807,(R u65 Z27 65)⟩,⟨Z722,Z4076,(R Z7692 u98 98),Z722⟩,⟨(R Z1656 u88 88),Z5053,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3412,(R Z7020 u104 104),Z194⟩,⟨Z922,(R (R Z4298 u22 22) u86 86),Z922,Z922⟩,⟨Z1978,Z5244,Z1978,Z1978⟩,⟨Z2724,(R Z6207 u104 104),Z2724,Z2724⟩⟩,⟨⟨(R Z400 u88 88),Z3618,(R Z7178 u98 98),(R Z400 u88 88)⟩,⟨(R u24 Z1188 24),Z4720,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2186 u98 98),(R (R (R Z5390 u22 22) u42 42) u86 86),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u49 Z2921 49),Z6447,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z576,Z3795,(R Z7354 u98 98),Z576⟩,⟨(R u92 Z1429 92),(R (R Z4905 u22 22) u86 86),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨(R Z3095 u28 28),Z6615,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3260 127),(R (R Z6845 u98 98) u116 116),(R u1 Z45 1)⟩,⟨(R u79 Z749 79),Z4140,(R Z7727 u116 116),(R u79 Z749 79)⟩,⟨Z1783,(R (R Z5075 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2540 113),(R Z6092 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,Z7066,(R u65 Z237 65)⟩,⟨Z965,Z4352,Z965,Z965⟩,⟨(R Z2027 u104 104),(R Z5294 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6231,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,(R Z7224 u116 116),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),Z4763,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,(R (R Z5408 u22 22) u86 86),Z2223,Z2223⟩,⟨Z2966,Z6528,Z2966,Z2966⟩⟩,⟨⟨Z618,Z3843,(R Z7392 u116 116),Z618⟩,⟨Z1457,Z4935,Z1457,Z1457⟩,⟨Z2380,(R Z5849 u42 42),Z2380,Z2380⟩,⟨(R u63 Z3139 63),Z6654,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3293 127),Z6906,(R u1 Z103 1)⟩,⟨(R u15 Z767 15),Z4204,(R Z7764 u98 98),(R u15 Z767 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z5165 u42 42),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2594,(R Z6132 u98 98),Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3505,(R Z7118 u98 98),(R Z294 u86 86)⟩,⟨Z999,Z4544,Z999,Z999⟩,⟨(R Z2104 u42 42),(R (R Z5316 u22 22) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2829,(R Z6282 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3701,(R (R Z7254 u98 98) u116 116),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1320 90),(R (R Z4788 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5506,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u90 Z3006 90),(R Z6552 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z669,Z3879,(R Z7472 u104 104),Z669⟩,⟨Z1500,Z4963,Z1500,Z1500⟩,⟨Z2401,Z5890,Z2401,Z2401⟩,⟨Z3187,(R Z6692 u116 116),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3220,Z6753,(R u1 Z9 1)⟩,⟨Z708,Z4034,(R Z7617 u104 104),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5039 u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6000,Z2503,Z2503⟩⟩,⟨⟨(R u100 Z174 100),Z3355,Z6987,(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4269 u22 22) u86 86),Z7842,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R (R Z5203 u22 22) u86 86),Z1912,Z1912⟩,⟨Z2669,Z6176,Z2669,Z2669⟩⟩,⟨⟨(R u24 Z359 24),Z3579,(R Z7154 u104 104),(R u24 Z359 24)⟩,⟨Z1148,Z4680,Z1148,Z1148⟩,⟨Z2163,(R (R Z5359 u22 22) u86 86),Z2163,Z2163⟩,⟨(R u24 Z2875 24),Z6344,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z539 79),Z3760,Z7306,(R u79 Z539 79)⟩,⟨(R u92 Z1369 92),(R Z4884 u42 42),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2313,(R Z5817 u42 42),Z2313,Z2313⟩,⟨(R u127 Z3062 127),(R Z6592 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3247 63),Z6817,(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4107,(R Z7696 u98 98),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5057 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6044,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,(R Z7035 u116 116),(R u1 Z206 1)⟩,⟨Z935,(R (R Z4304 u22 22) u86 86),Z935,Z935⟩,⟨Z1989,Z5254,Z1989,Z1989⟩,⟨(R u113 Z2733 113),Z6214,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3633,Z7183,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),Z4734,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2191,(R (R Z5394 u22 22) u86 86),Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z588 u28 28),Z3810,(R Z7360 u98 98),(R Z588 u28 28)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4916,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2351,Z5836,Z2351,Z2351⟩,⟨(R u92 Z3107 92),Z6627,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3265 63),(R (R Z6866 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z754 79),Z4172,(R (R Z7734 u98 98) u104 104),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5081 u22 22) u42 42) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2544 49),Z6102,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z247,Z3465,Z7074,Z247⟩,⟨Z970,Z4424,Z970,Z970⟩,⟨Z2039,Z5299,Z2039,Z2039⟩,⟨(R u102 Z2793 102),Z6242,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3682,Z7239,(R u65 Z449 65)⟩,⟨(R u90 Z1267 90),(R (R Z4768 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2236,(R (R Z5412 u22 22) u86 86),Z2236,Z2236⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6538 u98 98),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z3854,Z7422,(R u15 Z622 15)⟩,⟨Z1470,(R (R Z4940 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2384,Z5855,Z2384,Z2384⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3297 127),Z6913,(R u65 Z117 65)⟩,⟨(R u79 Z787 79),(R Z4228 u42 42),(R Z7768 u98 98),(R u79 Z787 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R Z5173 u42 42),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R Z6144 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3525,Z7122,(R u15 Z315 15)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨Z2109,(R (R Z5323 u22 22) u86 86),Z2109,Z2109⟩,⟨(R u127 Z2841 127),Z6288,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z492,Z3722,(R Z7265 u104 104),Z492⟩,⟨(R u90 Z1324 90),(R (R Z4794 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2273 100),(R Z5656 u42 42),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u90 Z3010 90),(R (R Z6558 u98 98) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z678,Z3883,Z7488,Z678⟩,⟨Z1516,(R Z4995 u42 42),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5935,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z6707 u116 116),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3224,Z6762,(R u1 Z18 1)⟩,⟨Z714,Z4044,Z7626,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5044,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6012,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3372,(R (R Z6994 u98 98) u104 104),(R u100 Z180 100)⟩,⟨(R Z887 u22 22),(R (R Z4282 u22 22) u86 86),(R Z7850 u116 116),(R Z887 u22 22)⟩,⟨(R u102 Z1960 102),(R (R Z5207 u22 22) u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2700,Z6192,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z365 24),Z3595,Z7165,(R u24 Z365 24)⟩,⟨Z1171,Z4700,Z1171,Z1171⟩,⟨Z2169,(R (R Z5365 u22 22) u86 86),Z2169,Z2169⟩,⟨(R (R Z2907 u88 88) u116 116),Z6416,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z3764,Z7331,(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4889,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨Z3073,Z6600,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3251 127),Z6835,(R u1 Z37 1)⟩,⟨(R u15 Z741 15),Z4116,(R Z7709 u116 116),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5065,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6063 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3434,(R Z7046 u104 104),(R u1 Z213 1)⟩,⟨Z940,(R (R Z4308 u22 22) u86 86),Z940,Z940⟩,⟨Z1998,Z5265,Z1998,Z1998⟩,⟨(R u113 Z2745 113),(R Z6221 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3641,Z7187,(R u1 Z411 1)⟩,⟨(R u24 Z1202 24),Z4743,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2204,(R (R (R Z5399 u22 22) u42 42) u86 86),Z2204,Z2204⟩,⟨(R u113 Z2947 113),Z6512,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z602,Z3816,(R Z7378 u104 104),Z602⟩,⟨(R u92 Z1438 92),Z4922,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5841 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u92 Z3116 92),(R Z6639 u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3269 63),(R Z6881 u116 116),Z88⟩,⟨(R u15 Z759 15),Z4188,(R (R Z7749 u98 98) u104 104),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R (R Z5085 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2548 49),Z6110,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3491,Z7080,(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z976 24),Z4460,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5307,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2808 63),(R Z6254 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z459,Z3688,(R Z7245 u116 116),Z459⟩,⟨Z1274,Z4776,Z1274,Z1274⟩,⟨Z2241,(R (R Z5416 u22 22) u86 86),Z2241,Z2241⟩,⟨(R u90 Z2995 90),(R (R Z6542 u98 98) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z646 79),Z3863,Z7442,(R u79 Z646 79)⟩,⟨Z1482,(R (R Z4946 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u102 Z2388 102),Z5859,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3164 127),(R Z6678 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3316,(R Z6925 u104 104),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z4240,(R Z7809 u116 116),(R u79 Z791 79)⟩,⟨Z1891,Z5178,Z1891,Z1891⟩,⟨(R u49 Z2610 49),Z6153,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3546,Z7126,(R u79 Z331 79)⟩,⟨Z1063,Z4638,Z1063,Z1063⟩,⟨Z2115,(R (R Z5340 u22 22) u86 86),Z2115,Z2115⟩,⟨(R u127 Z2850 127),Z6308,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z498,Z3729,(R (R Z7275 u104 104) u116 116),Z498⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z4798 u22 22) u86 86),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2281,Z5701,Z2281,Z2281⟩,⟨(R u63 Z3024 63),(R Z6563 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z3954,Z7586,Z689⟩,⟨Z1529,Z5006,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5958,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6714,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3228,(R Z6776 u116 116),(R u65 Z22 65)⟩,⟨Z718,(R (R Z4058 u22 22) u86 86),Z7632,Z718⟩,⟨(R u24 Z1621 24),Z5049,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2515 49),Z6024,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3378,(R Z6999 u98 98),(R u100 Z185 100)⟩,⟨(R u90 Z905 90),(R (R Z4290 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5220,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u49 Z2707 49),Z6200,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3614,Z7172,(R u24 Z373 24)⟩,⟨(R Z1179 u88 88),Z4710,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2178,(R (R Z5369 u22 22) u86 86),Z2178,Z2178⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6440 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z562,Z3773,Z7348,Z562⟩,⟨(R u92 Z1425 92),Z4898,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3085,Z6608,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3255 127),(R Z6840 u98 98),(R u1 Z41 1)⟩,⟨(R u79 Z745 79),Z4124,(R Z7717 u104 104),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5070,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2536 113),Z6080,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,Z7057,(R u65 Z226 65)⟩,⟨Z950,(R (R Z4312 u22 22) u86 86),Z950,Z950⟩,⟨Z2015,Z5289,Z2015,Z2015⟩,⟨(R Z2775 u22 22),Z6226,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z423 1),Z3647,Z7197,(R u1 Z423 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4750,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2214,(R (R Z5404 u22 22) u86 86),Z2214,Z2214⟩,⟨(R u113 Z2956 113),(R Z6524 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3828,(R Z7382 u104 104),(R u92 Z608 92)⟩,⟨Z1447,Z4931,Z1447,Z1447⟩,⟨(R u102 Z2376 102),(R Z5845 u42 42),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3126 63),(R Z6647 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3273 63),Z6890,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R (R Z4192 u22 22) u86 86),(R (R Z7753 u98 98) u104 104),(R u15 Z763 15)⟩,⟨Z1808,Z5134,Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6127,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z284,Z3498,Z7103,Z284⟩,⟨(R u24 Z983 24),Z4496,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,Z5311,Z2083,Z2083⟩,⟨(R u63 Z2820 63),(R Z6268 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3692,(R (R Z7250 u98 98) u104 104),(R Z481 u42 42)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4783,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2252,Z5462,Z2252,Z2252⟩,⟨Z3002,(R Z6547 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),Z3873,(R (R Z7450 u98 98) u116 116),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z4950 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u102 Z2392 102),Z5864,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3182,Z6683,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z146,Z3320,(R Z6936 u98 98),Z146⟩,⟨Z810,(R (R Z4254 u22 22) u86 86),(R (R Z7824 u104 104) u116 116),Z810⟩,⟨(R Z1896 u38 38),Z5189,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6160 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3555,(R Z7133 u98 98),(R u79 Z341 79)⟩,⟨(R Z1071 u86 86),(R Z4654 u42 42),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,(R (R Z5346 u22 22) u86 86),Z2122,Z2122⟩,⟨Z2860,Z6316,Z2860,Z2860⟩⟩,⟨⟨Z503,Z3737,(R Z7284 u116 116),Z503⟩,⟨(R u90 Z1332 90),Z4853,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u100 Z2286 100),Z5731,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3037 63),(R Z6568 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,(R (R Z3985 u22 22) u86 86),(R (R Z7594 u98 98) u116 116),Z693⟩,⟨Z1536,(R Z5029 u42 42),Z1536,Z1536⟩,⟨Z2471,Z5972,Z2471,Z2471⟩,⟨Z3208,(R Z6728 u116 116),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3215,Z6746,(R u1 Z6 1)⟩,⟨Z704,Z4018,(R Z7614 u104 104),Z704⟩,⟨(R Z1550 u86 86),(R Z5036 u42 42),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2493,(R Z5992 u98 98),Z2493,Z2493⟩⟩,⟨⟨(R Z165 u36 36),Z3327,Z6970,(R Z165 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4264 u22 22) u86 86),(R Z7832 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),(R (R Z5200 u22 22) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2658,Z6170,Z2658,Z2658⟩⟩,⟨⟨Z353,Z3572,(R Z7145 u104 104),Z353⟩,⟨(R u24 Z1130 24),Z4674,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2133,(R (R Z5352 u22 22) u86 86),Z2133,Z2133⟩,⟨(R u24 Z2872 24),Z6332,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3756,(R Z7291 u116 116),(R u15 Z518 15)⟩,⟨(R Z1362 u28 28),Z4880,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2301,Z5742,Z2301,Z2301⟩,⟨(R u127 Z3056 127),Z6584,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3237 63),(R Z6808 u98 98),(R u65 Z28 65)⟩,⟨Z723,Z4078,(R Z7693 u98 98),Z723⟩,⟨Z1659,Z5054,Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z6036,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3413,(R Z7028 u116 116),(R u1 Z199 1)⟩,⟨Z925,(R (R Z4299 u22 22) u86 86),Z925,Z925⟩,⟨Z1980,Z5245,Z1980,Z1980⟩,⟨(R u113 Z2727 113),(R Z6208 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3619,Z7179,(R Z401 u104 104)⟩,⟨(R u24 Z1189 24),Z4721,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2187 u98 98),(R (R Z5391 u22 22) u86 86),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2926 49),Z6448,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z578,Z3799,(R (R Z7355 u98 98) u104 104),Z578⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4909,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨(R Z3096 u28 28),(R Z6619 u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3261 127),(R Z6846 u98 98),(R u65 Z62 65)⟩,⟨(R u79 Z750 79),Z4144,(R Z7730 u116 116),(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5076 u22 22) u86 86),Z1785,Z1785⟩,⟨Z2541,Z6096,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3462,Z7067,(R u65 Z238 65)⟩,⟨Z966,Z4356,Z966,Z966⟩,⟨(R Z2028 u104 104),(R Z5295 u42 42),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2782 102),Z6232,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3666,Z7225,(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),Z4764,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,(R (R Z5409 u22 22) u86 86),Z2224,Z2224⟩,⟨Z2976,Z6532,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z619 15),Z3845,(R Z7395 u116 116),(R u15 Z619 15)⟩,⟨Z1464,Z4936,Z1464,Z1464⟩,⟨Z2381,(R Z5850 u42 42),Z2381,Z2381⟩,⟨(R u63 Z3140 63),(R Z6663 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3294 127),(R Z6907 u98 98),(R u1 Z104 1)⟩,⟨(R u15 Z768 15),Z4208,(R Z7765 u98 98),(R u15 Z768 15)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),Z5166,(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2595 49),Z6136,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z300,Z3517,Z7119,Z300⟩,⟨(R u92 Z1004 92),Z4546,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2105 u42 42),(R (R Z5319 u22 22) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2834 127),(R Z6283 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3703,(R Z7255 u98 98),Z486⟩,⟨(R u90 Z1321 90),(R (R Z4791 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2269,Z5607,Z2269,Z2269⟩,⟨(R u90 Z3007 90),(R Z6554 u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z671,Z3880,Z7479,Z671⟩,⟨Z1503,(R Z4984 u42 42),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5910,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,(R Z6703 u116 116),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3221,(R Z6757 u104 104),(R u1 Z10 1)⟩,⟨Z710,Z4036,Z7621,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5040 u42 42),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6004 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u100 Z176 100),Z3357,(R Z6989 u116 116),(R u100 Z176 100)⟩,⟨Z864,(R (R Z4270 u22 22) u86 86),(R Z7843 u116 116),Z864⟩,⟨Z1923,(R (R Z5204 u22 22) u86 86),Z1923,Z1923⟩,⟨(R Z2670 u36 36),Z6182,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z360,Z3589,(R (R Z7155 u104 104) u116 116),Z360⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨Z2165,(R (R Z5360 u22 22) u86 86),Z2165,Z2165⟩,⟨(R u24 Z2878 24),Z6348,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z543 79),Z3761,(R Z7322 u98 98),(R u79 Z543 79)⟩,⟨(R u92 Z1375 92),(R Z4885 u42 42),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2314,(R Z5818 u42 42),Z2314,Z2314⟩,⟨(R u127 Z3063 127),Z6595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3248 127),(R Z6829 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z735 15),Z4108,(R Z7702 u116 116),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5060,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z6052,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3420,Z7036,(R u1 Z207 1)⟩,⟨Z936,(R (R Z4305 u22 22) u86 86),Z936,Z936⟩,⟨Z1990,Z5255,Z1990,Z1990⟩,⟨(R u113 Z2738 113),Z6216,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3635,Z7184,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1199 24),(R (R Z4735 u22 22) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2192,(R (R Z5395 u22 22) u86 86),Z2192,Z2192⟩,⟨(R u113 Z2940 113),Z6504,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z590 u28 28),Z3811,(R Z7361 u98 98),(R Z590 u28 28)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4917,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2352,(R Z5838 u42 42),Z2352,Z2352⟩,⟨Z3109,Z6628,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3266 63),(R Z6867 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z755 79),Z4176,(R (R Z7741 u98 98) u104 104),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R (R Z5082 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2545 49),Z6104,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3467,(R Z7075 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z971 24),Z4426,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2040,Z5300,Z2040,Z2040⟩,⟨(R u102 Z2796 102),Z6244,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3683,Z7240,(R u65 Z450 65)⟩,⟨(R u90 Z1268 90),Z4769,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2237,(R (R Z5413 u22 22) u86 86),Z2237,Z2237⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6539 u98 98),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z632 15),Z3858,(R Z7434 u98 98),(R u15 Z632 15)⟩,⟨Z1471,(R (R Z4941 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u102 Z2385 102),Z5856,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3154 127),Z6671,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3298 127),(R Z6914 u116 116),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),Z4232,(R Z7780 u104 104),(R u79 Z788 79)⟩,⟨Z1871,(R Z5174 u42 42),Z1871,Z1871⟩,⟨(R u49 Z2606 49),Z6148,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3536,Z7123,(R u15 Z318 15)⟩,⟨(R Z1045 u22 22),Z4634,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2110,(R (R Z5324 u22 22) u86 86),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6290,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3724,(R Z7269 u116 116),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z4795 u22 22) u86 86),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u100 Z2276 100),Z5659,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u90 Z3011 90),(R (R Z6559 u98 98) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z683,Z3885,(R Z7578 u98 98),Z683⟩,⟨(R (R Z1525 u22 22) u26 26),Z4996,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5942 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,(R Z6708 u116 116),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3225,Z6768,(R u65 Z19 65)⟩,⟨Z715,Z4048,Z7628,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5045,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6016,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3373,(R Z6996 u98 98),(R u100 Z182 100)⟩,⟨(R Z888 u26 26),(R (R Z4284 u22 22) u86 86),Z7851,(R Z888 u26 26)⟩,⟨(R u102 Z1970 102),Z5211,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2701 49),(R Z6194 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z366,Z3596,(R Z7167 u116 116),Z366⟩,⟨Z1174,Z4704,Z1174,Z1174⟩,⟨Z2172,(R (R (R Z5366 u22 22) u42 42) u86 86),Z2172,Z2172⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6424 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z3765,(R Z7343 u98 98),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4891,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2326,Z5824,Z2326,Z2326⟩,⟨Z3074,(R Z6603 u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3252 127),(R Z6836 u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z742 79),Z4117,(R Z7713 u104 104),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5066 u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2533 113),(R Z6064 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z218,Z3437,Z7049,Z218⟩,⟨Z941,(R (R Z4309 u22 22) u86 86),Z941,Z941⟩,⟨Z2001,Z5267,Z2001,Z2001⟩,⟨Z2753,(R Z6222 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),Z3642,Z7191,(R u1 Z414 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z4744 u42 42),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2210,(R (R (R Z5400 u22 22) u42 42) u86 86),Z2210,Z2210⟩,⟨(R u113 Z2952 113),Z6514,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3817,(R Z7379 u104 104),(R u92 Z605 92)⟩,⟨(R u92 Z1439 92),Z4924,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5842 u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3118 u116 116),(R Z6640 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3270 63),(R Z6882 u116 116),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R (R Z4189 u22 22) u86 86),(R (R Z7750 u98 98) u104 104),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R (R Z5086 u22 22) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z275,Z3493,Z7096,Z275⟩,⟨(R u24 Z977 24),Z4468,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5308,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),(R Z6256 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z460,Z3689,Z7246,Z460⟩,⟨Z1280,Z4778,Z1280,Z1280⟩,⟨Z2242,(R (R Z5417 u22 22) u86 86),Z2242,Z2242⟩,⟨Z2997,(R (R Z6543 u98 98) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z647 79),Z3864,(R Z7445 u98 98),(R u79 Z647 79)⟩,⟨Z1491,(R (R Z4947 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u102 Z2389 102),Z5860,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3166 127),(R Z6679 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,Z6927,(R u65 Z129 65)⟩,⟨(R u79 Z792 79),Z4242,(R Z7815 u116 116),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z5179,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2632 113),Z6156,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3547,(R Z7129 u98 98),(R u79 Z334 79)⟩,⟨Z1064,Z4640,Z1064,Z1064⟩,⟨Z2116,(R (R Z5341 u22 22) u86 86),Z2116,Z2116⟩,⟨(R u127 Z2852 127),(R Z6310 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z500,Z3730,(R Z7276 u104 104),Z500⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4807,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u100 Z2282 100),Z5704,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u63 Z3025 63),(R Z6564 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,Z3958,Z7587,Z690⟩,⟨Z1530,Z5008,Z1530,Z1530⟩,⟨Z2454,Z5960,Z2454,Z2454⟩,⟨Z3200,Z6715,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3229,Z6782,(R u65 Z23 65)⟩,⟨Z719,(R (R Z4060 u22 22) u86 86),(R Z7688 u98 98),Z719⟩,⟨(R Z1629 u28 28),Z5050,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2518 49),Z6027,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3380,(R Z7000 u98 98),(R u100 Z186 100)⟩,⟨(R u90 Z910 90),(R (R Z4292 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5240 u42 42),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u49 Z2712 49),Z6202,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z375,Z3615,Z7173,Z375⟩,⟨(R Z1180 u88 88),Z4712,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,(R (R Z5370 u22 22) u86 86),Z2181,Z2181⟩,⟨Z2912,Z6443,Z2912,Z2912⟩⟩,⟨⟨Z565,Z3774,(R Z7350 u116 116),Z565⟩,⟨(R u92 Z1426 92),Z4899,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2339,Z5828,Z2339,Z2339⟩,⟨Z3092,Z6610,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3256 127),(R (R Z6841 u98 98) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z746 79),(R (R Z4126 u22 22) u86 86),Z7719,(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5071,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2537 113),Z6082,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3454,(R Z7058 u98 98),(R u65 Z227 65)⟩,⟨Z960,Z4320,Z960,Z960⟩,⟨Z2016,Z5290,Z2016,Z2016⟩,⟨(R (R Z2776 u22 22) u38 38),Z6227,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3649,(R Z7199 u116 116),(R u1 Z426 1)⟩,⟨Z1235,Z4751,Z1235,Z1235⟩,⟨Z2217,(R (R Z5405 u22 22) u86 86),Z2217,Z2217⟩,⟨(R u113 Z2958 113),Z6525,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3829,Z7388,(R u92 Z610 92)⟩,⟨Z1452,Z4932,Z1452,Z1452⟩,⟨Z2377,(R Z5846 u42 42),Z2377,Z2377⟩,⟨(R u63 Z3127 63),(R Z6648 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3274 63),(R Z6894 u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z764 15),Z4194,(R Z7758 u98 98),(R u15 Z764 15)⟩,⟨Z1817,Z5137,Z1817,Z1817⟩,⟨(R u113 Z2574 113),Z6128,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3500,(R Z7104 u116 116),(R u102 Z286 102)⟩,⟨Z986,Z4508,Z986,Z986⟩,⟨Z2095,Z5312,Z2095,Z2095⟩,⟨(R u63 Z2821 63),Z6272,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3694,(R Z7251 u98 98),(R (R Z482 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4784 u22 22) u86 86),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2261,Z5463,Z2261,Z2261⟩,⟨Z3003,(R Z6548 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z658 79),Z3874,(R Z7451 u98 98),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z4951 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2393,Z5866,Z2393,Z2393⟩,⟨Z3183,Z6684,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z152,Z3322,Z6960,Z152⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4256 u22 22) u86 86),(R Z7825 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R (R Z5193 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3557,(R (R Z7134 u98 98) u116 116),(R u79 Z343 79)⟩,⟨(R Z1072 u86 86),(R Z4657 u42 42),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,(R (R Z5348 u22 22) u86 86),Z2125,Z2125⟩,⟨Z2862,Z6320,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z504 90),Z3739,Z7285,(R u90 Z504 90)⟩,⟨(R u90 Z1333 90),Z4856,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u100 Z2288 100),(R Z5733 u42 42),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3045 127),Z6571,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,(R (R Z3986 u22 22) u86 86),(R Z7595 u98 98),Z694⟩,⟨(R u90 Z1538 90),Z5030,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2476,Z5980,Z2476,Z2476⟩,⟨Z3211,Z6729,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38800 ok38800)
