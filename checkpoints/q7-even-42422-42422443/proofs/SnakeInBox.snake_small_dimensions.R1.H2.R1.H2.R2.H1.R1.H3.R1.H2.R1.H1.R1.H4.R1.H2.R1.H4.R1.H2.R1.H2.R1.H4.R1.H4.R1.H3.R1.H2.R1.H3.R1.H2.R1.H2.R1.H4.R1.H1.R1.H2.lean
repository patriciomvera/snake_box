import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s29612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 1004423672310235144) (lf 1843345) (lf 1843345)) (node (lf 68727329415221) (lf 127553281785876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 11363716797751741530132) (lf 13825065000) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 12819251250) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 118759604551736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182836931262867980292) (lf 13087653934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705688218) (lf 7379535399074901999670) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990891) (lf 122609640243282) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 9002983993249698086980) (lf 2023647) (lf 2023647))) (node (node (lf 10477894764999764770828) (lf 864770297587630096) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57730333745161) (lf 119860189937736) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250187) (lf 8560199052099731406856) (lf 16846250187) (lf 16846250187)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 1333122668064743432) (lf 123155772080156) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361344659) (lf 122610042732556) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 8560118003799113007142) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508519) (lf 7084360467899201519662) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 1098983324787834936) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 8560235107285029503032) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 900825483422728227) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 136351656640566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 882780298318807048) (lf 1892455) (lf 1892455)) (lf 17249050873)) (node (node (lf 188431) (lf 7896026197850478526480) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 136353267253326) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 11140382732) (lf 7449927759) (lf 7449927759)) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 16174669969) (lf 900818886352863272) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 909808494965243924) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 9002956955159259398182) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784716) (lf 107212853018652) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 884831) (lf 778327) (lf 778327)) (node (lf 68727732019293) (lf 115462009143366) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14564139157) (lf 1008919579315667022) (lf 14564139157) (lf 14564139157)) (node (lf 15369576645) (lf 131953878499386) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 828737101985300488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 1564815) (lf 9150485859658302554128) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 136354475212896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 14764703756) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 900822184887795752) (lf 133602945179827) (lf 133602945179827)) (node (lf 136904298930391) (lf 1004418176765280294) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 101167015591986) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 113262784528424) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7600959377255090946100) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1004423676470984774) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 14496399448) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 1080981571400237142) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 119859653066816) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 118756383326216) (lf 136905372803303) (lf 136905372803303)) (lf 3408145)) (node (node (lf 319523) (lf 1008892084880736284) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 122609640030271) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 134148204101644) (lf 8255332435) (lf 8255332435)) (lf 3547567)))) (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 100067236438150) (lf 8855301932278463594524) (lf 100067236438150) (lf 100067236438150)) (node (lf 16175079569) (lf 122605478772748) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681444) (lf 891794097328144404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 15033172008) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139035) (lf 1004421476105519154) (lf 138003542139035) (lf 138003542139035)) (node (lf 136904835801273) (lf 134152767569976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 927848737702264884) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 8265006136212335362102) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 118754504335448) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 1098986069003436100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 981863889644093456) (lf 121506840682645) (lf 121506840682645)) (node (lf 12101532535098123517960) (lf 138551887888456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314408036) (lf 8560262102494514708488) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 134155384815628) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 108862791794726) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 7379535394676855488558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 14966882372) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 1044936275868319800) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 12885426211) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9298167919530025418806) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1098953083653816328) (lf 7986798663) (lf 7986798663)) (lf 17249018097)) (node (node (lf 1319067) (lf 102264245534736) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 8855419053356566134862) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 11945787404) (lf 16175194343) (lf 16175194343)) (lf 3506479))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 16174817425) (lf 1080962874132037672) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061472918) (lf 1004421474092253204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 12348489770) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 900827138327379996) (lf 1187983) (lf 1187983)) (node (lf 35737953558569) (lf 9150593962542034059310) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 891820491177246788) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619436) (lf 134153707094086) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14564139145) (lf 14631329882) (lf 14564139145) (lf 14564139145)) (node (lf 47834058006599) (lf 7896107289032050409536) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 101164197019656) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)) (node (node (lf 6509830173) (lf 136349106503696) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 138555109113976) (lf 15772377291) (lf 15772377291)) (node (lf 16175194345) (lf 891820483057057804) (lf 16175194345) (lf 16175194345)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837769598330101906) (lf 900825483422728232) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16711885015) (lf 122606687453222) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 111062620389426) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 119859854393384) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 8855337974269622157364) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 909407) (lf 134155183489116) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 134149546344456) (lf 136905372803273) (lf 136905372803273)) (lf 3178773)) (node (node (lf 1876149) (lf 95667980976156) (lf 1876149) (lf 1876149)) (node (lf 13893165199) (lf 1004384089891045384) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 7896107269240841109532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63227757748243) (lf 778252) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566708) (lf 8560280123490093989908) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416622741) (lf 1008923970718318632) (lf 12416622741) (lf 12416622741)) (node (lf 8191345281055680184474) (lf 14966784056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9187586568371679461560) (lf 8560172056890246201400) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 120953527591004) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 8560280150977884684358) (lf 8658067553) (lf 8658067553))) (node (node (lf 120957017759898) (lf 6715398548333900709904) (lf 120957017759898) (lf 120957017759898)) (node (lf 110514274869385) (lf 8855446071655795523656) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399517284) (lf 1044909887589253128) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 9298275991627431346204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254355) (lf 1004403881905946644) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 11140956198) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 927848735286345744) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 8855301942174068244526) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 14966931530) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376969) (lf 1080969471201927232) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 747672307753074696) (lf 16577798375) (lf 16577798375)) (lf 17248821441)) (node (node (lf 1826977) (lf 7896071233846752313360) (lf 1826977) (lf 1826977)) (node (lf 128107668906121) (lf 131955757547606) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911055) (lf 97863783038988) (lf 16040911055) (lf 16040911055)) (lf 3309875))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 30240126951443) (lf 900819985864507432) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526963769431) (lf 81371108990996) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 13153894442) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1008913529384468508) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 12986944728738600517664) (lf 1004423676336767044) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224719069) (lf 127556905664586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 972878684649324680) (lf 16107044899) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 8117396129536604045320) (lf 57731139051561) (lf 57731139051561)) (lf 3293449)) (node (node (lf 1319069) (lf 810733698323644444) (lf 1319069) (lf 1319069)) (node (lf 1663173) (lf 9150666044325327929434) (lf 1663173) (lf 1663173)) (node (lf 2105585) (lf 972886377069330444) (lf 2105585) (lf 2105585)) (lf 3522875))) (node (node (node (lf 9740205152083120300036) (lf 3195253) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1089973376620322962) (lf 1008911876090232872) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711885001) (lf 1826858) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554777) (lf 11946262578) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 138546786926627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 119858847760436) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1004423676739420234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 7453376426261984362564) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 7084252365015470014480) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 8855446067257749012544) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 8560172030501967134728) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293461)) (node (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 1974479) (lf 12818907144) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 9298059818845317169180) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668770955282) (lf 122608834625548) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028069) (lf 97867675353126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094371930116) (lf 3383707) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1499191) (lf 1080987063388209192) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004421476508172344) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8117459206319666413624) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237139) (lf 900827140340645946) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705568800) (lf 9150512902146787754038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 134155384815724) (lf 1908965) (lf 1908965)) (node (lf 8658034753) (lf 8560280160873489334360) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 98965710602256) (lf 270351) (lf 270351)) (node (lf 128107668906183) (lf 117661569302606) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211047) (lf 972858889278226444) (lf 7584211047) (lf 7584211047)) (lf 3244331))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 1071961176664227982) (lf 1008901980485435432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 14966489108) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 8560172046994641551398) (lf 7986798647) (lf 7986798647))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 113261375242286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 15570821224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 1008916280780783688) (lf 12416458901) (lf 12416458901)) (node (lf 1459205866317692932) (lf 8855337977568157040698) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015)) (lf 3195139)) (node (node (lf 1826971) (lf 9150449830861283524624) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 131956025983066) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 13153894412) (lf 1974385) (lf 1974385)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1080963973643681832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549291054346977352) (lf 12819152934) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 66528306077785) (lf 16375513130) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 107215269134376) (lf 3422773267) (lf 3422773267)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305049) (lf 1004413780866187334) (lf 15101305049) (lf 15101305049)) (node (lf 139105000128732) (lf 14093746258) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946378259) (lf 16644595832) (lf 1946378259) (lf 1946378259)) (node (lf 113812943986823) (lf 8855365002464456196160) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 107761266884616) (lf 66527500509225) (lf 66527500509225)) (lf 3260685)) (node (node (lf 1319057) (lf 900805692213231644) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1044953867785797644) (lf 7852679251) (lf 7852679251)) (lf 3440961))) (node (node (node (lf 13490004101) (lf 3252619) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412501) (lf 13422362664) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 120952655151146) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 972875383295377458) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182836931262867980292) (lf 900827139535339566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 138550545711156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1004421478253002834) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 891820485607211076) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 9150287701274697891856) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 113263120072776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 8117459179931387346952) (lf 7315742763) (lf 7315742763)) (lf 3473693)) (node (node (lf 56628540203047) (lf 102265050841116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843401) (lf 891817738707189768) (lf 1843401) (lf 1843401)) (node (lf 9224480056519836713138) (lf 111060607123476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 7896071240443822080028) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974417) (lf 74774039224328) (lf 1974417) (lf 1974417)) (node (lf 68727597867109) (lf 9932996628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 1387172460663054356) (lf 1008919572671741992) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 138003542139091) (lf 11946156082) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641107641) (lf 120958627840056) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243022086335799300) (lf 1008913530592428078) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 532543) (lf 7379562420672666271798) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1099000918718709842) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 8560280149878373056580) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 900799095143464976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12101460469257547055112) (lf 123158724870216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 137454927306954) (lf 7969939270536971042824) (lf 137454927306954) (lf 137454927306954)) (lf 3440927))) (node (node (node (lf 873778601320824964) (lf 3359067) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 120952655151116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513076) (lf 828753598149492774) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 1597475) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508503) (lf 98967723868206) (lf 65424767508503) (lf 65424767508503)) (node (lf 1567320846489067610) (lf 1099000916973879352) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255266875) (lf 9002956965054864048184) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642899) (lf 900825483422752832) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 138550679928886) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 891787497707765768) (lf 7986815079) (lf 7986815079)) (lf 17249050865)) (node (node (lf 778263) (lf 8264961079325340647440) (lf 778263) (lf 778263)) (node (lf 13490495625) (lf 138552290541646) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 891803990382395404) (lf 7449927727) (lf 7449927727)) (lf 3408175))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 1581201) (lf 927840484519739432) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061571270) (lf 1004413777510744084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 8560262118987189125158) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 878297595318222876) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 131953073193006) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1826924) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 118760544075846) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416458889) (lf 1080977173353726030) (lf 12416458889) (lf 12416458889)) (node (lf 13490495621) (lf 9150566947541339553850) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 9127149576) (lf 1908841) (lf 1908841)) (lf 3293443)) (node (node (lf 8191210140627507527822) (lf 117657408552976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 138553498501216) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723048) (lf 15570108428) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178809))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816485367955) (lf 12482723880) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101272279) (lf 1004421475300212774) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943320) (lf 8560118010396182773810) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013707411) (lf 548904) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 109963242962996) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 108858899685446) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 134154915053656) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1135024766928781398) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 123158187999296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 120955406614536) (lf 136904835915977) (lf 136904835915977)) (lf 3457297)) (node (node (lf 352291) (lf 1116978477548240924) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 105012487356424) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 91269397528596) (lf 8255332403) (lf 8255332403)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 126456052433063) (lf 9150449837458353291292) (lf 126456052433063) (lf 126456052433063)) (node (lf 1080987069697294480) (lf 122606686879756) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250681396) (lf 9002902902068126203924) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624369291) (lf 3309947) (lf 13624369291) (lf 13624369291)) (node (lf 12148170901) (lf 16107044904) (lf 12148170901) (lf 12148170901)) (node (lf 120410684874907) (lf 122607492759602) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360920) (lf 7305793459875714990136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 122610042896472) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 8117540278809540624454) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575444) (lf 1008885487810969616) (lf 87971467575444) (lf 87971467575444)) (node (lf 13490512069) (lf 8043744296414825070664) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 972852293551194120) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 9150566931048665137180) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 747678908379611156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982748852) (lf 118758396592166) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11745222795) (lf 878301992559493136) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 102266258800686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 13289119814) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 9003056044246666379320) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 12885450816) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 7379562422871689527354) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 6789068426640514777096) (lf 7986798631) (lf 7986798631)) (lf 17249018081)) (node (node (lf 1319063) (lf 7379562399781945344016) (lf 1319063) (lf 1319063)) (node (lf 15638143177) (lf 9298167932724164952142) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 882803388063301644) (lf 16175194287) (lf 16175194287)) (lf 3522863))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 1135006070465789992) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 990873288258060308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 972878680487821354) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 927848736091652124) (lf 1187977) (lf 1187977)) (node (lf 66524816023607) (lf 7084369478396991160372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619420) (lf 115462277578826) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828750302433935496) (lf 15033172003) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 47834057990151) (lf 8043681241621995257920) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 7231952413996934955016) (lf 66528037642341) (lf 66528037642341)) (lf 3178761)) (node (node (lf 4362346513) (lf 138548129792016) (lf 4362346513) (lf 4362346513)) (node (lf 14698504331) (lf 9150566962934502342742) (lf 14698504331) (lf 14698504331)) (node (lf 1974511) (lf 972885277557686284) (lf 1974511) (lf 1974511)) (lf 3391803))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1089973376620331187) (lf 927847081589604392) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136904298930377) (lf 1099000915765919782) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445145505848) (lf 118759201898546) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 123158389325864) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780468) (lf 113261777895476) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 15570141288) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 9298122889031309770816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063176) (lf 7305793433487435923464) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195157)) (node (node (lf 15302295684) (lf 7379508363183486566428) (lf 15302295684) (lf 15302295684)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 7231925398996240449556) (lf 16443662547) (lf 16443662547)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 8043681221830785957916) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668972421186) (lf 1826828) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028083) (lf 828753594659717158) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206973497100812292) (lf 3441021) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16443187381) (lf 1117010363385823272) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675162) (lf 1004411580903374904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302006923448) (lf 882806689282687032) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691175955) (lf 13087719478) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 122610311331932) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 9003002008747719229510) (lf 8658067521) (lf 8658067521))) (node (node (lf 120956816408724) (lf 7084333429808762830864) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564270279) (lf 9150593976835685220424) (lf 14564270279) (lf 14564270279)) (node (lf 1639378441600868452) (lf 9003056017858387312648) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3506473))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 864786790262095912) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587159) (lf 9932627988) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 134151559610406) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 13087408144) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 14966997074) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 115461874925636) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563860617) (lf 927851487487967304) (lf 14563860617) (lf 14563860617)) (node (lf 1728707) (lf 7600959380553625829434) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863)) (lf 9482761497348356702400)) (node (node (lf 1269911) (lf 8043645186436697161744) (lf 1269911) (lf 1269911)) (node (lf 8560262138234951729288) (lf 136353804124246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 12348489740) (lf 16040911023) (lf 16040911023)) (lf 3326259))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 63225878454323) (lf 927841584031383592) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882121) (lf 1099000914557960212) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393817) (lf 13556596778) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422724115) (lf 107214061027368) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 8855256909476329340980) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537184) (lf 107759388057668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975708) (lf 134153975529546) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 972878685320429704) (lf 16107044931) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 98531217821732469624815622) (lf 9298059838636526469184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313)) (lf 3326217)) (node (node (lf 10805813393) (lf 819740897712603164) (lf 10805813393) (lf 10805813393)) (node (lf 1810635) (lf 9298276025712291807322) (lf 1810635) (lf 1810635)) (node (lf 1990771) (lf 1044943972181000204) (lf 1990771) (lf 1990771)) (lf 3350935))) (node (node (node (lf 9731907719) (lf 3277173) (lf 9731907719) (lf 9731907719)) (node (lf 1482805) (lf 1080969471201902632) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 122608700391466) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775554745) (lf 134152364916786) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 138546787147816) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 123157382692916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892581) (lf 111057922941002) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 7969885260326791331908) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 85771570872336) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 882780301003620360) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326229)) (node (node (lf 30239321546759) (lf 7379517370382741323804) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695889) (lf 14966390792) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 8560117993903508357140) (lf 16846315731) (lf 16846315731)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019272) (lf 113260167282716) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605361377491) (lf 111057050353676) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 101166210285606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 1117015860944044072) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 990893079467360312) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 8560181064089500958776) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (node (lf 1441222253865320480) (lf 119858981978166) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 747672307484426248) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 1044953868054364248) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 7896017190651223769104) (lf 778273) (lf 778273)) (node (lf 119310502125705) (lf 119860592590926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211023) (lf 1044916484389896204) (lf 7584211023) (lf 7584211023)) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 1581231) (lf 1135002771930857512) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 1004410478975811604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 9002893904764476096550) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 1080971122617221136) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 8265069182209072152622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 15571083368) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 13154222148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563942549) (lf 1080973874818842696) (lf 14563942549) (lf 14563942549)) (node (lf 11953940559313576148996) (lf 9150485882748046737466) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 1237135) (lf 9298023783451228373008) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 136354072559706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 13288128524) (lf 62129856946281) (lf 62129856946281)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 1116992771199516712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248956297302) (lf 14966636582) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 1044946171204288554) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 109955995164712) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 7896071253637961613364) (lf 12416639157) (lf 12416639157)) (node (lf 17248821465) (lf 1004418178912763974) (lf 17248821465) (lf 17248821465)) (node (lf 140754468896988) (lf 134154512400466) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3959660571) (lf 16913031292) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 9150512907644345892928) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 108860778528776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293453)) (node (node (lf 1581217) (lf 927827290380107804) (lf 1581217) (lf 1581217)) (node (lf 61028197556295) (lf 9298276037806919712880) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 118754504278028) (lf 7852679219) (lf 7852679219)) (lf 3473729))) (node (node (node (lf 13490069641) (lf 3375481) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864341) (lf 1008916274136809512) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 122610311200810) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283609) (lf 107764488110136) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1243008891726479364) (lf 927848737299611694) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 104466155454618) (lf 8265105214304626065460) (lf 104466155454618) (lf 104466155454618)) (node (lf 1925351) (lf 990907373118521426) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 8117540277710028996676) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069837) (lf 783705503087001616) (lf 51129237069837) (lf 51129237069837)) (node (lf 57730333745221) (lf 8043708267617806041160) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255266891) (lf 8560181037701221892104) (lf 8255266891) (lf 8255266891)) (lf 3490077)) (node (node (lf 56628540137479) (lf 9150422815860589019164) (lf 56628540137479) (lf 56628540137479)) (node (lf 1974473) (lf 1004411577682149384) (lf 1974473) (lf 1974473)) (node (lf 2007157) (lf 115458653700116) (lf 2007157) (lf 2007157)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 8043645193033766928412) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079625) (lf 122604674187272) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867061) (lf 134150351650836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885902347) (lf 3539321) (lf 2885902347) (lf 2885902347)) (node (lf 12416622771) (lf 1135020364117164072) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439131) (lf 14966734898) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185305) (lf 127555697705016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 1080971124630487086) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 7600923349557583544374) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 990910671653404760) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958111) (lf 1044942872938086468) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875817996) (lf 9664004112) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12101532526851584983048) (lf 131954818023496) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727060930667) (lf 8560235080896750436360) (lf 68727060930667) (lf 68727060930667)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 136349911810076) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 127550328922124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863540) (lf 9002839861568947552294) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 8264952088618760306734) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567305453124927516) (lf 13154902084) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255135803) (lf 8560262128882793775160) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 927847081589604387) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1044909887320064008) (lf 7047274567) (lf 7047274567)) (lf 17249050849)) (node (node (lf 778255) (lf 9150404794865009737744) (lf 778255) (lf 778255)) (node (lf 128107668906181) (lf 8265105228598277226574) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449731119) (lf 1044926379994693644) (lf 7449731119) (lf 7449731119)) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 12080021544) (lf 1974465) (lf 1974465)) (node (lf 8191327264458147414166) (lf 1004418175557320724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 8560280133385698639910) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971768328) (lf 878301993364799516) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813353) (lf 136351119769646) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 16375513183) (lf 1843423) (lf 1843423)) (node (lf 70926889492573) (lf 120959567364166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14563942537) (lf 1135020368882270286) (lf 14563942537) (lf 14563942537)) (node (lf 1026930679425286276) (lf 7600959383852160712768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 1044909887320309768) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 2214830097) (lf 123154966773776) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 136355548954736) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200706664) (lf 884748) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309881))) (node (node (node (lf 22541129293829) (lf 3441009) (lf 22541129293829) (lf 22541129293829)) (node (lf 133603213615283) (lf 1008908577555300392) (lf 133603213615283) (lf 133603213615283)) (node (lf 136903762043081) (lf 990883183862710310) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445950943288) (lf 107764085456946) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 1597480) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 7896107282434980642868) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 122608834936902) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 127558113624156) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 131954281152576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301)) (lf 3490065)) (node (node (lf 417827) (lf 1134992876326158364) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 74773166129160) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 747678909252026388) (lf 7718199347) (lf 7718199347)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 126455515504774) (lf 9298023790048298139676) (lf 126455515504774) (lf 126455515504774)) (node (lf 1728595) (lf 105015708942348) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 972858890620960788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 111061010333835) (lf 3375485) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443154611) (lf 16643981352) (lf 16443154611) (lf 16443154611)) (node (lf 138003407855771) (lf 1099000916571226162) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 7969876246530466807864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925125) (lf 1008913530995081268) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 9150449851752004452406) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 1099000919121363032) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 8560262136579375169606) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084564) (lf 1116971880478474256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 8265123239698251857992) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639371844329750628) (lf 9002983960264349253640) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 9150593952646429409308) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1004393986301149204) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 120957419880486) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 878304191582781456) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 7379562416274619760686) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 14966898758) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 1098979471933669432) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376981) (lf 13087801408) (lf 12416376981) (lf 12416376981)) (node (lf 1614019) (lf 7600923351756606799930) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663)) (lf 17249018049)) (node (node (lf 1319055) (lf 7600923328666862616592) (lf 1319055) (lf 1319055)) (node (lf 14564270217) (lf 119861129461846) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 972875381952888844) (lf 16040943823) (lf 16040943823)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 837769590141796392) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1044916484390510612) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1044936275599491114) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 7379517383576880857140) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1004418178778546244) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553884) (lf 118760812511306) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 972865490509791368) (lf 15033172035) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 98531217821735768226848834) (lf 8265042170506912530496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454227497) (lf 7305739390291907379208) (lf 62129454227497) (lf 62129454227497)) (lf 3211529)) (node (node (lf 6509830161) (lf 9150566924451595370512) (lf 6509830161) (lf 6509830161)) (node (lf 15772246155) (lf 9298167937122211463254) (lf 15772246155) (lf 15772246155)) (node (lf 17248952553) (lf 1044942872669356044) (lf 17248952553) (lf 17248952553)) (lf 3440955))) (node (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089971177462849682) (lf 12885426216) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101272265) (lf 122607894986794) (lf 15101272265) (lf 15101272265)) (node (lf 113643749955257345633878072) (lf 120958225186866) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 131954482479144) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1004421477716131914) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 134155988795496) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 8855419045659984740416) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465828) (lf 7969876220142187741192) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227925)) (node (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 1695945) (lf 860288693024784392) (lf 1695945) (lf 1695945)) (node (lf 16443662515) (lf 7453286327881157722132) (lf 16443662515) (lf 16443662515)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 8265042150715703230492) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470404365078690807826) (lf 107758515421196) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641320629) (lf 11140415526) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1206980094371930122) (lf 3539325) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16443154581) (lf 1135024762163740712) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029609626) (lf 1004413779926663224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854496202495295672) (lf 9002893914660080746552) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838659603) (lf 1008913531129298998) (lf 5838659603) (lf 5838659603)) (node (lf 1441187619047669792) (lf 9150485880549023481910) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443580645) (lf 1099000919389798492) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 972892975481421906) (lf 8658034801) (lf 8658034801))) (node (node (lf 120957017759892) (lf 95667175669776) (lf 120957017759892) (lf 120957017759892)) (node (lf 15638012103) (lf 9298167929425630068808) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 801722100888010764) (lf 1957999) (lf 1957999)) (lf 3162411))) (node (node (node (lf 1122437) (lf 3375457) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 927837185984806952) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254343) (lf 12819005460) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 7305793449980110340134) (lf 7986896983) (lf 7986896983))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 109962840309806) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 14967079004) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 118760409858116) (lf 16846250203) (lf 16846250203))) (node (node (lf 14564139159) (lf 13423370312) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (lf 3162371)) (node (node (lf 1269903) (lf 8265006115321614434320) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 972878680487821324) (lf 16040714415) (lf 16040714415)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 63225878470707) (lf 12214255656) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769417) (lf 1004400584578973734) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295513) (lf 14764703786) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 100059182333987) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 7379562419573154644020) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 122608700719172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946164) (lf 120960372670546) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972878685320413320) (lf 16107724912) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 98531217821735768159698950) (lf 113262583201856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 828737105475076104) (lf 66528037642281) (lf 66528037642281)) (lf 3178765)) (node (node (lf 12953329821) (lf 837755296490520604) (lf 12953329821) (lf 12953329821)) (node (lf 1810629) (lf 9150666047623862812768) (lf 1810629) (lf 1810629)) (node (lf 7986913395) (lf 1098989367538040844) (lf 7986913395) (lf 7986913395)) (lf 3375425))) (node (node (node (lf 13490004103) (lf 3309941) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579221) (lf 1116998268757737512) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 122609640030250) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 7969876243231931924530) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 878301994572759086) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 131953475846196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 122609103372362) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 8117459212916736180292) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 8264843985735028801552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 9150666030031676768320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449416) (lf 9002893888271801679880) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375389)) (node (node (lf 56628540153895) (lf 100066027552796) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893181585) (lf 882810539452432392) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 1333122668064743462) (lf 117658213859356) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120410953375891) (lf 115455096930316) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 7231952430489609371686) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1140973579) (lf 3473791) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796951) (lf 1135030259721961512) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555816989) (lf 1044940129259290680) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 891813888537444408) (lf 8389615707) (lf 8389615707))) (node (node (lf 1499287) (lf 1008913531397734458) (lf 1499287) (lf 1499287)) (node (lf 12953526433) (lf 123157516910646) (lf 12953526433) (lf 12953526433)) (node (lf 2007269) (lf 828737101985054728) (lf 2007269) (lf 2007269)) (node (lf 8657969217) (lf 1098997064119713880) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 7084369458605781860368) (lf 221207) (lf 221207)) (node (lf 128106595147913) (lf 123159127523406) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 81371108376588) (lf 7584210991) (lf 7584210991)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 1433745) (lf 819754091852234792) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 891794096455729172) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 8560181054193896308774) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 85764591607836) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 884799) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 13826023502) (lf 12416360585) (lf 12416360585)) (node (lf 11953940559313576148996) (lf 119859250413626) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 8117315064743311228936) (lf 16577781927) (lf 16577781927)) (lf 3227907)) (node (node (lf 1564823) (lf 109960827043856) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 14093533196) (lf 70926084186217) (lf 70926084186217)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 1135007169977434152) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510664) (lf 1004410480183771174) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528305946681) (lf 1098989367538040874) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 109964249595944) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 8265006135112823734324) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272225) (lf 1004421477447696454) (lf 15101272225) (lf 15101272225)) (node (lf 1056891) (lf 120960775323736) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 9298086860234290741312) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 111059801817096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326221)) (node (node (lf 1843361) (lf 10469310492) (lf 1843361) (lf 1843361)) (node (lf 12322848423038629232654) (lf 122606687084582) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896979) (lf 1098997064119549964) (lf 7986896979) (lf 7986896979)) (lf 3506497))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387139475112869908) (lf 1117002666804314152) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 104576584825608357357961242) (lf 134155384815658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 108863999754296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1243022086335799314) (lf 11677319203) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 137451705688242) (lf 8855401024664405458996) (lf 137451705688242) (lf 137451705688242)) (node (lf 1990887) (lf 1004423677276291154) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8560262135479863541828) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 819734300642836496) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 8265069196502723313736) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 891787500258377736) (lf 7181262891) (lf 7181262891)) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 7379562406379015110684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646737) (lf 1004413776705437704) (lf 1646737) (lf 1646737)) (node (lf 68727597867123) (lf 118757188632596) (lf 68727597867123) (lf 68727597867123)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 286725) (lf 286725)) (node (lf 127005875298439) (lf 8265006121918684200988) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101141137) (lf 81370235961356) (lf 15101141137) (lf 15101141137)) (node (lf 66528306044981) (lf 882786898073387028) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 101716973740181) (lf 14362001448) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 1004411580500721714) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956054201) (lf 12348915768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12147925139) (lf 1116999921649516590) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1004423677678944344) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 9003056050843736145988) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 963849490866176016) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532535098123534344) (lf 136352864600136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930661) (lf 8117540244724680163336) (lf 68727060930661) (lf 68727060930661)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 138548935098396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 7248535564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 107763280150566) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956875) (lf 107212047712272) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846489067548) (lf 13154115652) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114248065300118170422165562) (lf 972878681830260792) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14429642887) (lf 927847081589628992) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 9150593966940080570422) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 74774038544392) (lf 7047274535) (lf 7047274535)) (lf 17249050817)) (node (node (lf 86441664369572614215221262) (lf 7379535378184181071888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502109321) (lf 8265123242996786741326) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194347) (lf 1098969576328445964) (lf 16175194347) (lf 16175194347)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3260771) (lf 4764803079) (lf 4764803079)) (node (lf 1974417) (lf 1008905279020367912) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571222) (lf 972858889748545556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 11945787434) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 878304192388087836) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 138550143057966) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 16376389748) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 127556637229126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14564139169) (lf 14362894422) (lf 14564139169) (lf 14564139169)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 97865662087176) (lf 62129454243881) (lf 62129454243881)) (lf 3326211)) (node (node (lf 4362346525) (lf 131951059927056) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 16175194345) (lf 16375513100) (lf 16175194345) (lf 16175194345)) (lf 3326265))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816619585683) (lf 1116994970222805032) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564384969) (lf 1004423674323501094) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 108863597101106) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 117660831105064) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 8265042163909842763828) (lf 16711622837) (lf 16711622837)) (node (lf 827427) (lf 1099000917913403462) (lf 827427) (lf 827427)) (node (lf 974959) (lf 14764834908) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 1117012562409111619) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 9127690248) (lf 136904835899593) (lf 136904835899593)) (lf 3522833)) (node (node (lf 1482885) (lf 7084333436405832597532) (lf 1482885) (lf 1482885)) (node (lf 16040714439) (lf 666607518017028104) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 9932455956) (lf 16577896691) (lf 16577896691)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 109961632350236) (lf 126456052375686) (lf 126456052375686)) (node (lf 50033618214931) (lf 1564684) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 9002983966861419020308) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702322573461) (lf 16912449576) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 12819300408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812229816) (lf 8117450199120411656248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 810733704834072708) (lf 900827140072210486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1044956066809110620) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 972886378411655238) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 1134986279256391696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147973) (lf 9150566955237920948296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868458) (lf 8560280116893024223240) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 9150666010240467468316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 127554489745446) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 900827137522073616) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 105564793733166) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 13556768842) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563860629) (lf 1080969471201902627) (lf 14563860629) (lf 14563860629)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 666607518889443336) (lf 16040927463) (lf 16040927463)) (lf 17248952513)) (node (node (lf 1564833) (lf 105562780467216) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 123159664394326) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 1044932977064558604) (lf 16040943791) (lf 16040943791)) (lf 3277107))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 32439284441139) (lf 864791188308672552) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348809) (lf 81371108728852) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 1098979471933243434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 7600878312461798129716) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695256) (lf 1004421477313478724) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067245789) (lf 120959835799626) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 972878685320429716) (lf 15033983072) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 98530627489893313900199942) (lf 8855337980866691924032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 7969822176946659196936) (lf 66527500738601) (lf 66527500738601)) (lf 3227913)) (node (node (lf 6510092321) (lf 9150593946049359642640) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 107759387836428) (lf 1974505) (lf 1974505)) (lf 3506491))) (node (node (node (lf 9740205152082650513412) (lf 3178869) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089973376486105234) (lf 963875879145439272) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16711950553) (lf 1564714) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 136352529055784) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 117659824472116) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 990902975072010314) (lf 942115) (lf 942115)) (node (lf 2105591) (lf 16375513196) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 702640709391581200) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 9298140903429819285568) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461640) (lf 8117450172732132589576) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277077)) (node (node (lf 30239724216359) (lf 8264952078723155656732) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843407) (lf 9127321608) (lf 1843407) (lf 1843407)) (node (lf 16577880275) (lf 801722104780570644) (lf 16577880275) (lf 16577880275)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 9150485866255372320796) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512451469747699730) (lf 108858027065356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 1044926379994726438) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 1008926169741606952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1004418177973239864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 7969885253729721565240) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320504) (lf 113261912113206) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638241477) (lf 127550597431391) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 9002984000946279481426) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 7379508356586416799760) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 9298276015816687157320) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 9932275724) (lf 7584211051) (lf 7584211051)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 16040452239) (lf 11677319208) (lf 16040452239) (lf 16040452239)) (node (lf 48934106488855) (lf 9932890132) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 7969876236634862157862) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 981891930814890000) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 15570108479) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 120959433146436) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747849) (lf 963880284506996808) (lf 10805747849) (lf 10805747849)) (node (lf 1459221259681833026) (lf 8265042167208377647162) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911047) (lf 7231871349203642138632) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 1564827) (lf 8855301925681393827856) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 1044936275599491084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 1008906378532012072) (lf 63225878437907) (lf 63225878437907)) (node (lf 12691900407449987498056) (lf 1004403883113906214) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 70926621122649) (lf 15570108458) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3422740499) (lf 107214597963816) (lf 3422740499) (lf 3422740499)) (node (lf 11511308765289750364200) (lf 7600923348458071916596) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12987084341976450662432) (lf 1099000917779185732) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 140754468946140) (lf 127557442535506) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 8043708263219759530048) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 9002839845076273135624) (lf 62129453998121) (lf 62129453998121)) (lf 3244301)) (node (node (lf 15100813469) (lf 864776894657396764) (lf 15100813469) (lf 15100813469)) (node (lf 14765605060) (lf 9298240000213807661152) (lf 14765605060) (lf 14765605060)) (node (lf 8255348851) (lf 972892974139195404) (lf 8255348851) (lf 8255348851)) (lf 3408193))) (node (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864371) (lf 1135012667535654952) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 122610042732586) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 7969939293626715226162) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004465157) (lf 878304193596047406) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532957843482) (lf 136351522422836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8560181070686570725444) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 8855139796094808195088) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 9298239982621621616704) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 7969885227341442498568) (lf 7315742795) (lf 7315742795)) (lf 3391773)) (node (node (lf 30239724199943) (lf 9150404801462079504412) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174932113) (lf 1004410478170505224) (lf 16174932113) (lf 16174932113)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440712) (lf 119857237147676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605092909203) (lf 118753631862796) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461493) (lf 7969822193439333613606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973575) (lf 3506559) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508531) (lf 1117024657037197352) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 122607895412792) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 9002902921859335503928) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 1080971125435793466) (lf 1761431) (lf 1761431)) (node (lf 17248559289) (lf 131953610063926) (lf 17248559289) (lf 17248559289)) (node (lf 1876165) (lf 9126903816) (lf 1876165) (lf 1876165)) (node (lf 8657838145) (lf 1099005860212736104) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 100065222246416) (lf 221199) (lf 221199)) (node (lf 14564270277) (lf 131955220676686) (lf 14564270277) (lf 14564270277)) (node (lf 7449960527) (lf 828753594659684364) (lf 7449960527) (lf 7449960527)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1974447) (lf 864790088797028392) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1004411578487455764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 9002902911963730853926) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224988445433233416) (lf 85766403588124) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 119858445107246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1564780) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 111063962566726) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563844233) (lf 963883583041880142) (lf 14563844233) (lf 14563844233)) (node (lf 1459221259480481796) (lf 123157785346106) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (lf 3260675)) (node (node (lf 1826967) (lf 8265042144118633463824) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 14496235532) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473719))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 864793387331960872) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956297288) (lf 1004411579695415334) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 70926621024345) (lf 118754504278058) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10134659219) (lf 113254932701224) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 8855301945472603127860) (lf 12953526455) (lf 12953526455)) (node (lf 9445746397716005191840) (lf 990900776048754758) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056887) (lf 127557845188696) (lf 1056887) (lf 1056887))) (node (node (lf 3959644179) (lf 1008923977362178134) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 117660629778496) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 115457848393736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375377)) (node (node (lf 15101075617) (lf 963856087935942684) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 122608834625599) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 1099005860212703244) (lf 7986896947) (lf 7986896947)) (lf 3522881))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 1387172460663054386) (lf 1135017065582231592) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 104576584825608357357895706) (lf 11945893938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 115461069619256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1243022085866012676) (lf 11677491246) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1126004372998078618) (lf 8855446060660679245876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 115455969452114) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 972885278900027460) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 837748699420753936) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819)) (lf 3359007)) (node (node (lf 88859811084653856798556166) (lf 7600923335263932383260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974497) (lf 990866691188293640) (lf 1974497) (lf 1974497)) (node (lf 66528306159669) (lf 120956211920916) (lf 66528306159669) (lf 66528306159669)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p29612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125e26384968927131c2494491898e124224ac4c70929412e197904aa08b0b84822504188ce4102806c33320193f3e28e8fce9ecf13247b34f75861e3dd2836c799041e14d41d94fbd8a7e3ef23c0c781034d41ae018833ca0d30404833cf2f0679419628a856d09fa188a3c7c87f0f1d1ef643f87bca0c7059c0c550618412082c82fc01109e607aa82ec60d20b70cf482cc7eb10e9415e0699024a0ab1dc443a505380aa412410650518a7a14d4346504f83ba11b40a9504d80a201741d9504b80ba14fc1b55049815e02ac011433d864a0cf2823c4ff003a0832822c30f0c86047415d5043897a1c7c26944278666109a820c11f203d40fe0e3903d82b6060a81dc1c91082060c3bec7e10ef9406e0e7901aa07307640a550378d5e0bf226bc4bd09ad0d1601b8344a06b13242628472a06714d42b850318b52169c282502f861e047415b502d907221f643f887ca05714d42b650299a5a347c0bf8d62a04f1bbc37b86d2a04b0c9401880ff1e5e0cf2213c5f7084d408e0b2818aa0431c8c36a501f899219241ad8448884f03bc213501d87660f8c1b5501b897a1c7c2698f9d16194066262846d03ba1c9426f42ff861a0bfa80bc1a90366052a3cfc579010213c4112884b0fa61e7a80ac1b1037e052a0c7d00903a206cc0c7501381ca10a2808c16f0601403e028820ea01b131c2648422a01714f429c870884b3079412c500983a2052a803c33301ca109a802c6af05fd3e4e3918f9286431c9c19050038666109a429c525008e157c03788530ea320cc3a8500183b2054a7ffc11d05793ff629a820a9e9b0c2c0ed83208f433d343d04ffb814208c2152c52b0bbe0a9427882010e92212a7fcc1d3096e3fd2180c30d06013fde18686af06013fd60b381909fe71c3430286ca9fe316cc2d785049fdf10bc22e4fed83c602041134f0d87660f9c1b54ef39e1a3bf41bc8ef29e1b0dfc1b98f0c9fd71bdc37686929fd31c3c3654fe7823e111a7f2c02f067d3f8e0d481b302990cfe288833e9fc314442bc832503c6020401782270f2a0cfa3f5c8330fd53f7e0d481b302a53f7628f8fdb807a07aa7ecc51d0c451dc641987709faf17342e487089e5f1fb43b9c7d30ee51aee27a84f70d751e6629f8f2e8f170c2c39881df06411d8e39386d68c6f073438d84bd0b3a0c2405082ed106a20ec44c88690efe1e8444b876310ce3f5411880c1018617042e18527008a020401385790a12089c3ce8799106621e43a188450f16003c2788201022618dc0d386eb02ae1a5c1804fd58b3a0c24050822e86371c4418181cf06353f4e38983189fa312f438d84d49f9f0a540aa4fcd9f561c843844fcb865e132c264836a9f93021c11247ad910e1eb27e3c29102ab00e40f5415182a206ac0aa4fc581de10aa154c30705510cee015833b00d63f0e3a687e49e430c0c7904fc180560cea7dfc32f00ae02cc1b54fbd80ba08d41064fbb86061c6c7cd8fa11f731f547dbc8990f413ed641b8fb391221dda7d8c11f02a53ebe38d84bd0b360f847d6c5c31e9a201a7d5c6ab0d5214127d4c30b06413e9e28a86810ad93e960ae847e9f4716742e14fa18b3a07bc1184f9f897a073c79084d51f3b1f7441ec83f10793e6e18382c91e413e6608e81db05be054a7cbc6a502c20bd27cac30d0d6e3e4e2d38708832b17dc077826c8327064c0d481949f0713c47c185909f2309e406981009f1f14b402583528e9b22243a64f8d808e01ba34ac6af0e111a4634a86ef0d213e2e36385909f131cdc3f14f8789f213cc1cb83669f0b13c47c1c855110e210a7c0c6c70c1d3dfe2bb858c9efb0c9419f4f7b8af216327bcc1d1029d3dde19d85911ee31f9c42cc87910b11e567b887948e831d04439860e9eeb193409482ba9ee7032c03e47fb8ff63dc644387e29edf0064009807c9edb04dc09581c29ed7144c018833e9ed303540804f678c9a04a42234f658392069c269877f113220d23b7c8610edd3d8e0d3882511221e02342c7fb110e1d5233cc66f0cf21c2233ac6750d0a1c227b0c5351ebf0acc2c9c059041d163e2c984e30b1d3d7609c812d03853d6e2bb85909eb30cb41d283449ea71adc17e4007800e00147a940df81c2037c0e14f578882193a36dc4cb0b6a0faa36cc6d90dda1b6a795c28f1e553d561f689da9ea7176c12c4f51823a0b6c0a5478d8a32147478347498e921e327a4c0a300ca3d2428f80251e7e0fb45404f4f8dd6170c44b8f4d9132218a7a5c8870ff51fbe28e81ea8e6f1cdc3f74f498056009c6dc4f47910e1e527a2c01f021d3d0e00380030af208927a0c11f03851f1e3a487c690271d04409484f80ba14fc14c820e8e771cec42747af8e821eba3f8c73b0fe13cfe19683449e7b1d143ce4f3b8b221fec44388549007173c2b7479781c6043a3a2c74510051e263c488890f2d1e1e44387869e73031479bc83b1e6b21a43b141258246049c0114121824a04840114f33823604640114f318142030a797c05d041d2c36181831a850f0a1c315c0e304d9189631584f70c49296e58682d105860b3c52d4b0d9e5e2c341628a749e5f0b1c1698a4e938727244e2845113853cb61b483ed06d53cae07185ed04d93ca60d581b303213c9e0e8811d02a53c960d681b5032135de1b8837f06f635da791c0e30046140c1374339864a0ce2790c1cf0631) (ReplayFast.packedGroup 6 0x1cec3f25115861a44527fdc0331ff6008a8a1d07f09a5450608e814ea27f05a42568190a27b13d42808626a27714543135139904a20da89bd0af1e4144d63bd87dca267028c06051318a3a189a897c5b904951ebe08f844a8e7f1ebc39f512d82c60594011512b82d20642894c8630b81449e2ab8067211144960b38ff6a23f12dc88f51238dde1bdc36b51218eba217a88fc1931f9e1b6288ec6af0dad446e40383dea233191438451178b4a0f7a88ac6b305fe444e2f88708a0e741cc1eb51118fba20f426b510f8e8a1e0a886c02f012d442e35b8300a2131ab425586d6a20f03cc0a751058dfe08e2881c4a10e221352880c83b10ce3cd441a8fb70142167487fcfa3111e085c06150fd82b61a7c17b50fb8a363cfa7a0c4c91e8143e658686cd21ef21cc3eb47f98ff220ea87ac109020a008a879c80d109143c640c843aa1df118c7d850ed839e41e2875d0970b81215e39d8856a1a71c7486950e99e6e135a873cfb70ebd43960dd814aa1c7077426f50e1814a0f8286fc1c7094241e286ec6b9092d05660ac81828c73113c1a4863b022e10ea2d1c69f02b60c142508711039212f441a88370f923ecc43982f705ea060c0c286cd0d963cc404085790bb6034c2c688551e8e1eb4421822504b218e42d18846a1b7047415d50a38b36428a86cc0a307c20de42e150d78142435658690af0181434e85b886d0b8143467d98780a19f058423f50cd835a06ec0a650cb8a6a4326028820ca18f14d410650c58e262c32861c59b07bd430603380c2a17f14fc1b450bd82ba127c85dc69d08fd42e60b986b90929171637f84488b7f171437085bea16f071c85ac71d161942ce0518b0d2163030c857c7650fb942b638f8b0ca15700d40f550a99f6a0612853c83d0f5141e638f9078a14b054408e82eaa147028c1ef50a18a2a15c284fc8670b8542762cd909b86920f82436c7df10d9426601a901ca12f423c26b50959ff601f2849c59b0b85424626a908f907a21aa846c5a50461422e29a900ea113030c843cfc10b85421640987e8a1071a7423e50818376054a83fc873106d41f6837907b9e6e030a83ccb0d0fba20f426a50778fd61e0a83ac039203b14640f54fff908e20d27fdc04d009e070a7e9c7430f053ce679c906e9f93069c4244fc18ece21b27d2c51320b93e7e1ab84489f371a7443c4f938146030a7c8c7110942134a7c5c03120b93e063e888409eef03bc2fb826e9ecb004400d810e9e631b2c28786cc8c6f0c3431b4f2d866240723cfc1e30f3d228625e8f64913f0c947bb489d861e3ffa152c1e10549214e1bc885286770c9419d489b8a1e3e0244cc50f1f15225e1818f9e91231aac7c9488f86123fea444c3031fa50cfe192833e910f0c947e0487f8afa3f2243cc4bf1f4921a638f8f9a907f00c47c8422f861208ba113c1e3044d08960f182249067072c79844d5897a13521a6c32706990d4e193835285570c1c155420183c208020ffc1e103fd07f60f081fc84630c2411843bf86520efa153c307054d096e0f2825a86330c0c18c431786060c5a18ac303062920a61978f2c8fc300c419c4337864a0cda20bc32b082d0d3e193834e86a30c9c1a84355864e0d52209c32b08251056195841488ff12fc23f43df89860f7a23dc4bf08f51f7e3f087de8fa31f843e847c18fc21f023d5c7e10f551d9e3f08766834f20fc0d3477b907e1dea406c83f10191f4e41f88288ecb20fc3b2400f8fa6003a3aec7d30eb91d4e3e987528f671f4c3d9474390661d0a3adc8330eb52056419881490cf21a4433480b90d2202a3fcc8690ff11e9e43487a68f2321a43c847b990fe1ee240cc87f10311fde43f87f690e722444474825912220923e5c8910f951ede44887b6908f2264423474791321d1a411c8991045205e44c8816900f226440347c991321f223ddc8990f7521864308872905f2184417482190c22082416c87910591ffe43c87fe8eaf21e43ab481f9112207a421c88710851cd644387349023221c40846eb913a1baa445c8a10dd5212e44d86ea9093227c3754847912e1baa353c88b0d4d13c642384f0908b21142784843908613c23c2c84b09e11e0e42484f0834f1e140d3477f8f06069a3a3c77f034d003e3a3800e8e871d0c007473f8e7e003a39ec73d001d1ce639c800e8e6b1cd40074777839212f426a883711221ddc0ad8183111e1a7c365883511321f2413c82f4a0e70f8c1e742f3860a0bca17ac30505e90bde18282f688fb12fc23e443b898210ea1eec4c307b90f8626183e0877b0ca41de43c186520f021ddc32907751066195841889a712f426944cf897a133a268c4bd09a1410e0e79042a06f0c3481b4345865a0d12190c30b06413f9e2648fe6a00b0c3480250138666404a838c2e31e9941be0e68fd09e431c7c7904fc58bee3f127b5c3251ed53e1e0298f869f2f0c147cb4f8f864e3e3a7acc5171eb13d4e1868f528f1b147c3c64239862208e21f5c4cb07d5123e263848e879f0cc41e742b9861e0ae215ec30f05790afe18782be88470ccc21142fd861a0bf217dc30d05f510ae199842a884b0ccc2124369865e0da2225c4c9089511262648448888f132422342b7861e0ada15dc30f05750dae197836a86cf0cbc1b34363865e0d8a1b2c32f06c910a619984288887132422144458992111226fc4c509bd)) (q (ReplayFast.packedGroup 6 0x2f0a932c5ed04dd493e01680d50656493c7f252638d7a12e2930d0591ef9497e26484c71f89497626484c709960d8c1b284fb24b700641e7525981fe495e82a860ea4ab1bec37986d6a4a717b4314439b873648f2928c1c9211e1352927cf2f01f5493622c924b903e1f92924c71d0b36072c923d09f0631491638d906f211f423c2e152438e3a0c5a84fd09f0fb543de87b86ca9f1b1fb43a98f8c90a3218442852418992131c91f500d8bd6403291fc0e508493f161998fc4981730648258c0aa47b014c1b2523b944e48e624d8a1ea46f1ae40b9830090df144c43788750f5a1fac003833ca1f31c4c34e90f8966f144459b50bf80ba42fa91ac7290d251a5639186948abb45142ae523386f6143433082150abd47b628591eca4631a242b8522f8a6a487a916c53306cd1d663b78758a45719642ad52298106024a09ac147026a070a913c1d10315488e0419222a44b14941bc804706a1488e2bb83bea44315e47f6521f855a083a90ec6af0da9486e29283790abd4866156826ca42f1dcc07f5215823e1112902c36f067947d637b86ef238b187c36a51918c9a4642894c16f05f53eee14791289f7342147be4cc98e3e13520f9c1e103e607d47e94c8fa18a1d1c3ea4c818af2164262cc6830c4d22163ef888497f3218442d4bf58e320c625f1c4f50a0218823a4c7490fd92ce639a8768966f3df47b8858c9667091c2b74b018cb61832554c0d501fd269e2bc889890d3020c1df421198b247141088bf1004e303a108cbe318de31648e2821110d22fe44d38bf506f233224d3cc5906da0c44187820b09e608240088f3e90d3078c62c8311061e082c2908209007e48141088bf9167216e412383ff07f60fc46408869197e32ac60785090af20c9c040858d191e2152434c30d061e0c4418589a714c22cac5808aa9166e2ccc2d2888f1f7221a259ccc59240a0c44185824b016e0ff41f98401167232040f1831118b20c3c1058521041200fc1088cbf1956303c2848579064e02049018755191f1cd412b884296730c341878311061629845958b0115522cdc59c8b33014a3eea5fcd1f519712f8e8fa8cb918b24714108830f06220c2c2868bf9067a1fb43ae8209007e485c2dc824b016e31bc9018be3242a323a90bc31118b20c3c1058521042247145fc850d067a1f9439d855d191e08645f84c8f98b20c44187820b09e6485c61a8fc7191d485e62c92051902034c188830f20c209cc81252158fda1d4c10c806ea42717ac80152118bd61412907c6510ad53f0e015833d1f8601b2906c42d200547fe10c802b23fd48060159200a4171e5419e4bf986e20dfc5fc520981ba1cd2903c2c916414746187830b23a14816186830f0622082400d827109fa082a901c0810125480619e91ff8fda1d4c03751fd8ea201ba8fdc579108547d68fa8c58a3ef142c13c91f6a3f3204c3fa51f78bb647b2108c30f062214fc02e8210a3eb0c3c1888ffca3e744d40c151f1885e2eca1a6c525069915f60298368810f021c2be83c0a3df020c04b43458a360e8c1a251ed8cb218328f5c5eb0c4147a607785f704e13d6601d8f58a3cf218c2e147b18bb6034c3d882cb23cb03fc82a860ca3c717b41355121a242025a8f0c081012d477e32c8af6a3bb0de4292804706a5476e21e9006a3b3179406e8416874f146c1d383448f6309643d891d78ee203fa8e8d1cd05d50ea61d491d0a3ab176c30651d3948a0b2456c51d18a2e0d128e7c5cf0495473637a870323971a340a0868aa39300d43f751c7802a07aa8e2c30f0622470e0288208a38316742e051bf860a1a7c42351bd835a06d40c551bb8e3a43560e590d4a373107c22551138bea444a8dbc633049e0b1c15346cd8d3e1b328dac76901fd46ce0529116a2eb047c0a6481b833e030a40bc1cd014645d426b480b8146206c40b880b106a0f8437091a4a3630114015806f1f860ce283fc1730d72124a0b1c71120fd02a6395868e814f029c054802280ef05940b1807700e6008a8d7d0af063146b60ad91ab8d3e0bd28d4c64b057d469e388849b09a944ce0e69132a34b073426b51a38c76045c15551a18f7a1f328cfc4a1151d1f063e08840a33b0484011825f0575466e2cd85c0a333219c3bc5197893e2f0a854d0a909a5465631982aaa327154c54c50938aaa424a8c8c1290895463e3188666a31b058c0c5518b81da03a40e151898aae0e1a8c3c3af0ae5461618681670385460e0b38300a30305a41e48494a2c3045c8b0517f8f961f5a8a3d147067942b60e790aca19f1a94867517d82ce4012894c5ed0c4d15d642391288ae715cc2798574a1ff167405087750ef23edc79a886721fd45ee1e783d6a207028c0e2910322f33cdc06051778392440a31bd1010c6d45668ac8182a2eb0f7c8b9c80b107545c615b864704dd45be1278f96a2db093c17a5165822e45928b5c0e304d145a60948448a2cf047c224507f89a641fc365516589820c1431d824f05521f04445516386660cc424851618c760aa2878c3cb02e21252404d0f11011457e08b863b1f91457603080c2a2b71a7c34e8b42a2b31dec3e751578f961e8a868d0d10305455602285271fa51dde2508776a2a7047c7cf510f87c20f7c292910f078145463b8879ca29f057c17a514d8126452e3ae87eca2931d0c3ce415981ea05628a3c55f228b) (ReplayFast.packedGroup 6 0x149429385211962318c1cd8c5d195a1324265838d06c52f7e1498fdc87373344292852709c213242658bdf0736412c82b8c5524be33f4630439b99a200c42708c0b0a4a149c1cd926f17be0cf43f187ad09d6148462f8ccf20ae321c2f6828904da006c1074ccf85320ab464380d304b12f7e29285271962318c5ef8c0a873714942938cb118c6302c1cd8bdf86fe05245f5439b99a200c429285271962318c27084eb0a42417419e85490fda1d4c5ef8c5f1f960e6c01f806f17d52f7e26584c9209632b25eec4c909962f7c8258bdc9963149429385431a0249bc6588c5d1a0e31b2658c54318da14942938d0124de11346588c0b0a4203cc0df81b1029a0b6c9358cce9a0f196427084eb06f63e2a680c5250a4e34048068c609a03341c680851b1fb5341e1498c0a9a0331741bd854318da138467ec0d52049302e2a18c0b18d933ae643904b18a9302e0df81b11816441a630c4c9099631848258cda99a3150c6364c0b8a8631b46058ccd81e64052605cccd24be14941cd8cdb027e2eb460580d50a4e315c07f877110ea33449378cd78a3a0a348554cd189c213ac5804c0b8a4e14942a18c6d005a302a666cccd037e1c0415d85250a4e148480a839b199f403c62f4ccd8a862fee0798c6c97d713242658bfb20962faa658c5fb0a4a149c37987010a861a2c8ef8c6298fb32b426484cb2096316a62bc4c90996324c8258c56981713242658c0a98f71324265923c985f31147e28c2e98ef0dd41b88cce98eb073479c4c7383c614248fd4c6d8d82304a633c0e3051609bc27b81ea8d831b0461c4c018d8e2f22369c49f0d8b12845db46c199861b4c1e983d11976142436086c518f631cc192924118ea3f943f48861180217643044c019f9e31f2304c6c70c112e9e8a2833c8d8b0f4465d92410d8a2e9c7e78cd6974f32ec1e892410d8a30042848ba70ba6319c68185e51fc2323417680e3051609ba633c51d052a49543144c019976149c2928fcf24dd2e9e192857903c62e9a362c57903c6142436283251a16319c67e85d9174f41dc7f246c58af2078c2848ccd18ba1b1466846c187a232ec284865118ee49045d386c118e6333462e8cd119ae078c2bc86c586561b1c2ec8f828d830ed436286c118fa196c0a08c6c974f0a5492a86248d8300bc67586c118011b161b6837106fe497409f8bfa8d8315e4040802f0a12131425d84c70996227c658833d0d8a1b0431787e30fda1f9c7a3875d10b2488411291e124061634182849f094202842dd8ba721e6445a600cd1518020a546804ceb805e49046858cfd180217646584c77997633ac32c8c77199e341c685c325134e3dc47f24d018af21944284889f19621af42e98fd899eb14747e34ceb9f9e331a658c57903c61424192833d0fc61f9c42188590a8a1632634c4c90996149c2928c6899331fb43ae920299173df48a58096980b0dfc44346d398723f3c65886d3187230142bb808307aa32a46458cbb0a1213142638c990fda1f9c3ae8859012e164466ac17724c5327e0bb84b883ff149c022821703fd322e01783d5195130168f88c05005e3f7466a4c05993e30148ff8cf523e2020c1948d010fc61fb43ae803919d60334071873503ca322a680d1f100723f3c0f58fdd0a0e326466a4ceb821e05dc04b4c9fa3e232ec0df86f303621c046758051027e04f47d486931a16327c15e8a5b0cc22bda675ccbb027a327c01992411a0204fc6858661019601f41b683a3072e3354672850d19d61fa44108feea3ff13242658047008a31a6672904b18d147c614a91cb8df61bcc26284c70daa042c25c4ced86fe47fa64cccbb0de61c048e58ceb067a32641b6903499d70dec19e4ce1839e1c7c18c8f9d208532667be8cce97fb452c19e46d38da630e25d6c4c90996149c2928c2d209630fa4abca17093a2e4a369d28512ae0f5c5d68ce10de61c0434586fb0de613142638bbb1782126c3698bc8975b255c94283d717fa490467084c50992131c64c8d0d175a340a64cccbb0df61bcc263865919f211dc36992711a15325664a865b0cb2326264acd0d0cc2328a5feccbb19ee33ac5fe865b0cb232540a08cec99d71bcc3808ce10d152ff665d8bfd19c233b25fed24119d647c45c3838106ea2ff49358cd8a3e313241c591f119b10e6e26484cb073543a605181cd199743a40614c5d8992132c293852518ba412c665528389fa0d8a631c4c90996318c8258cdca4fb04f41d94bad88ee2edc2288baca4df13242658c6b2096339a689c0e304dd255e942895699e3032c2054c0186fe4a0a4abc957004a00bc0138cd11802147c93e49579a2a490467e85d91976319c2858cf101060ca437984c90e02131c1eb8d130aee33843458d070cb22ecc5dd8957081e10bc3c2926f001d33863798701073e40d40a0868c98cf132426585270a4a319c8258ce0a4df49bc67052859f9e30e2941c13f180149be01f84c90996412c1b28c67072e011460043a7874e49ba940c5ed01c60a3c137527fa3c2452c19f527d87463cfa93dc04b0a5a0d4239ec73d0ffe488a93cd02d0cd51dfe40c877ea4ef1fec19f527580a63f2a939c59110ba1fac19f52718d8e2ef2937d0150d060e7c81a526d873e3cfa935c4c9099649aa3a0c7410fd149ae029839106c949a6280842aa42f485c3f65267898a131c5138bbd093a))) (q (q (ReplayFast.packedGroup 6 0x734957531186c2017a987c3e72551268631889a09d2f3a5c75283711d19450e25091428ff31fe41c3530d8a6e0daa5b8c7170e322dc2985c71925554c26984837b07023562984ceb906fa3592983cedf1d6a0dfc6b05305893a2e02981c53706c516de27985b6a6033a246f882791cc12836506849d16dd1ede13e87b70fad4bfe30b90208cdb4a6c33652fd85a22c52788cb5f16ce114c5a34f0d9e1a14dc1d94a29889e28a25a4c45508a22d222dbc4f50b6d3c0e78883731e054bee008801301693bce02b8366887718c41a48ef308752a4e54d844f15254be62339166a3bf1bc437f84632552137c29b91dea5ef114408b92f2a5eb06cc15d52a3897a4a8c86c52f3893a057445052f1901a1f728b9c34922e6135a965c52f0add45ce8b990e0a3bf4b2c8ef46df85b61b7a977c4fd0a0216da976c7cf05e94bae37c86f10da94ba68df869f111a1b2a8acc52f0ad916c68d6815b22b116b62d885aca5cf099417f52e5888e110c0938366a5370ccc19784428dbf098486d41618d4a058423e466d824a1122334c66d0dbe19a28efd29b06c60d9c8ba801b23be061c08752e382d210a2970c16903194b7e0e48970a5bb12bc24a52db8c0a2a3a404c0a5022e202296cc6051489450e8a186cc90130d2431d88089c7338f471c52d78ab20e2296ac7650f9d4b4e38b84d6a5a3007c00d80b4a59f09747ba52cd82520afa81dd03b09a92a7e38b8a9e901320241f05005894233823a6c25d20091ce63a68738a59700441b352c98e36135a963c71b099d3bce0d083e09adb3bcc6b64fed9e8e3fb2962c6bf108d4b0e2968354a58305cc0b58428a57f04a415e52bd88c21a4a95dcf47251502f679b80bca5731eec1554eff838e222277cc8250fad35f68c584289ae73be46c58d7d06de35ca77cd2b91df20ddc77f52b986e60df478752b786fa3aea95ac6890ae5471637c86f123891dde388877696170b345854a5994e60b2c52c52b385d215ca958cf77057d4abe38b9278a55b017410652ab863222143354d9396ca4a945df4d778c0a2f1a6b6cd891aee35b26bfcd7f1b260dc46ba52a5839e4a92954c46322cd1fe63fc84d6a54f0d2421d52a58e3e444479052a38d4a3ffa93cc455013349e426b40958c6619aa001c09900060252950d0771ed50e761ce805324594a7e81684d696732ce4080529d83a6062a94dc05306cd15762ae833ca533040494bc00d012d4a560698cce8f6309ec3d8489f8a22227a943c645250d2c062858b008c13143c304529380623df2902c02f2409435e0e590d6a22f03ac88b50d9839243627edc1cd1fb533ae24e8cea999b14346664695861a1a52919c52724654a460178f7ca51f14447ad5197893a465a83cc1cd20f13e861848fa0a28b0a448a251b98c8a46e28c0c4b123014a360e390c4a27f075c89f50ef83ba43ba7f2c3251fc921fe0f1887ea0e31c9c8384c058a1a3012945c0810af20892944c51306fa0cf2943c503024a008c1ae8448a50b037c08751698c9a45a293ac5150cfe0ec481952718a5e14c4384526f8bda0a24313526d8c660aa2935c4d522e60f8292ec4ff09f215aa8ffc6b123fd48ee02d8364a3ff05a420d84b1092547ee2bf83cea3e314dc1b351df8e0e1bfc26481270892474e02b81c2a2970b741054e3d86fe0dcc71e51459f9e3f1c28c91d0a22f06e40db90f3a22609ba86cc49d09a533462288cd0939f2b2405089ce8503093c140505d8b36028c3ee87db0eca203443390d9018516b62d685049fb702848bc906e912f1c7c44b4fcb8146166c1f04f8d83be1cc426f4f8b8b72102a79cc7210d1534562cd92449a0f0b9c0a74ceb82ba33aa680c1c9030533ae0e4818499a31c5c8c74ccf8bb60962666c37120d50e9e2a183a718d932c621791d898f7014462dc0cb006a01f21d3cc5b074e03cc1cd81bf0362053a634c2732391318e16f814e98c32a1c2288a8898b703cc1d385228c4717b431143a798b632a47e783a698bb48ec5104c5b98be316c630821918fa0dc4286854318da31745f98cd71909318662f8c7d06e21434193854318da00c4630833d0fc62fcc66b8c6298c300ac63e83710a1a318262ec0d504ea409262dc543192231b40188c7d06e2143419e87e318be316c1938c5d18c701046428cc318e217946394c619f1a0cf262fd00d19651dfe28e877e98bb0a2437d81b90bda0ab462cc30104d5315e8e98ad098ab000419e4beb8a3a0a4c62c4bdd8daa12e25d6c51f007a49b23bfc29303d5148e0df81b1029913ae15682ea89d30e2c2054419872e31ea1cdc293239101062a185210a4e14940208beb24ea31b4293852500822fac1cd82730a4242ac8e484f724de09ec13c8c5708321dfa020c041089a01840df81b119a203cc0a6441998be01c6156826d0036487a020c54318da1494293807124de315462e837f00560e6c5ee852309c213ac27484bb04f20cf43f187ed0fce20443b9875310b21dfc92f8c6101aa105c07d841902ba01042a3858d18d11dfe26484cb19d501c6292852718c632c40a08bad0d06315462e837f00560e6c1398bdd0a46138427584e9097640343128c610d7a035419e87e30fda1f9c40887730ea6216420b841901f6057402085470b1631a2020c07100de071402180410efe10ea658c54318da01846664c558736302e1398fdc8737) (ReplayFast.packedGroup 6 0x104e25f84c10bb2104a251c4bf097a128a9ecc4bf098217649ec833e89471b1c25153d9a10a104a9ebc8210fe90eee26184bf0aee0eea1a6c4c309820d329eac82108b14f4e04183bca7a305fc2524415897e130406a8414a79f0ef47a5882aa03f0394011415f865a0d0480f40859e8e0214113815f0e694f362f28258a79712dc36c5001890a10a4212864522cd01ce0399000a79315dc1e04ced808a33b29e3c46926314e060529380a78b42ac27990c8a78700d4028807ca783184c30c85aca77f0c3c3218708a77b1c7496d53b780ba4eda9ddc5650ac214129dcc6410d1937466e58dd106e237629dbc53f06cd4ed63248448a767444c13553b197122b8c3028b86a75f256c4ac860512154eb62f985ef0e114eae32287090be6112a9d4c535041d4e9e2f485e70e114c860e5871926420c629d2c51d0c514e8e0e590c0a11b029484653a183ba1c947ba84631ece137c25580ee8553072c15440a9823a0774321904505c2053c94080a8a73f0b9c2b951af85c222722b4c56924690aa68d780c284a30944154539b8ac64e6a9cec71b23494e6e2b38faa8f43155438a80a11f461e847d05395872e4e2a9c8c715234a20e441d887d10ce198c9c7c6e70b854e263098f38a633190422444218842125a96dc59d0142449a954c5171e7d4a6e9c48a78a5070d8c981925d8a761c228fdd2db151945ee7f1818c9d3f4c6474f513f8a3e3cfa882c45308753ca6395846f09bd3c5e0848105062241240e1816521e929262a98a48846f100425a8237271e3e3211bc4b5046e4e547ee46bba20a0afa11bcf1709b60fbc9c884b503ae131435d8f29031a04bc11b4f29836608dc0c946bb896a075c89f81910dae0f5c0b286ab079d08de0849395062208dc37f8f290466070c0b4816503d613d48bd423786221aec11b81c302d205948fd83d68d774e540848ff506221c247948233038605a435d81ea9e530644791c1b504713c5e9c88311096a075c26f86ef0de2064c08281091e2e4a6c95490491e82059487a805d04713c5e1ff84b527220fbc1fc81931e2e042c0eb84df0e561bbc7fa81911e523c9492e81651fbe0bac084810b1e46080c87a4f23857e3c8c689928300bd3c5e0eb84b52722137c37883f903260424792807d00a208e2707ce0f1bba3c7478b924f1e014e4625a939107fe3e34200824aa733015c1b2525d865e0cb494d925d12694e462009390a72f072c58653958216064a9c8c3ff2722092a9c9c1cb0e3a41745865391896a4e3e3c5814103254e062d291b3270208c221dc59b0e2a154c2e1886510d6206421d534b823a052a21dc80d0875426e403909a8ad713f42b5525da4ba4d2c6b64b738b362dca953c63108a64a9a9c6cb79170e26f45c28b4714f21554924538b80a601f29c4ca8d0aa62a2a99bc715266d4ac609491691ece4ab4958538783b60c829c2c61b0db1444638c81cf1e42115488853838aca15847d55381901a1ea2081c3a7197503f6081800501f94dfe57a8ad91332492457552518e3649429bec32f26f94da638d871116ed4cae2ab85be80ef0764085807703154816288920496e31c545b852ff8d524bfa870c5a521c14a2601592888dbf191c36f52bf8c9a4afa956c53f255946e609191b8a3031ad48c04f0da6563c3299fd33f25912c569b48b15059a0b545814a93952629e258acb1505922d428f8c3e723e14df629b8504a6f71c5c26953799ee20cda64ccc9906794dde5c18b8708a22dfa10fc21f26eb1e3c3ec537396c6280424e8b60a6e315545e0535380a24d4a9b7cf7d094620b641687e6a6db022c2458174a6d727d40f789e8a0b7144c018905b0c214a761658a5496132c2416482d5164d4246085929c8a7314e410545c18e3642442e0536994d229f41658a50a6cf0f541d9529d9fc64a72297c52f0a3215ba9b2d01b14f54d8e534889714f534c66a282151a61346e69282151a354d8624c86d6a6bf14648ac53579a924c2670d82171d094c1e984930696e74d5c85a4b0996e60b34584535d94e2295c1658a9aa6b7073c0e489d69a47348c1b88d24a6b315642ab8bc4a6af21b499953559e6640e246cc8ef11ae0b2c46c53538a7208329a8c02b1f494d3e430934d8bb2183a9a5c95908a6251a3d7c7af08e52a4e549845308aa2a429a4ce1f1d4a085c6a7534794d24a9453d53459e66054a6d1c047008a368a9a1c0311f4903be2fb80eea6831be437886d6a67f1c6c847509f8e3a427c85b533d88ce3ec299dc14b02a2047c23953278e324c9c18c5339a316109299bd2c90aa6423a6bec7070e0a35f2680c15d093a340299ac71d06310a9e31982a6a6671c742e04dd386e6374a875c71b21d54cc60e7871f09ae3e74856532f8c361a32996c61b0d1d4cae197832d07654c3e34e815d093e11f28e2c6f90de21b548e286171fe13e068bb8f8121f94a7e37f930e85031ee41404cd18e2e114494f8cd0a65306cc0dd808d1e6549b6936819d05e94c9e4428668a64b1f2c8d653239eee464280fd01f0a092aee05180a115751efe3d387bea64322148c7531f88c6053a502c49b14094c760e784d6817b02f426a531b8df24bfc8e2903081331c5c31884510131454e233915281df03bc21453199aae0dcc74a53178216402297ac25d25ea0bfa985c63305964c2a961c04b25854c56388926aa627)) (q (ReplayFast.packedGroup 6 0xfd406583f5003a005c03e549f848a24b2a4ec3f909714bce38892f2a93716e41ec840a8697037419c87e31e96204439a83bf06964762a4cd2170671525e1d7856ea92b032c1fac3f509f20cb427f832f292a200c6b6549587ea24d29fed047235d4cb639590e29f4714442c68f71110d251637b86ed0d1d2426390932c87eb0fe41fa48b1823a0b8482743f5865e0cb41d985cf12120cbc19683b30b9e0fd4998896887eb0cbc19683b30a86173c458894507ea090c11e8941125a4ff482388eb1206029438e8fa310c63edc7d091af12292516197832d0766173c4a2871d28f2524e7a6892c928b22c445c8945062622e4197832d0766173c2a193fd049623ac405894124920b0416782c902a2243448a828b20892516197832d0766150ca3d892d1206167405088eb0b86218c7db8fa11f322452458c32f065a0ecc2e7871b11624c74484c92d1e9a4ff2458c71b065e0cb41d985431076219c2e1859b0b3a21043ef85cf07fa0fb445888fb039a51ec99a93fd11c20b0416782c9121224443218f27109a232c946894492db1bdc36a4095899a0254496872706da140c00e84f9065a13fc00b832f066601f42b88d6d0f5e41c437b89078c4e1b5204ac92d28f6092404a8905120e23be2cd9336812b134441a880721c20d2404a94930aae154c4774095865e0ccc4b689612322245c04a88eca9271694928487990f21b74a1d54918142523e0e680c0886310c423e5179839a45e426a5483823e520a7b1cf6308f952362ab85c2a9171c54844c0a30b3615548445489856a083aa43c1cd0b810c860ed82df064152161978333097a13042618941127e118c90a496ba2ee25aaa41c32f0666118c222548185c61e2aa3fc1a91f5151f627c801703d551ee11d892ca8f351e44b5871b12d951e638a871712d151de1d9840a918b23148c888cea1d7166c8755475a2ee1ddc2d15473919a12844a7533788aa4cdaa38c32f0666047c23384449e530774794546f86620ccc35684af091d202e2da946e8c730d2431c844f101551be197833101660faaa36d43d12bd51ae1bc8ef4a8d30cbc19885950b360fac49e54678b3624f2a30c32f0662028405194608db702cc36d5465865a0cc41eb5463922646444a35461927a1b6c480545f85c245028c2c1d1230951760e892e0a8b729e454484551519341e08f84691a0d516630e8690a8af11545794e2183de388204ac633012951564ec877714c1514e53087b514fd40ee0e4849d2075514622a85590ff1484604583ce86b70cbc1ad9211288940165118b65177e40145e3544f8e421a4aa26c1232889512e37f86f10d25512630986190a0902ae18880ab0116070a90ec727243918a628e82950c51511e29d864106d545367f2802f229951163208446883f0cbc1ad8123083d510e289850d1d55107e223841f0a095106017855d8a1a149c2ae543f93020b2c4be5069806241a2a1ec11f0c8211a4223543b8392127426a5439859a2b2a8c4d2c910721fdc8c452d3839a4b4a2c9c11d0b2508062ed82770401419e83380fca59b1934966543783b64d2a8d0c24f22de46848b05433808a50ca208c04706561cdc39a841123b950d628c8fc6a867084c03754318a12214aa17c3e3247550b61f193b6a8573d3412553d5a75a10a23fad3d50fe950a62e78572a84f0f8c1b35425801603eaa11c4810851508628e8620a35f190c8d7541fa15e02fa054c0a9283b0974822541b82b606127a6c72d1e994c8e9918f74a8331dbc07c41fb8f5a07842ed80d310861cd40fd8ccea82f146413981eaa82b3dac13c80d3282700c490b5411849e398288cc4c922314796889827085e7056c179501f8bb203548f24441846608320ccc44106d50316019901e817f02fc0cc80c4a71f1c543ec87db10fa219c9c7866aa81f06bc0de814ca273028c8dd447f89aa44e423f52f78e2e4bda973c6b325cd4c5605185a5262950363578762a81713cc27e8628a8130b5479050e783de02842ce888f21ce030a382c6f90e0a1bc49388fa6a80f190c34954058b3a423e38d908f27394b6696c8a4aa80703bc8c853cd81ba4f329a9c6ff26a60af278fc5110a1a144c78f54018cb23e929ffc4fb09ea15b29fec4ff09f215b29fdd169255a4afa972c64305754ae6896818aa4f30f8c1ce50a18cfe428243dc11d061e1c2443d889ca22f0474187864d257e1c2443dc2bf05b60be488b41978b4a202204ac4550e2e156416681ef012a49e443d81972571213630d92e48f0f0cdc82c8b008403149c14d82150abe21343c387ad0402002c12c53f983c6020439a526d8a1a409289fc3a1227d1f3601e913e8eb31d6407f47bba29a221a3dac2c7049e1a7c30287bb0f6a09fa3ddc7bb0f9249b2140c2810f99058e25081c902c53e769ce8f9d266942a60e490a8a7ef14cc1b153e98bd63f9a0b8c17127d14fd608f93f383a20532364d3ef0d9120b641684a48d7305cc86e84270d714fc60b986b98d720bfa7a6c2e91e994fbe44a93ed8fbe2c327cfc64108ca3e7a442c8850cc94fae174824aa7d305b401153e785ce0542972c72105ce1a3a20dc41b0c8a4b9289ad135063143760b990dc8d6b1ac435a8504a7cb00ec79f53db8a264f6a9f1c4c3097e2e6a9f0c02f27a61fec19e53df8e52190434553dda3b633fa9e9c4c3097e4f4a9edc33d210a) (ReplayFast.packedGroup 6 0xccc45b891b12b643743868949097e1a741df80db127a088c39c40db92b60ccc1988021123643744a4869d12b21c3406d83bf06660cc4010891b21ba252425f88b712b20ffc1fc895512ca24d206dc331065a0edc75883b7086225644ad83330662008448d90dd1292253c24d81a3106a201c41190bb033e0f7434e847b01b612fc38688b7077e211c2cd89550b42167c41c887d11460c8c1ed86030bfa210c3c187e3102a0cdc0d0841687b725644ad870d116e10c433183fb06e224d21dbc94f076e2334218895912b60ccc1988021123643744a4849b034621043ef84bf0e1a20d434e88b7077e211c2d2890128f63c3c48585a10b3e20dc43988a30a0613e43108323065e0f6c422843b080e51ec0e789590e1a228c19186030bfa210c3f183371efa00aca2888e4908b0cb41978eae887725ac30185fd25410ede19983310042246c86e8949097e25644ad870d0862253c24d81a3106a1a7445b83bf108e20dc7d988230a0613e431081771f3612e41db43bf86060c241df43b786660cc4010891b21ba25241db849b11462564191832d065e16841ed8ef51e26180c2fe88431a021f8c7b541a38e2e133a04ac6af204100860108237012a008601088cc812b519424c8959012a1c3434f8305086212c421d88b7129e244c25e81a28efb35e44a188fa880f042c70541a3844624f420387dd1092169448081a328f510ee4ac80950e1a1a7c1828431065e0ccc8c8895d116e253c111893d080e21242d28901203651ea203c83d099d088e218880b07e60fc448088b312aa4e742ce8ffe812b02544ad41a385963c82010c09512b605dc1828959065e0cc4199869f0e1a008424c9473093e10041ff8949116e22cc4aa9163091e0fbc0d981b50dee24f4a3094690896130c424894707f2203484e893480432564386869f012a0bb42188503004222dc0d193af04de242c36587b51126244c43e866705a2366449641a392b210c413981a3127a088c0e481c7038a253c49688b32906101c124834b928e24d421d89548447068ca42893d116e25643868223120251ec1a5859b0b3e16849f688a312b21c3434f8323112a1b2c79886cd0bfa211442c858c86971c3434f815b060a222c974877d0fbe1f443018185207a3bfc1a591ac84471a7c1828431065a0cc42d28849107a134c04b894f03f713641eb41a3916e2564386869f02b60c14191880b07e60fc448088b312aa0714050859d1142068c44592e90efa1eac3e88603030a40f47ea8231235a020401680cf044607ec8da48a18862228439cc3ef129d0256a3780948d4b1ce40374095860a256404a8949097e1a9447483ff07f222dc49a89550e2a25962cd85531e9d23a649e83ef012922de4ac832f06663c7204ac959086236b404a89650e2e091c45b81cd09ae21043ef88e9293d40ee37f844a91d350244744f1ba812239204acdad129e0fc478a83fb119a127449e893521da072421880949b5b25544a4894f28f236b445983f328ce51e44ac832f06663c6c78ec6310c66518a78dc30508624a8c4668f15896e51926d6c6a5097e0c144ac8431273a20d478a86311b593c56218939d106a12fc4ac832f0666251c8c889130c6636b6423859b0b3a36b449e4d798b3616944824d6f9ade35e41b88d8e9033156416693128cd310c433386690c663b320d0c835100e20e440c92a7069206841ee48cb8e2e4362461c0a30142232c40588c29e1f0b447904ecd921e154c48b4ec1839a41ea73cc5a522e5257626084bf12b937660ad80f30305231619783330c6218cc4624dd785f60bf40d486ed1f5137461678896886310c4a32496383a2062c3d8c1b3029d10c6218844d12c637443d889469ba311444ac4dcb83a2418a4b1cf4d125a10c424c90ec919f0ebc34848b588be12d69258338886715547a74431929e372c25a8499096612a41fc895b129224d434e815d08a625647a6840107fe0fbc49684331166255449e8303038e1c7421844b5889a1ec425a88b5119d258638982a8927f026ca3049378e36166c49b44318146166c2184937909220f4a1d48b587fe0fe449b8961096610041f78963116a24fc38781c50146166c89388e69b9712d44664dad90162402412c15d207510ce1978333086610dc7604781a3e64e5a218c4bf034e1e0442488250861250e2ce894290f320f43e988789b330b7c189947b208e40ba4b5c69d0e261b2a3d8c32f066648523c3d17f2359139e0dc870889c7144c2ed93cd0f6621dc30643bfa8f6240204bc097065a3ad21a5c02d0f61025e1988ecd0f0e020c01783f506460cbc199809709c6139c28985110a1a3c747878f151e3642641468e79294e0d2a04bcee1294215dc3c38083005e0fd403084f9002e0cf444f87e30fda1f9c7a5875d10b20efc04980971efe07ac38781c50146030c79a883b0fb64e74946892d05c63d343c588eb211225aa42dd34f10b51e1e3c383f51bb20ebca54478789f2005c0f58273065a0cbc19985431b9614346e88dd7295636d46d68d990f0e37726ccc50d04e63f3c67e8d989b5b17642f28ddd051a36b2a55c32d065e150c6e8850d09f2005c0f582731f8e0a146cc90571b59372e1968dca9d873b0c1b88edea9530fd400e84f909fe005c599807ca94f0db427c84ff065e3c3c1b888031e35529603e83f4a947090482354a186da)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0c04663893e25aa2d0c72f1f5115a61718fa889ff16bc11c44f98e320aa2204c555081111ee37b86ef28fe0bfa21dc43d217d10c62ed886f0c1910260e7859b0341101e338867b0e110fde5ca8a15093e2e321fac5ab26a50efe37f86f10d150ede31f854086932e0459a8b7f23422c42199c03700f90cc638990f7062d0cbe2508896865b005c35986b727750926015889e848f07240e381c51369090600b81bb015a02c40a980c5029d068638e9246812f34d471483731c4d00860108d5906f23ae2010c37306e2359200bc241077e10c404b8021066210c404b802108de09241208941048e243427f84f9077e005c0d08021065a0cbc199943d05ce257c1a48e8b1666032c2b48d4c84930fcc00bc241077e10c404b802106620edc405801708761c7412081a1049222e44a081cb07b7417499a42498862092404b43b788760c4c89780168647144c19e432188de11ea124c46f0041091e139947c84831ce421d401d86f23a2a00bc32307f60c8c19083b7048e0f6c00b88b307ee0904204801d0e72245200ec24903de0072124c7391205007639c8903034200841998941211a1e943de91a328d9005e4968017049222ba00bc92d28f6007427f820f004210c41968017065e0924455807d11520fd433181ef0d1234e469f83711a6d0c8e19088bb0646090c49643238196008421883f508de1ce44b44321877e02dc123801d07b6008421884f9002e01f41fa8321121e245c331840700421ce423789148643005c00e80b700fa0edc12383db09fe083c0d083230b4234cc0f788f9064251ea2d0c017004213e41908407925a0b940f543218862005c00e80b700fa0fd40108321066311bc49c43238862005c00e80b700fa0fd41238021065a0cbc20386830d1235fc19883231ab50cc61968d588647091c1db801d07b613fc10783711a7e07840fa8d91066636142ec83311b02144c191857710861f8c9488d24880f091c00b801d016e01f427f81a109f20cb41978d4b1a9a0dc44018d52876f091c00e83db002e23b446b83b70b4201f446e8021080e23ac39c892d05d2198a2d0c3fb11d90ede12088d3076e23741fb88e10b4a00842188333287a2024473424787b60084218833300c20fd4a1e847108de091c47688dd11ae239c47585a107ee0904470819711a5168646e88a70c721682123c247004210c403083f508de11c4334893929261ce60d08431254919a603388b2848f091c218806107ea0084238801d07b613fc10784f9065a0cbc49d856f122e19a40f7823d120919a671c8e3d06f238d2331c1a1065a0cbc6a58d4d06e2173c6a946039a9a0dc46a9456983420cbc281c37306fe3a6a1edc0210c8610c400e801705c246bc4aa83db07ea15a4a51807c87b700848d7846f07b6068421892a5129d0f6ea3d9046815311bc05441a18cd2068401093fd0cc5068621d81a1062619a412583f30cd2140c21883db0876073c964883b10ce1c740d086030efa5232334c1a107b60db42188097004211bc3344503834210c404b802108de0f6c1b68503235e411c334c80b047a102a333c30104e1198e0d0843b11da0b2448b46038876008482391af0a061c7c0e78333287a0f6c21888d311ce39e447041a1804210c4199943d08760f6c123823f208e46bc28181cf0e3e4c7441d8f350342234c4738e790b430fc447041a188760f6c16488ab03424302281c431012e0084237843b11d60b2448a4407804210c400e80170812101a23dc4b3265910eea498020864322bc0e584310e3e135c190883b12663cd4405883311f1101e03e846f07e90f6e49a83bf886200842388096876f0084218807b08e20fd21a5c721265d06ae0d58fa88643028c66542238606057464741a191ea028405288ab07e6244206dc6430579008601083fd01b63c5406d946f0342088c4ac843112922334465894e8343036ca37822312b221043ef81a1077e252445988cd129e24fc97b891306423c6c49641a1804251c44a34021926a06841db80210446253a010c40312b21c5c06d80210d5e088c218832f0666101c23987af232218b4377843b0932068c41c887d08f641c449686d5069617ec33483db05963b3223dc0db0d5e140c27c89068877447406d440788625252010c02112350ede0d080db00423fe448d41a183423c5406d41a18342229411188d11192256421892d310763cd441c887d039a230c197833306961ebc8ae83f486971bbc06d8021118e1abc4ac822311a21c5c46284310daa17ec3318559118106861118431003a005c0d084732949068611180db12b210c428184f9065e0cc41999191023e112c31686ef0dfe1bdc1a58499076e51e4205880b07d6068404d81b5035a1b5417f85fb0c4e3eec9379071029624b403081c7080e3b341658ce1055222e2203c22328f225642188663264e220c165883d122a4b1c48b43b786960cbc199811f08961bdc316919107e212641db43db838e256438c82230862198c441883d03464c2c48a43b78446036c4ac8431048a24b481085fb076e220c41e87650346250449c88b901464e8c47543b792b224b438c84310cce0b5446c434b865e0ccc08f844b0dee1bbc36b80da8343088c01089590862247448c891f115a068447b4223a906088c1f7893c8447256421883ff07f20d2a0d0c5532809036e01089590662) (ReplayFast.packedGroup 6 0x266c617836f098a13249bb8c2f06de0d1c22683350372148c1d78cbb0082143419b87e30fda1fa439b877310423e3c1a9845d074e000464a865924fa314a4cdcc2f06de11340dc8523098a132461c8ae515f601ec4cd8bf307f62bf261cc47b196a06fc26281b10e02131c42682e70972042c0a74c2f9c7232a25fdc4fd09ee15ba5f9c1b900c211ec05184429767113c5d94bdf8a5a210a5eecaf308a22bba56dc4f70ad924b626484c7185d1bee2898c3a837306e4496907517f506e60dc81bf0362052c37d847b239632d2496c1b920291bee37d8cbb037224b47e78ada925b06e40df81b102a51bee0d881bf0372150c5fd814a837335fc0dc86fb17be32a237dcbf3125a31b465d8c7118be24b465d8c6d0992131c37d80cd084a30e237dcc050fda1dcc018852308f632d437d86f3098a131c5ee4c7186fe14342918cfc97bb04040bb8bdc98b317646394c3997e630143f687730062148c5548cb2925b24b41498d7f0371304e1d58572837306c40dc818b08f632d437d86f3098a131c5ee492d8a3235fc23d8cb50df61bcc26281b10372131c0f58011002a062c180892d0d022f72496c92d17d3431c11f902a925b06c40dc818b08f632d437d86f3098a131c5ee81bf0e02499415f82eb048a15b42f2c4fd0c4d148e2918c850bca331c28e82730df606e4180892c8bcb304c26384c917d23f142f28cb30bb20cac65d850b008209cc63881e31872210c3f18fdd19523f946614c398af2330a5f4c5231909179613985190bca07ac0088d91213235fc7ee8be9187232cc5f98ca9182632b469c832b01aa144c023833d0fc64fe463845e598b23242291cc5904e606fc0d88c3901e609e46488cc7201a0e6c6598bf30bca00a42918cbb020605341cd8bf3008a085c020900d19660cac341903506da330c037874b18e631c2291d00d0a3a03cc26287010d0207ac0088d910a460eac3d745238736148a71ec01103d536161ba8d849c7311ec1ea8cb4987331646488c39286a31b262cce391f9e316413a8c3898b309cc62c851903d6005471c86fb03720c049328c849c7309cc62c8cc704f641d461c4c5998da09ec62c8103198d3166636827b198e31b413a827303da0b046428701037e0af437d81b90bda3162705c033021d30ee13c905697ef034c13a80fe97d32fdc018802b17d12fde61d802917ed36b6289829b0861364626484cb1b21366601894989b2314cc1b54d85885e34cc8fc91d89b0314d42b74d7fa86a2fea6bcc041245535360bf90689a7f49a41e74d3997e60dcc6564d378062419a699c42f1f1d323e2ed81229863331c8ea8c8496e714349494b35a8263daa599c21706fe46c2369c2d5240d11ee23d86d29543173c26284cb075e33c250eca21143a114451246d39542499c55084c5098e1b4c91c8a208da7131426386d295b706fc0d8867f206a0ec40a5445388a62eba56bc45117912b2e1678a88954306e424c81b1032110ce31887150865280e6188c6d0d12312223dc49924a90b661708643235e1a4c29a90c9041a05447938f6483570b6423d92f505761bb40d5461d8c3a1854282474181aa105a091c5130d8e1d0419f400b8016048c22246238a2a1a0431149e7832a43724b4c75523c1259638d85c2901f01840a847ab8142110a3b3c1cd01421c6c2ce880f100e1eac3b3883510c63f5411880c301824e748e085c3008a009c2bc85090702085c2c891fd10b922a62dc88a892bf23a40a6495d80b6474a4adc5670ac614124acc8f9031925560e8901703150a06140916e929f02c4011494984061aea4a3c2db2281250e0e881b30315110e0e6907c8017110c8b4864504d90006000800b01fd25060dc9116927f1ab436a493d95422b5456b8acb032e2b6a49dc9e713e227fc0cb8a0292734c8c9db92be926b1bfc378868c926714d4a4b492da38e499248fc53724b9005e00b9448923b005c8e240c5802e031235ac0170d6905c600b81709237005c95c4919802e44b248bc0172735245600b93829227005c78b4911802e4f02487c0172775243600b934480ef005c03b490b802e4d52483c0172651241600b931a8b5b005c2d640a7802e029a481c0172339240600b90f491f7005c7f848f9802e3fea47bc01720a523d600b903091db005c7e648eb802e3eaa090c017024123a600b8f32824b005c0924023802e008a282c0170a09239e363858e91cb00c444f4609934e2fe430448e1873215ba46ec555271d236625092448c5f18bc42148d78a220cea273c1b709cd22de0e488b688130b542044879893a21e2469c7130d99206631988188e0b1c1c382441b89fa106a468c1cf1f3923360e593bc84a3044c12848cb81464e8a459c1dd116523262278196918f1c7c98e41998a760662462c6ad25b9230e289929088430b7ca1b4073823601ca0b6c16d0841230631e938891771c7c9b448b9802e412205ec1cd017922de388914291674a7c8ef48af889e39e22c4c5110b1122b6340862691571c9488448a98452092a453c1c91fa1229634b86d691471f6c18c48a18586504244ac11d057d224e20083ff0495220e01791e090df07548954845823e4f1a40ac71b0b36421c899480b8e264e5a404c0a305510f6e0e5871d07b5200e05184f88efb072c99a473985aa15540d0472f837608e235bc1cb16e519ee2cd93328cd3)) (q (ReplayFast.packedGroup 6 0x1bc43474425861a070c2128cf69ba71bdc6e94e299d2635541b98e9c940b12845024dd38b06191a51ec0e7187d1cb63968a3c9b93051c0a0818c9b231f947ec4d7f80020da26bcc01f016931866308a8c9a73016410441d383a60632691c1ad18523d421bcc3791a460dfc6e9434b8c860b741a54d198e421c02686c2db21b5340e25d820e86f337246e683791a4133e615a81c2801706540054cf78d661412678d1190c921412673cf011d1a39d477e82011c6d26a64e589991392267c3da89a8802f005c49a4ce5a10a476266ec4cb2005336e5e08bc90942289266cc91f06cd191e32586470a0916062c081c28ce719cc33e81c2858f2c0c1638b5099ab06b40dd8c290295333e6a48e7b06e639f2659ccb3199e3bb432e8ede999f196c3308ee2998f331c75c83751d5d331e1b7837b1d8d330e92b810099772e0c9828a0e996b04bc09d81be992300846488eae99673a2474286591d01080632d850b040132b664f86f7069532a619383291d7d328e29e948898fb31f46e14c9f8c36325e39086d4992b1bdc376868c84c7098c0114c938a4e38a2648cec706fe356a646c1d11e8132263f28504990f050c09881be990b04cc0a281be98fb196c6e34c77923206fa078c1b5037603c21e6c3cd011931c64748f7898db05c42494c6b811a008a3adc02d0ee21d6c94c4c5f84e609b2629c125088931269eb8456988b208422b4c438e061bd434746c1811602243604c3f8a4609b2298c89d235e14c42b846098bb6182261dc5c925950f3e2c083ce91cf1234273421f843e0c6224ac6b50929216e28786c710b6239a61cc5770652143c2ec8f851efd1d660168759245130c60b883cb0119284e250849b142505be0b78c2f82d6008a616c1ad21c9159e187811d037d0b66170864308e21c84a27868f0ac6159c00b847b0b5e0b62614c107021a22e2585c2db262d06ae12e81aa89bf1c9425984de94b3296416a8b0a9843077408f931e983322e411c405980b201540df4c098bb21d025f9c3d51d752f8613c9294907f20fc797832297771904234868e97330b0c7904afd8146166c8934afb83aa418a51ec64108ca1a4a2f3c397075a11222b5c6210ad6179c2f486788ad715ac310495d94b628f457b82cb147d0006000895c923f000448f495980022562203c001080d2a8600093b2815700040554a0380024f5249bc001230919d60008674826b000409a492d8002479243dc00110f5244e000933891f300049d548ed800243ca448c0011225214600093ac8fcb00049d3473f80024a0a384c00121291c0600093be8de7000494246c180023db234ac00124e119e60008fd68abf000434a45238002444a265c0012315132600088f8898f000488a44c58002224225dc001201511ee00088ec886b000433c442580023e5212cc0011eb9037e00080de8387000438441bf8002070a0dcc1c7226a40fa0d8c00112ba0d9a002c00d000a024a081c50b0c1a21442af40d181a205e408040418532422a000c1030002132c26481b900820db491e8c2f0a461bcc3808c6d197600c41b8903502921a348068cdb01aa485c5b9410380820db40dc84c50996173c6784001800201041b68c2f066a132c26481b9247a337463b8aa1197501060008c2f0372148c02081b1075e32ec286810319f233f43608c20820700040d89241020631220d8c041075a06e2020c0010082096426284c908e606c40df910718421b043f281b884b300040dc842504b204f46244425829206e212ccc2f006200040dc814904b2109468683230fda1fa43b98861086a040c67c4435985e00c4291847b196a13142638f6919aa4d32212c259185e148c8068cfd19f1096661781b90a260e6c6864103985e403492f8d0d0df63222020c0010a4611ec262804105820b9c1748ae719c22b52020c651185e06e429186f30e020104347813f0206096467e85110a26346212ccc2f0a46314c2ec84ba820706e438086f300821a3c09f868d0ca2132c264923d000230bc1928523037e131c081925f084a108c15d80cd003e174c280908b079e09646298a03187e24b46168c4303ca0a6c0258c09199e00bc21a4259899613240dc923d185e0c9429180312686339c6518c8d18d633dc0f2829b009630a412c843581061cfa081cc2f0a4611ec65a84c5098e340c622851320b600c435e8c9f20cd01063288c2f0a46403421a8cbb020601042868c6d006233f464b8215228d10d6291867f086912ee6048419805e3e92000c001185e10641b781b9075e12ea3f2c5cf230d12ee2268523098a13249bb843598722b8a000ccbb0832000421a842f185e0dbc0dc8c6d199a1fb43f487e50ee6218439d84bb201a040c1cd9233192d12ee6178c6d006232ec22685230de61c0434584bb1a06497c64680d301fd12ee61780310a1a148c26284bb098e132c32c93431af2175c57d8be117422f045dd893720cd2bee291925f1861106657d8c19083206e257dcafb0372106465d8c7d185e0dec286802f067a1f9439d923319261fa443086c1089a06e429186f30e020e6c3458ce70cb247dc57b8285190d2bee61781b908f632d4265839d18320f4c66c8ce501063f946178511005e06e41d784cb098a1fb43f3875d10b2024c7bf80b71f150e9e114928b0f2a4812000c001074d266e0f79380874f13242658b988003) (ReplayFast.packedGroup 6 0xfec6c34e238b9e16e46da8d8907f6516a6c4cd891aa646746a0918b066e1f9c42c8f7b1aab355471182171d51354e6a98e910702352a6a9c37b06fa354a753c8eb204136362c981529b17471c53c4bdd97ba29a452082d114f9361ea2d86d327f6417478882d51781360e0a88f272389216e6c58d831b0e216c6c64e4b9d1a353c75384ef1c95016600d80589c3f4edc70f45c5823e33c42e286ff27d24df28ecc03b0de5474e52a8a6d058629126b5c3811ad5472e7b683b28b43076c2d051c79512113c543463d8dee18f40d751c5821625728dcc6f11f5142060d69080a36b50fc4c6519f8a6635fa412c71b10492f768238b5105a62b521e6c023079a1412358cbdd15ed168e2d186b09c871a542824e1fa57e0d8c91d853b0579016e15c805b056d36269a48d3b9b12387c69d4da58b6a36926c4c2150426362270fc2190426390a6dacd4f1d4a3a341bf8d4f1c3e3a946da8e8d042e51026d2c0b30471347688585049a37347468d8219042636928cece1d1d21016600c817500b1464e32382b8896b12d422e518b8a1a14447544d2b805600c469551859a92085c70d4eab81a636626f9cdf31d223aac37d8e629b3f14542b64d419c9a350410b8e129a3b36dc68e82171b3d09c60738270988b0e84484c03b2551184648487210c3625b2305c7e90cb23112272c61109ca182a8bfc601108545ee3209234a2e74fec10492ad0416049c9da51678a6615ba8b1c0e704dd41fe83f819527e12dc699a831916e22f52897d12f170539de06980d51ced457e30d90c1193d45763b28f92969f2d442aa8b4ea28f464c54d514396ee126c5b65141970644d644b8b46a25f33845a35109978a2e8488489c8a25b2cfc8678bb6a2572a2458e8ac113362e7288ec4f3201d44669f884b8a22f05c424b511594da4a9454451138dfe374a84ec26f25de23b2073c0e721393cf62d485409d2f2944a298a7c9d171caca034ae78c861a2a37ac7030dea1a32539cf3d14e5291e7458e96943328fc9528a4694072b9c9528ad4879f1b3c35683cf07ad239e4738a0281d703ac0738a1904d5292657b8a49148215545744a498ab22922884c71d1011441e390868ca1ef00d480e90ab0a3a1a4281ac7272069160697787e48aff15fc2c04e9b95e6338456c48f98e02340a2e2c5c511f13a2e7458e9106de3a6a745c37506f63a2a79ec5591e7a2dd2539cf3d14e543d632189028c97192c86450f389f613d42b750e58c3a33da86cc75b10ea4752860c6f70dda1a2a56dc4fd15b53e6e49a85b30c393c2e4d78ce113893bee78c8efb06e23c2a7c8ce7d1d0a0dc473d4f3d8aae154c53a487f838a522a043c87f1e7a021a16cc30f05b109060d682408447071c111489183a222427abc53b1ead28f60de8a3c907f00c441f40d1805a0342633c02f24fd2f5e01c8c6684cb1acc1324b0b8e2a2f5a358c1c91f21188e08e8b0a85130a2431141998bea3e6a02dc05b033105b6358816c897707b425d4fa38982457a3c0c1c50f010d6e1ad93188f7700ac3dd4223897e088a277c5791f4510462778410810b078c04250938e2a424a800c0ed20013f1632692b09d3307448bd416b82d60c02537d2371f891b4e3698b07059a2d9a527c2db1139228e3c888a28c7326045278a6f0c7229aa71cc7350fc60cf22b8ce390ae13a3e2fb92c11eed0b1e16382c325f935467478e9906e6354285dca8d253a29b284ec0eb037d099613282fca12b2a1c5408a55119228da229c4531781282e394868c93e3282c16689f0a113041c0a75087823e459c38188f894cf297c52682cb14cd421652b8a9d148e2a6c3da8a64a0fb1c343028664835f23d40d7507b927e05d2834c9152041419e5378a6b149e2324519505d899a4ddc5d9c45517650d261a48ae29407132c501439d908a047c234839d02a533c667881c2a0af1c8c36b4425884a09c2829c059041941263f2913aa08f0b3c16a8af6a06b1ab40e15031a06235941098e2ea063086410a8d34862f1c6418b5015821a041c011500d814a4bca805c51126f216327ffc7b310bd3fee2d385a90c3a24d27fcc1ed041612ee10884ba9fe31bec7374fd99f9a3ae27ebcd651c5e084c7424fcd9ab2085c7134e1d9c3a085c6a54fbb94fe29ec25089d89f5706440c9803312313e9e8cf89dc9f3b06cc04681209f370be40758270974f0c040b58c3f05f92dae2508a0e961f2d4c5ae8b0f16d62324559455b8a1a2e9c2ad4f958d1a052479c4f8b84ba343247cc8f9276a14127bcc6490a81294e52982cb14d5286618681be92bb296c4ae49e393c6274c16589d687ef0fdc509930514313db602d811f06d5385610b8e1491af011c46b4f6989e613f43104f5d91d2008c06f814e9e6729a49988a7a9e3b290478dca690586294277fc7290d161c0c77f4f17953a4cc453b4f15992a4ee439f4eff8e521a2c9ef8efe9e273bbc75d8e030df639c2787ce311ace085c775448d823a0c3c326919111f2070c076848c9dff1bdc39f4efda59a4edc8b4448d8366112c246842892bb257457b82d528713bd602f89189d9b2bdca2b8ae29d7f191c15d4e9d8c8e436a1d8c1bb035a30b41d8814e9d27191c15f4e79887e070a0d7c5830a09052e0d781bd0295107e943841f237139d634a8fa69c7340cc8d44e3794ca1a7c54e4bd78e2e1c345eb4cf78dfe))) (q (q (ReplayFast.packedGroup 6 0x1bd637786f4a3f7073496f4ef59dea4c020b5c26d02d609aa8fcccb315ed472e8e58152a3e70b54166899ca3cb241c0a951df80721bca8e3c0e704d13efe7df904b047113162628bd48a731e6436d8538a38b07748ba4f1795923c9402f4ec39e2e0baa663ccc71d863ad28d0c0152303486427e921e9f57136c3994cd1839a33420eac1d51f5542ee1868268a1432e142aa8b86a0bb3af476483731ad140461f7836493cf279c1354fa784d217d41804fa180ae02d27c5cc2921993a96752802294ff29fca2a8a7a97b33e2c7714405880a2f62564cac91d313e2e6fe82791cd53de613c8e6c9af33d943798d79021d266e428899a99e333c45c44f238b02189a78bc64711293c56803923f09fa1252759c47105d53aa61f483b29cf34a945a344e7951e2a2453690df13b90abe15782b1057e139c0df4539a55a082429c805507d506e60dc89e09c9708247fe904c9c2f16744244b0b96161c4438d8bda929f02b44a74a6f94de3dda6c4c6f10a81225644a82ea946b16742cd8a349a9706240a6416d82da09a20c4c189030e06fa635d2cd139e3d9a4cdd013090639e46a5446b955e2c1c4cd8b5486b30d641f483e318d50be62fa9182857f06fc17c91628243048415f446188d611841b24d839b4a092a6a9cc190495352e42890069a83180c1254d3d95f2126c578485b90b64cd2689cfa7151133c624d8b80994350f47b382ea8be72b6444b8af285fb48dc07782fd05f617cc9604bb384ca0bec47d8f2295af1abc5504ac9832205944804287850e09b408c814c939f273c0774a7587564ad251ec62b147a0532229c45326ed273e91b8f7690db03b49b6485b90da16fa381ceb51c4e3abc75c8e651b0a3aca37ac6f70dfe1c0c67840eb81d609b2229cbb308a518e62aa8af48c0736943cc86da8b4f289451189f513d225cc3d089dc8b1b2ed456b8bc2898b2c9c56489cf1f4111ee58e8baf167e46845db425d84ba3e2c37b82fc87ef36242c6402189e613ec27e8d131d39005e01085cf0b4e385c53a85cf00420fdc23885a7002e18643388469080e131423d86ad0d9e180c1db45a78b96169a301c3f107ae496c1b245a78b9e00841fb846f08e21134122905d235e169c31c85cf07ee008439486f508e2180a31cd03110b5169e01087290c72169c53acfcf029518e601085cf07ee11a48d7905d08e20914226846f195a428442d83f1089a100c31c8a888c07180c6484639a66218e24f1c215043234f242dcf1d0596392a301c3f11e29008601082450596216c4ae8d83257e180a42dc9e300423f3c9e580210596278c0aa84f507ee04bc08481d110b60644792816502d2246450cd07300bd216e01089e3030e173c9ab80210596173c4f1815509e63f3c1fb812f089a0424082824503a216e41ff83fb1432216c8fd801d194206c24fbd1fb25b22bda4f1c9550041180e1fd8ea88b4b04140848187117232d2010c5cf004216941228d4b224622746da45a593ee0fdc1b684d90c061692482c9f113c5169601085cf07ee27dc12284d906da11cc1e98d4112ba4bfc48285a51ef207a447581ae8b4b173c12283f709b2350420183f10932113411f834720624d748da933126b628cc5358a750142169438b926a9a8316e41fb84d9093211341228d41179d27de2d08d5307fe0fec1fb8603162927c64f882d5059227da010c5cf048a404482e90a107e208fc1ff83f7089a100c1b68f171922008470f935d236a278c9ad9331094228cc98a8a6aa143173c818905d8b9e352e2dc93571a9540461ff85cf07ee11341228d5307f640c47254d538b9e16e46a94e538af215dc7294d53a6ae354a2d4c5a903213e768c091ff0a093bd677a827b04ee37a277ace0504ea39ca756c031005634b20d8c001037e06c405680229d530ffc2394ea591d2017a746c6471139393e29990a09c9729a47dd93648597042c4aa42c7858e0b2c57b4d1d99aa08e2165cacd05962b52263c4c71a39388e16982c51641180e95f84728a07190495e401d803a140c30145898d8e162242dd3b110b516a67928ef48b4f1f949d240178b4e16a400b4e17992a4082649c525192535066a08d1a8d931c4c364463d8c7e18f26a5ce851cf635241bf8d52824f049c6a545898b120cfa6a5c0b126210076748801d1a9535560178b369a8335548ce8d41005e374e2bc8b369b133dc419e4d8783763e72698cd310432084c70b4d578a461f9414b4d539d0a352473d8e1b005615725e7ca6d19c22a2242dcead1c9e3a542778d568b133dc42c44405893e2f3a131d01104c60bf21fbcd53080a173c11f824522e64ab46c48e4b1b0e35b458a8bdd02a2041c36f900314f204740a981dd0dbe09cc0a88f270b9e16e40f4828b1f9e23d474e90db09f6374c75383d30792216c1fb82191e31361e72585cf080a08fc6c482451aa607b41088fdf2102388c6c34e4b880a08fc95685cf0b72291c72585cf080a08fc9568a471b1245cc6a981ed04223f7c84093771c4707742b38d389b131ca4a258feb0e023fe26a9c4050b9e0ecc6a7c23f255934ee6a98ea51a9e0dfc74644058b9e10143488fcf02a1101612285cf0b7234ec2028d891fbe42040ee85671b6b1b4c85d4d899b6a354c6c48a789a77091471185cf1d520fec69d815107e241748178e1f1ada0a2c5ee505d848a42ea754c245047e) (ReplayFast.packedGroup 6 0x2f2c12182eb047a046c8ba83fd08060b041f98365079e150c34084e30b0212641eb86d9076a44ac2358f210fb21e3c10e936b094223245c445818be62f64506858121e641741be82791a59160689a8ab6879f02940ec814d023645d41fe84031fc60464121811d047a34e41758bcb07e60d9417d82c1016e23bc33e877f0b02004c01293a5079e1af436b8c9109320f4c9b188d71e1e394c44f8fcc91df430464b8a7e915f011419d40a587fa0292275c573061e0c2c8508db51939138e5448a8114da28dc5438a7926b61c7c457414ba0f629e2052c0c9019613ac0ec88ef014a0c3c9a5904500720a2c37940a591de11a43e6823d0486224c1f984eb089a100c0528fcf12762fec9fb8ffd20ea401c14589ef029609cc32880cb012f41748798097199e084c14d8d5f09c6356249dc8ef08d21f3411e82431126032c1f984eb089a27bc49d814b829639e249dc403192238547eb90310aae364a162cc57059e0b14583490b969a0b24589414b96220b245a340a591de11a43e6823d0486224c06583f3019213ac22681d92072405c0a58111023648ec69c893d03ce242c4838c31076a0f4c9c28b0f0cfe44ac4f780a511922df46958d3f13ea0b2449d4d3f894238b2695c21320524daa4f7cf7114f124f611e84eb202e07640a58d3907e611a481c923b0486113420189ef127a3c724f7c4eb202e07640a58d3908d240e491d844d080602dc69f89ef127b150c5fd867f01d63bd449e49ef803a467468d8d2b23160cf43f6875d24063922477c7cd047a090c44983f3019213ac0ec847311de387c84a8567232205cc436848507ad23be11e8243112613ac1f98db5080615cc22688ef14223a1249ec93d266227ba275c7cd029213ac17482e70d1211bc23482c1089a0fcc71ecadd192239e256ec36520be0d8a275c4eb047a090c149877f17d614742f280110a0217b41068ec29283020c9e445b794e628447d344eb88021f34239824309d605040a482c103b203242b382eb062f09cc142831689d71f340a0840307e6090c11e889308e62b741428e8f05d613ac8c88f090e6625048f885b71c793c2620186bd0ae6428472b8e011d723bb47758b818af22e2a56ec149047a090c44984730f9a0504160844d170209cc18bc4030ae6113456e8a11062e4d1a5c0c4030ae60b0417592cd255a3c22412cb83170a283c4128b809cf339e45c150f39cca351c1b98e66a1434a6c9ac90a0a12b500c7ba48ef951229e45408a8d13ba2a2c0e488eea0f72a1c5468a8b220a2a02806cb4717062e1c5c2840916f1391628d93e4840334d46b48d490402351a6c7ce271d7a39941008e7a976b4afc8d7847293c7278c6c782131c8923265da8ba3158e23245914f71a12a2a22333c667052d3c768188c911e39179627985e495ff285499889fc862f1134201831715fe2b762268f09087a2b727a9cc911e6533e690e907a8deb08d467c444b8dea112a784c403016e324446b8a11268d3c1613c8eec9d3f50bc4834e2985be22743778fa89aa33c7c6a88f070a1e3c126a8c5090a163c225c8cf5316e92e2e28785911ee23daa5bece291d3e1b1c6a8415582a241d40aa84f323952d2e8189184961f32440524ab797162e42052c0a526622c0c5878b45155a2d2c4fe8307201902965a68b7d156e28545c680a51729419e6858eec9c2b017429f83fd07e60d9a6e6c40307fa0fcc1eb90f3242136be85f82391b4a4c0a53fcc9111ae29fc90f8fcd005e0ce43f6875d2406366e70a8d4286f30de46e68d9b1bbe1bec6d748d79922235a69fd067268d2bfe9528a7295bb380475c8eed1cde3b5c06e8b3491af3bac75c8d6511ae3b1a53fca7f14812a96076808b091634fa514d1131a19088e3308852814b029411149ef954a2b7457f8a2913dd284650892a5169d0c5e54d8a7115320c5c2a9938ea0cf28e49529066947328e45488a57032e2a0a5bac2650a092d3e5398b4e942349045088b74a48315642aa8b90a28f3b7c6b082171c553e9e952914697973e9c14344a782fe129a5c7c11d02992e2e50a8ab7169a28a62ce909e9423155c5c9495792ae11542288a1092af2e2c4ab849d14512e2e5c7844f17952846508849d171548e62dd92c4934318cc4d04a0d9d7a399413c8df4936b26cc4da849b137528165028a0ca4570f24282400ba2d2002a85dc50d066d2b260e88ac8987f42ec61f4e199bc609e470c521f9a3e085c6d04ef1864a0c9c7784ba5897a13042618ba492bf01d44af52198c86361a90bc4710c4936263778d88840f081c4814c2f85f644a461750f59dca19647744f799fc6489a76acdff1ef23ba2762c1c30a821ad26c2cedd1cda3b547628ee51b0a38b2848c1ad037630a40a74a318e2a1c3c51840f1847203c460c5035875e054203bc0772121169618885a49f470b7487a4b0b899a2c2a53ac5cf14e9140e39585029f2b0c2c81a46378e3618da20fc4f7083d10ce26084328ad714542b54465860e3e8a218c51308610d6e232835a96132c249ae4d3d8e423e52397c5970b32210a202cd3d15e50af62028a2d1462126c515426184c2191c15e88fb0e5d2f4e48c8190880b1014250849d17a518ae6f88e8302fe36ca17cc0e30c560be41344d879b0e0aea215c4490855481e5b392a517812dd65ea92a516e947fe03c8075004547f64aa83ad12c5)) (q (ReplayFast.packedGroup 6 0x4942254db783ca482215cd04b0571364e279820c99cb339417d4a998b5e2a626bec7290d1d35ee88990da9a9739ec73282771d7934ae001824a9a4f3a2474186c71d0d095e3508257229d339618681a9036a059c8ef4c8b805e322a57dc03102023cbc7be493788ea03ba33bc0fd20aa4752314c00327d50cb60e8847120460a1e0e89227231a47fc7f14267938a43b44d740b19b960cb40588267025a04240828167126e22e4143917d05fe1acc31490c08be33dfc0419120850f0b84174813d0216074400182871e5617c4345872904950cb6133812d126e042408288b905d20c34001867704960cb433c42678216099c17cc16705f20bea133c109020a02c40b381d1235e3c9c2b388b921963fac8c140b58f9a005a058cce5016a369467283f102ce0c3400180b1196a2bec12540b199ca02c405689011b9502d6672847108de02d40b381d10a7241142b38267129e04248314ce588e211bc0b3830d03a2000c20587291b9604fc0a081050216042465a8d27002e23dc8928ce49a4f0f547fa4ce5a816414205ac167061a074400183d107a637240c6813f020a042465a88b9129e022405a840b00aa005a66ec24d20890abe29182ae999f05c42144ccb8af23e147bd4cc382de3fda323d1f50c8d32762e78c898a32360225dc009007e0894114820c862f1bdc37784bb062d0ac637782b1187d316638c82d52555315e30d874f1959245e48b915e988b1c5c22a8067199523e67f5944b11f1310e0d681bb029d303629a820d0022146480e914b20552ff613a8eaa97f315cc819801697db09ec59a4b7d85b6403a589c39328591e563ca928a86670e8c19942dd85ba4b92587c0cd021d2c0e28c9166928f076c4a34ad786da1f321ccc5190a660e649184ab784120b6c9e24a9f8af215dc72e4a9ba83e1df254cc6ab0b05297e52f92a514c92a1e00b824a92270744489496d8dde25b2162c2c523a5245e48b8c9e94ff1b4436787e51c8517962f2851d191128e636c86d70bca147447544338b3a10ca508c94f1969250e041864a921f243c86042af855e03aa038c4f709e601c249ec0cb127700d49c5493986563162484c5db01a6330a477c71b212e424a464c8c90e362a7a464ca990e2a2a6a412cdcf06fa349a3c3c3950ae51d3e48b8c96844f15e4113464f99ee4562325c02f17fa44322f7ca9d14ca27842dbc787251916a651c8a7a8ad714cc1ca942681d3400c80380e9029d13ae33f83ab0ad513962e78c12891b0ebc9cf407d802a006c03e443f809a02d21e7c37d079d1006183830316050f3e1b78d7a862f0ad4105430f970a2d1c5bc86b71379076636384e517f23d6a0dec55717b503266b48ebd06fe3bb2053d2b71acd01ee6fe8dbf02fe3b7203bc6e7255d01ce39092eb15ae325a034c43f0a7617bc327400380063f3c053400380ee029c201800300f604f409f8c4309d5000e03980a70212042c80e8073014e042c03b8211061e0c2c8e891cd12ba2fb464e821700ee08445f6804500e605dc05b8c0d004e01a43a787570005029e03b81b7244e01ca04bc901029d01de065809700e6029c03b80c920ea0542064c097014e07640648073037a06fc0a68d4b02d231146e640a78192100c04b83fd0ae601cc344895502120414622812f196a029c0b48dcc83a72b6c89d41bd80e604b44a14097819623bc04b8fcf03a5025e03981d302120ff40ec8097037a0c5c0a98fb11d3d0c5e03981d3021204140de80c903b204b405381bf02ca05a47e384f520e506f604b807303a6042c1fe81d90806032418b8f271fbe1a4411e82431a72257400e81bc862f0ff40398109020a04b4053812d00e6076478b89370216100c05b823d062e232204bc07303a6042c1fe8403089a050409783f3046e0f3c2168469019224dc49c916b012e10f4121895d091a3a446db8e631d42510c6729290812f01cc0e9810b07fa05041f980c9079e04bc49b893908d208dc201824312ba007404b43cf80e6074c0848105025e029c11b83f302160ff423980c9126e2b74039810903b216a4039810b047a0c5e5eb904520c1029e053818883a701cc0ec83cf03a60ff4039844d08d211bc4aa81931e9a0b0417383f307aa38f20e9c07303b20f3c1fe807303b20c5c80b933b09b2074a18bc0730802064c26c85b705260ff416082e3062e11ca2dbc07307aa064a246ca110b6e4d1a200c24300e6064c25b83fd09b211cc91381d9231a46f420182eb1f5608f403983f302ce05a40ec8403213a4b3470a848d23224bbc6be43cf9286053208cc119211106f653c8b8716220b3453c8ab52142388458840a5856e192c86d4097a01a29e2039c0cb03b201cc0de80a502a64514a074073819607641e780a51f623f7c840840307fa24f45fd919f19ba24ec20080a502a2100c03981d902a615cc08e93a91212100c052807303b2054c7d8823d02a2043448683f302a20434139865101e60474840828b1f9e30c44f78097104924f620083cf014a076412183fd02a2054c08e8fb11f9e1a446da84531d0124ee1e780a5210207648ef8150879f0f3c477c3fd0f99235e96691a906d50f3e06583fd079e100c9cf82e7014a07640f3829122ea053474f8403016e232685088d68b032b8c56c8af315de138e22792a4879f07641e780c923bd0f3e20080a503b205347f18119023a) (q (ReplayFast.packedGroup 6 0x20c3f187ed001e3d2c0228047244638cc76483d9276d024e06c8f6b0fda1dcc13980fd01b20a1413980930c1e39c2049c273050a03642b8865307a6183c6d480d91ed61fb43ae87e31e9600c42b8829307721f346a8821b050a09cc0bc817d1906351c63f8e6f1cd20dfc04185772792024c05c8b8b0d7e366467e80cf1ec5194e736860f81a62cd22b8c29307721f346a8821b01b20a14139857107b6183c6a88ebd1d760f6c13986c712123992307cf7d0fda167e3b980fc8ae30a4c3e6821b01b20a14139817f07b636e46e38dc5191e36a229ac0d904360a448148029050a09cc6e08ecf1dce39b40698e550eb202dc12582292516475c3ce44bb9b824364736448d9dca05fc6e143db805a0f6a215c0831671076628781d887b700a40188d208773173c173821b05220b8c001851920564d7c6098391a19a0e3e11c824a85e3143c2898eba84370b8c10d42a580064e2c800870884432c2c26a421b854a01240a1813105ce000c0a482db006a018406c828505260a4413982c10722086c1fd82211446289450089dd12e61554178422180060b041488293050a036416d814905ce04c40a18049054a00d4139839104360fec125806104420fb44c28a8d14da200c5404221847e0fb411089af16ce2d9443f8b548443442438c83a50fb21e3c1108555138e20245cf421b800600d4030938b27860e3c1dc8b4714f22e1c58883a50fb21e3c10d822103de428411f8ab48773000c1dc8985151a29b41d287dd0eca10ac11f8da515160f6c540442b94da000c4c28833146d0ee61dc8b2116ce27240e3842b0f261e443b287db11964cd45d083f1178910ae10d822103de428411f8ac48773156411087930f221f4c3ed8881074a26bc583863310322d8c74784a916d22d84386930f0cd610342228f10874b071c5fa439182ee08dc913891b00ea014c800844508a63ad47078e7716690e3e5128a0113ba25cc50785590e32072c18b42a580920b9c0a480d9050a0a4c1488193071e00d4a148d5105de283c5c3807b054a05fc87a438f85220a4c06c81490092050c0988003006a0a14139836d00ea0f5c1fd83af0496354478980ab054a008c0668d991d7a394473280d901a6143c06580d9005a09cc17180ff0ed21db47a38859251622a47bd43518cb219da19dc51119150c5e451822085e31df49ba822085df032c172c36d2716331a152cdb91b86371c6d48dbf20d641648fb425b8452082a06cc291000a380a06bc36f083101b617394290b9e0b9c148800500da1234697406d800a0a4428c902b1bca15b42998e0900960c9c290836d052638141428def0bb607946288c4f14ea383413983a11c0e144c944802b26a21f8c3f486530cae1cdc421886106a20d4c307859f086e1a6c19d8849014620341ef83b91b3a1cd405d80d91f91001614982911c0a0a146f485db03ca143c1398d97000a00d40368df5005e048c6ff80d71ee6014c0288df71bc605246fe92050fc60a942bb83d31bf1035e1488d9700da37d40178005052638141428de90bb609cc1b683af075a3804a008dfc80db0014024c3a30f99006e02983911ee500161488d97052638141428de90bb607942878de70af200146fa801b016e035c2bc8f47251608a40248e0100da378c293884306520f446fc40498742173c172942880370a440028df51b2e379c04085791a5a009c1498e05050a37a42ed81e50a1e0124700825b1e8e4a2c114801b1bc60a946fb838f0f990a961938bde80373d1c28f8291186a0a146f485351ec212ec6db8ffd181a4ab418b90c7229637ec2b885cd0b9219e400d83a510a21ad4215425b8af2035e42a889901ad012656b80270bb6079428780491bc601b43aa920280db3d1c9458229255a37dc193852518e501262bc8027008a149c10b806d0e96210c19388db071637da002c2911b2e379c6968027052638141428de90bb609cc091800505e20bbc040850f186630dc12d80490f75096e1bf825a809302ec05c80810a1e0c942bc80270bb60794443889f0c960fdc3f186c303061cbc7a3877525163edc3a3884721fe223c02482a484b738041be8a751bf9035e1ea8dfe800b0a446cb8d2d004e0a4c70282851bd2176c6198c3704e6048c7f287e30fda1eb43ae825b001a035c00280d9221a02e405d90d09d3f3a5410a8e3a9d2f16741184e91a04e3ce2714c8eb0dad239e0408511064a15e40be8179004e227c1fb88870f761c3c3f180b91e8e4a2c2ce85c310d6069c067804327f11e2606985db24b107f63c481fc836f06dc473441f8a02107a6dbc32b1b6d1bf62888f7e8883076c71442bf8dfa0afa158c6ff05610cce065833280ab01542204ab780a22ada618c3291de12e9e0e7800323f518de0e6863696e33c845b843f78a220fda186c30d174d239e0d488e68beb006461842bf8bea0afa747c4b30db1398e70f91688dd70c1c38686330dd52f4e0e88bd29cbb3a5c5204447888e111429d83669c87030c7e0896485cb0b941254b9397261c5c38c8b4c97272e4c38f8b509c7b00b419e87ed0ee6192c00680fa9c430114288837f1c2b085c9004dcf8a2248026e6cc73010a1a647e44dcb808e4802004c37f0a1a00226e4c3a10f9900267e180090f7524f61d7893c93cf0f4c36d480f889a203a0b6c19513ce43740b64dafa17e36949cc8dae8897) (ReplayFast.packedGroup 6 0xe7c1c58d971bfa37dc01382228463045403683a31be9045603687cd1be900160028fdc80db01b46968003022a4f0c1d68dfd006a4e546fb836d1c06379c2bc8d97005e48141fb87e30b723d1c945822923864f144a3824a822b01b46968e030a22378c08a893d1b2e37dc017829104620cf2148c06d1a5a045449e8df70a3200d4001836d06de01f461d8dfd183213942e7942a822b01b469680350006380408a836d06e20a4208ace011b2e000c0368d2d006a4e546fb8e030a2200bc19e87e710b21fb43ae87e30e6e378c2938c33186e012c1a98de71e8e00bc2938511064a15e47bd928b1106480c63993f9190216ec2de822b038a18d408a8dcc84631f8c39b927b07b214b40258353085a000c1d785cf285201f45fd840b08de37f48018d331bf507c6288833c80db0cd4030806d06da0dcc1be837f1bee37f47008399193a005c149406d9c0614446cb88870fce21643f6875d0fc63d2c39b802b186630dc0368df90aee020c91192290dfa4a3c1e0864b0146166c05d870f093e057434e81830eea1de440388230e8e211c4338fcb210610e48ee85c280db380c2888d97110e1f9c42c87ed0eba1f8c39b8f4700560ed40368de31bce4a2c7bd9203190208a4050859d27021c3c95682311bee3edc91291e680db380c2888d97110e1f9c42c87e30e6e3d1c1928c33186e07841788e010616084c6f8806d203a379c008857925163dec9108c810ad607c42ce869f0e1e37dc4218f4f0c6a3e3a185c0451b9e380a178c0451c06144470a42b187423802149c36d06fe0dcc7008b031bed0a469c58df68513156462c42118612385a004c2110f9a002207ec17f01f909de19480830e790846188830b000607f61fd824a838307f49454009981e09dc6528009197e00d465c8c6f019615e401783110616092c2dc83f706da0dc49c58caa8013329413b800917e232e4017821103da1c1c0e0830b0aba16e41c74009816e2fc41088cb9042e0022142c003071d09de188830b0006473a0cac57907ed05f634a869282f309dc8ea40d9801629ba067c0931fb90326049877f002a4992053c0a701263f7475d40a7814e024c84c8d66814f29d404994352132503c053868103a61a040bc40a78126029c7ee943501b23b82053c17d012650d484c940f014e033c77740a78192144c6e280a7032a397c0408c8a832b144c1be8e3c819f024c80e80150562146406792650512000c9a0940d1fee157c0da838e82fb03240538093203a00447ee8519213248bc0be8ddb104a36c441f8de10d022fa20bec093203a426406480a7004a3f7428c817d0fc21fb43b9875d252e03ea0becd731a9e0a12064d4351c05029ea1a8e0314ea024c7ee943521323b84053824d019217ec06c8d6681933bbc04980c9286a4264a0785190d0205f4832870527fe29fa0bec0930d0250d484c940f02f317242e69048814f029c7388093286a4264a07901d002a14640648eef019f0ac42f682890da21b3c0e188f51ce9029e7708093203a009400a80111fba50d484c8543058239c46b38cc1197a3aec6e280a705e24604192928902fa05e471887e303c20114457808f01721cd42e780cf01ea03540d38ed90fba21ac0ca83150b7e108456f428586da15bc2b985330d1235ca10dc325008e0dcc71c40d99d760df478940d188a24dea049c27301b2086c1dc809306da10ac1a882931e3e0a4437d8031050a320c7378c7f097613b42eb85d50bb2034424c86c70b121b6482d87150b76155432c884707fa0fe441a898f273a2a72068cd471cde0db483587ed0ee61f8c7a58f471cda0f4c6d48e6901a2020c91193c908fa2ccc41387a7211a4a2c72344bb850a09cc06c83b901260db4215835105263c7c14886fb1cde41ac3f488610fc647b473583250726399c2928c731c8d0a46049836d05260d4419a828505223c4a1a8c4bb1d76036425d821b1ace00a41428e7101a60ee4775842b06a212640498273019204043b8887523ee0e7c77044bb85260d4424c86d90856036410d8285052209cc28786c70326289c0bf902909e236a21a8c3b901b20d4425d848d07aa3ae2278c0290f1112ee1a884bb0436036427883db1d6e36e421582851cca176c06c80d303ca086c6ac850b01260f4c75883290aee020c8aa8e270ca621dc3c291f70a4a3ad41c98eae89e3024c1fd83d107aa0b8c29a44bb81b22fcc064435186a212ec1ea8ee6897710ac287842b01260ee406c828504e60e7c1ea8edd1dca196425d43518856024c1dc821b01b20a1414982731aa20f6c7328ebb1d723adc1a881e501a6176c75a83d307263ac46548eaf0aee1494a0c84f08857024c1b6829301b210ac1428e7301a609cc6cc442b85263af4149842b01b2371c0bf83d51dd110ae06c860f00520a141498e7301a6079404982731b8e0e2c1e88ec91da632a4023842a8c1f0a4c10d8d6886a3142c1a845718f9a3ae22aec37f042e1572064cdc502fe3b9a049c3b90436036414282930f9a35442b8809307b635643078eb71cca3aec75e8eb907a6079406985db1d620ca4041857722aa389c32988050f0a488c29283d90191194e06981e50f66003c5f0804705321e64757460f8f9a024c6dc40c9a76e3aba049c29301b2086c1dc857101260a143e68eef1ce6034c0f28031064a354477483d30192371c6b48ed320d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c1e88cf28a2f130c25f84c101060d341de8c510ffa1fc48ee813f18050d3604184c3097e0d321bbc01b1a120dcc66984c3097e3d6462883d51a220f446798083069b4f3c3a1401b86e6334c662801b19c60d3468b83d10a2e209c679434d898212f41ba834c869f130c26084bd06ee011c3fa834e80370dcc66983d119e6182c00d8c02904f020c1b98cd3102a130c25f88268c17020c1b98cd3102a130c25f860b0702345c28b8827877a200441793e518a21d0c412c3d51a21182e26084bd08b220747a593d286e720546628513005e0dcc684860b0d4e345c6798825090312046714825998a130425e836f249a0c8a240c4c324f20f8c601837d16f10dce6628513102a0dcc671848119fe13743538cf289bb10f41f18365174a2a9426e80008903331420988130fd2230a1b9c02f198a144c1b98cff1f72104a1b9c82506e6300c6628513104e344426c84bf097a1a9c5db848119e5209e66284bf097a230c3f4882f104e1292412c02f198a144c40a84bf097a4f849ed8cf319fe209468888c30fc61fa439b882f0cca1294601882782fe04fc6284825897e12f426c848117190d361a686591891205626184bd07f2200e1f68b9c88af130425e865906f6115c92590ba8ff731541a74797800626fa305c4c1097a182a3a1c4bf097a4f42353d3d30ff64a42347cf890699182e1bd860b064519be029839718b507c601781f08ccb130c260804706e60d3a303c23b20c117fe03c8075120231c22fed3b10f2e2dfa2bdd0a527e511e6008801912bd11563be92f11f950f3e3c5824a86af0b9c8fe41bba44e059414340ad821204ac1a8409783a206ec02680ad012d0c366b6830d06f60f3a186c30d06ee0dd46b8430d9ad63bda128c10b1ef10906000836483e7047c2f38fb080ef07cc55a8003132a01dc1208a3705d22abc0e582c1062a1f743b288cb15720fc49f5424180ee0904226846f158209449988aae84a33d3403b424180ee3d3400191cf155e09045638713000626540e58a3703e62ad403b82510c862a9c164831904961f743b288cb07e22ae2128c00300ee48d41254241955e01dc39082412896513c4608feb0d22190c30d8aa3154e05ac450830d1555090603b87210006265455781cb03e62ad451b861115460b3c18a87dd0eca232c55c82410d1e244421a89150495090603b87210dee19bc36a41f3800601dc1fd942a80ef07cc1fd807683e734ac04cc07707f22b0c03b8ac511fa23fc0018995158228dc04c82c105be0b8c5538aa308aa18cc1838555039a12f438a859b102a424ca458d151e9e009c432886b00c61ef443e880d04a2199483e90a30c0e17fc04184790af607cc3a191b70d4d02665628ac3146e15540018995039a076c03b85fd15460b4c04c8abd023e4cf4233814f00c201d4a458ab922a60d5c37f921504821b0406245fd958641c456385fd0932128424d89e910de2afa2fecac5146e1554001899500ee345422ac3ed157101de001899500ee2ae40518ab5158a11545608003132a07346228a368513072c1444455958a01dc51b83ff15861c5455c8ab5000626545618afd046e07144f44241823e111412083ea80ef2b1455a807708aa0fbc5604077956a2b1447e88ff000626541f78ac10e2e07348d2883910761fdc79a886707e22b0c2a98803146e019c995933f272201dc05f92d70a1e0b4c7f28aa30fc641c439785fd158d200e00189950e2e469442087df155e502451b47e58046107463647bb95ea35dc5e2432f93ba2a24536832f151d1ece1fc87cc8a83448c2a08e288f2f2d1c4de9321170d1e4e0ad82f48f23265c5708ad524922ba23c4c3ef06cd1e169c98a42854b0bf4436400980120a920bec00902f91de60048c8684e3002413846c180121b022f2c0090bc91dd600489128eb3002447c44eb801213aa039c00900e50abe00482ae8eab0024791473f8012476239ec00923bd1bd600486f48e6300248e347098012414a383c0091d891c16004899a831300240c446fd801235e20d8c00903611bee0048d568b8b00242e246f38012458a02cc00900b1039e00480e68aff00242bf46c580123d7234dc0091afd1a560048d908cf3002465a46778012321233ac00919b119ce0048d028cd700243394657801234e2329c0091919000600480008c6b002448f460f80122562203c009080d17360048aa08b93002433a4135801204d22d7c0091259162600488ec8adf00243f2456b80121cfa2aec0090e1114f600486f28a6b00247a045238012148a265c0090995132600484c8886b002421a40df8012037a0e1c009038506fe00481be8a5b0f0c36d450798ba465c3628bbc89e309342fd84ed81e6045225dc4a1039245dc7da941a88fb29145718af513da26645758715038a2bf20efc73103be137c74784b30dae3ea42f48bea8873004c7a2442b80661e5a1fec10b12c50fde2d790e4840f14f410343b980120414084818714210e665a78a7314d101de99b855300ed0d4600481d118ed0c460ee8f5084eb4fe44b4419581a609d457d4037805e065200dc03700350c2e0ba82f187860faa158c50700d90a4e018855a8523074448d425982fe38f2118c5eb17d5088e004825880e3024c03881ea822b024c14b406d812642aa002c06d1bea045415881151c0601b46fa80051be214241188d2d0432) (ReplayFast.packedGroup 6 0x76c7d48f4d0b4215cc3e186f10f164e1c0018f6f00fa182c01984c9271606d4001840b07d60f4c1e183d11025182e00181db0352182a409c5071df51f1600180350f9a0b923e1c5a11e9a000c3e18e810ae63b7c53c8215043238ac9e18d608f87076c7d486ef0f163d3422984dd823e137422447ad948229a452888a114c11d461459074800f084c32e829b05ae1f0c3e287ad0ea2001ca19416f80ea01e40b74801974e091c50345898dde1bdc37f91830b111ffe736817f1b511ff62c9904e8ff7014419947f580fa382a296c52d08151fce38c871317b5075e1f481d68fe3358c77282191d0503b607692e28e670c7c39947e1805a00a468f472da36a47cc39644919e2a12423d8c09320391d1e0e68e428e8711a4801472d931a26e416489a4852300d409b86c10d8902b605682908dd3032c28c80350dd11bae06580350a32173c1d786e992664b2c8c3807d1e9a354a371c39f02a11a9e3f592908d1f07bc44786e705551a3629988e08cff176c13c934285733dd41b5853b057119d6834896d220d199e36786d10385172648a85c88ccb11bc17088b1075e3a2a2bac45127390e760ed811f05d23e7c1ce872c8a2f199c0d4c1a90f6113ae39290e289cb076c08e8c6289c3279c20544dd8006047c7d88fe7029e014c7b780c489b7080c7d144c38d1a3254260c6431ff1109647a842486cb11a41b244bf8b96070a25ec04d07d512961f2843e894707742b344818c32184c47d8d1888c33cdc9ce44578002511a108c12d1121006e00d8210888f006c375441b8036239a20ac01b2471104e00d8fc887e7006c2ba43bd80363d3a1ddc01b25d10df600d91be834f006c0d3437780361d1a1b9c01b11150dc600d884a86ab006c424434f8036211a1a6c10906a10ce65c18b6b1711075e2238364834b076c8ba419b8cfe139200dc1a507a606941dd84130672075c623801b06f60dbc1be8c4d187a49e45f3401b803620540cd84c3097e0fbc5bd401b86720eec0eb8c4708263144288801b094630f200dc01b0776075c1a68c4d0a2a205419c81a507c64fdc299841b24550d3620983bb03ae0ce4623881506f6145a0ebc81503360ce47c683bb08260d3c37484c307de0ffc1a681d70a2e286c5aa8371173d0d360cd83ff07de20541a683391f1a104c1a786e9098612fc5bd8b5717520d541b8c17f213e0dec682435588260d3c7f287e9105e12fc25e84a518ce31e21a6c34d06720d3c209802f097e12f46888d091a2e13ac416838a869b0ce40d28413097e12f46888d0909d6129441787e90fc20dbc2404339869e104c01784bf097a0dcc1a6835502fe1294415882f10221fa420a8fe506720db40d28ce309ba33fa1aac1a50776104c00d8c3d072650b41f98c2b18a22f9c7108e4f18990d361a784130776006c1a68355189a31447f283710fc50d561a78413005e130c25f84c1097a05fc252882b106220bc39b87730fd24a44270942506a90dce1dd8413069e312c1bb83f319be1fc468783730e6e1f8c1de43f3875a066c26d81a500360f8c02991f11f0e118433a856f27c61ab431043778776312c209834f00360ddc1188cfb082a204c3f483bd9fca34421bbcbff0776312c0d2841319360ddc687837f180a1d0c6768cdf162631921bbc01b0a3a104c19a83ab0cfe2fe21b9c01b0cca0dcc5ff927518c90dc639b866506e62f9c93a8c2a869b104c286834f005e0dc4347833c834b06941dd834f082612fc25e834d19de31040bf84a5105e1fa47f28cf2869b06941dd834f082600bc22b834c834b066c254819b098612fc1de419b8dd2130c0cd81a50dc612f45ce83ed07e60fc41bb8b828c1700d42ae44eb87760d3c628817f1a2112b62e881c288b708dc7b2434d98a234441a68cf283af12b40b481d7031910f634291ee869f0d3c60383bb9f9e006a1c5c37b0a1a0cf21a7c01b0d4e308c1a7838b184a0eac27586bd184e116c25f84bd006214449b7438b8716305c1dd87f118290eee00d84c3068a2f941e89225184e306c3f987ff07750e2e1c58be5069e0e4c21e845b8f9a305221ec37f0a2d0e2e1a783930036130425e8345182a2dcc3f18811082a307421e923d07de2eba1a7c4c1097a307c1c58c1500620d3c612850d06f6493419e434f983e116c1d7839517ca0d3c60b445b983e0e2c60a80310c16116c60b836f0a2d182e60f838b182a03cc26084bd17ca0df45c191c516fd116e93c860a8717006c26084bd068a146c5f2834f182e0e2c1e88f3f1836004428b8c2707020eec61288010a6648b441083f1241e116a3f8c3710e871a3c66646a787aa305401883d30c17306c22b8c268947130c26084bd06de116440e88210e6e1fa43fd4457a4ee0eea00dcc11198a006c2878413005e4f647be86a70fd220bc251845719d20f4c67d4517898612f45c183ef16f1115e662801b102a104c017850f1efa1fa441784a310421f8c39b85170c160f4c26084bd1a0a115c687874317fe0df422c4743927a032c9e18cdf06e63192305c4dd07a6337c332837317fe31ec63245178a1e1a9c6574413902a1f3465343bd87de2e6a1bbcbbf138a449c544437389861304961401b803634241b98cd3102a0ddc67183d119e620940418cc5098612fc1a683bd18a2200401d88131e7e104c27b93dc86ef0ddc68b801b1a120dcc66983d51a22)) (q (ReplayFast.packedGroup 6 0x26409f90751f9e3f740758bd702ee00fc02b87af06da03b4082c2011ae2351469280810ed103b67ee8d5101da04144fb92010f1904166a88d1b020a02043258fd8820b34c472640ed81da27dc68d82170432387432580811c2503b607692011d7903b610b82191c49017e0008141025e04fc084810b03d613d40758bd71fba0744792819117a605940b4805f1f521bbc86d86071431017e084810b17a602640008141025e03ac5eb8fdd020a08dc0bb805f000625743f98f75040607f42394099821603ac5eb8f4d208a0b1404c40bd828204fc084810b03d613cc7ee81d10006061c2d28709150d0266000810b02823f740bb805f9b663a1c73d8c671c910006084810b1f9e41d47ee8105046e074400180011e9a1a44160813d00be06d445c894f1e4a092c24c87290d16115c18683b32281017e08590751f9e0004348812d027a0b041df80eb17ae41147a6810903d613dc0018fdd020a088c1a8816901da50f49838349209a0fec6a940018212042c0759075020a0744000813d0256017c04c835100ea01443e287f3058e1f0a04cc0031172092c00181b507f6157202fc001025604f4030810b01d62f5c0e8823b1f52062c9e280a50e161bbc37680750bfe0d340ea807f0112026c2f3849906da042408581eb09ee41d47e78fdd1aa2000c0758bd7046e05dc80391170132017c6308ddd0ed23c0202fc05f0c9638ec74a82151e0d02664fb805f0c96339c6a586b080bf26a405e8af31c4611ea000c10902160744000805f02a6062c305815480bf042c000823b1f3241840e88245021207ac27990751f9e3f746a8800301d6041411b8177025a017c48c8901069a2b2403f894f093251dc0d8836b06da10b410889f71fb2192c04c89a9066e1eec3f48fdb104211646df42119aa2084475e864b1a5246c46d342118422192c6ef8d29042e369a108ce3b1e0e085c6ba405f821641d47ee8105021208dc001805f129e015ca3b405f803204b4084810b03d613d47ee822303120be402f400181d62f5c08281090216000445c8241025a0bac4a482108483042408581eb09e63f3c83a8fdd046e07440a98fb10236241c1208f2d06d10006084810b03d613cc7ee81d10006092c0008d8d002d0006084810b03d613d42798fcf01d62f5c83a8fdd020a08dc0e882eb1f8a0904000818702ca0be60b49072800304b43848223129e000446b4241861a0ecc9d8849481d70414084810b046e07440018167016203ac2b382c1028204f4111894f05f20bac7ee907503d613cc3848c6b0496447c1fd824108a60c342fe42f98216159c16f82f88acf1624075c167020a042408581d11172460c17d85670d6603aa2c4c167020a042408581d103d6339427982f90b121c2444e47f3a2e222723e3c203113912562298ee28923124482084948f8718949d88e888ed7073c0e689b88ed33c7c325474387c60f5a322cbbf173a49245b1463f96c62c741648a88800f371c0038dbe894b17ac3a140c7818e129204bc09721010d5e085835682fb18fc0be41b7836a06da2fac0130be9107e322841e8197032c9ca473b8a3240aa374ca2f12f228b48378835104627ec8678a2a82ab3f740aa46d383c6332a360c72719f1148e2918a3c8cdf13344ab43b786262dc2052c11d01490d961b283b682df05bc7ef44158bf61c3c2a184150c5a1a2a306c1db2675168617581dd171d144e58690b50fe5142e2599018897b056c3c0445da5f61bf2218c5cf0dd1109e03b899915e6501457a44178c7e158479e43fd8bb210bc20b43a98d8240521bdcb9519c22d4a1bac34f10690dbe38993ef12d50d8634f916c824b0494011894f06c240ec1f5420d89fa13dc1068e928647056c8b642d7a01e2df41708af68533444c6c34103a8960eda020c6c715f1001e6e1850b1b6617ec63e8273000e00140208db900620dec7d28323203e49b42e987e91b7a0334410920d08b90106003880f1a3e370c02083750cde36ea020cdc31b6617ec63e844d0d22001c4078d1f0ff60e8c25e40079b8609cc6d9828b008236a468f85db0702001c6d08dc304320e042fd8c7d1602040c43b85250f8e36ec42782d6808301040248db8808336cc14a8dc70cba0a2c6d4804104e6144c0bc88710e760a646d092331b5a370c1b7893d1b750a6632e827318f60db42188a8d05321b4c11d91c2808309cc2268db30ca20ea414582950b4236a46e386911b72176c289860d10ea1fac9448d1f127a36ec1b78dad086201046d043a9800a1944139844d02a20ff466b8dc70d220ea449e8db9108a144c018901f084e36f21fec44d07fa05440018db3000a194413982971b52411430d80d3068a36e401880ff0ed21dac3b78737103e1fa41c58dc3127a422c6dd8da106de49ec14d845f133e2c8c88189f48b4300f42268295099344fc34843a9889a1a441d48150897b36846d9821514f901a637f806907d5062e7a6878b03b6132462181a9031614d425e44c98b421e2c001840b03b63ea437884c902a600cc3e180531ee51f0e7a685a10ae61f0c3c5800308160f441f18cc689931e2c2d080030816047c264860b8c1623a2264c78b1e9a204c25ec4530991014e02984bc903b205400181510352157240ac03500720542409c10912c5132626481510072076c26481530b421e2c001890d0816182e1e389068993) (ReplayFast.packedGroup 6 0x77c57a8bbf036612bc5dc938704763d3416082df151601dc5e28b1f03de128c41c87bd236e0a9c5a0824d206d0d067a68bc4836741c439383cf147101e600189c707da2e7c0519041023e0ed41ee91b3068e01dc42284490dde0d0403c824303650d0690a841d0916047c22486f70dde21141e590410fca22e403a865303670ecc5118d9f094224fc5e3415fa082047c1a183411f3a1ad451190f10fca12840af835d178e0f240d944a5918e2efa144c003138e406479484eb170a2f142268463176218c41448a8a89471c5c00189c7039a1354a1d8499050e288a0d9c4af118a06cc21bd12308910f863908003138e028c21b83e10b2a34640e18b1f0c82045c5d84437868e10dc4228bb0892b2e1423bc8cb08b30fbc5cf43df938e3e4c5cf434b9516000c83889c716ca072c1ef824b06962f145fa87dd0faa1dec3e4847708b24284742445984ba2d048388b650006271c0e58459017a288a23dc3ad0699116611482730d7a25444a984591d0a3a1c2a4854f1c9215e42c5885510ba3d1c42187711e864a2c12b866888ef000c838824b06964ffc323873b149d11660ab815b0e9a2d0222bc00120110f7e18983df14460b0454582d505922f1458f8003283a41141258b41049a16dc5e3834b8c36315c1ed834a87bf03ac5b282c115160b541648bc5163e061c05e8c7b235d02de05b8291800626ba05bc5cf16ca150c1488b63016e0e841f68b550b36028c68a8965093221ac40683df076a0f5a05bc5cf052202dc20585cf049632246d242918b9e2d941fc83ef168e2d540ee845716d2137c190846305222d9a22bc23714020714051859b0e1e449c53644278dba1b942e1418983124c3c23b90f8883f1a1c399441392de262c250898e87b7325c36c84b3128a138428c868c879f0ba49c343b980023a62056c07500f202b21bcc1dd08c645d20ebcf650a7a043c07281d686e315f47ef869a86d3076c8f24351894a189a1a6c00112c50d2628e828d24a50cb603682e122390c66051859b0e8d0be60008e0a83e707cc26e42c7838e127466442a197820b545444291a20a2d7a143c001032509ae81f8fb52085098e96a80c2848700049f9422d80020cb20a7c00100061fd208cc0a5238503b634f889d205e18b4126932506e101fe0ad869f0825008e11d802300a231ec55b90c9278a364c8e184fb1d3a0a2c1d684e480473d340ed823b0486008c09f8149079e3ea438586ef113a381477780611d1201247198dc71d7a39642bc8511064a00b40f08fe518ce3f8459b87e30fda1f9c0bf8f470eba216494592030b2208b4115844307760a84295862f164d008e12180351dde008c03680cf0f62024c09e82b105be13dc7028eed05ca38cc6e38ebd1cb20964293802d1fca0c942bc8fe12016227c3f182ed0b7616f4639826b0776177c7394023806a008c80e8eed03b63ea4377889d00461bb401a81eb09ee05ac7398fdd203a35440c5836d1e9a03b411d824300fe04647028ef501a62bdc8128286823301d414883e508b901fe011818b03b6090c11d80ed006a241c0a783ed0df9008e0ed8fa9031601d40f4811904c604ac1d4828b058e0e8c37886ed0b0600d4011807f06da3bbc1cb85090a8639cc0f28a9f0dda1bbc6c48449186214142e985f9247e11d418c87830e8a0be49e48dd48633149c2928e3e85f3079442187e303e23af2163c3af1dd9098e0ed8fa90dda0464377889d1e9a145c56d8eed1e9a076c08c8fa90dde2274376851715b600d40c5807504c60a5c8f4827306da3bbc28483a31c0a0b1c6598a8c858f3a7c67e8ea3042a3902143cf010cc23a5213cc1bf0996333a120c6911519057e1a1841f02bd088e2838e8281c7038c000810e80e3024c03880112341084634f8330840322cc38241fda2c21f0406841d58e42186c5dd41bd9eee3bf20d8c2d50aaa1ce418c86e7110906467ef9081094506269468ef92179061e000895482d3299c52f4165846e2d8a092c1bd172d042611992ac820b11448c7902d01a103e604d823881d7026400080eb05c603b48e48047032612dc90b40ed81d60b8c7ee82df01320db400081d1204609147a68177032646f425883d3096e418c14387310292119c3ba83ab07263544076810515ee042407c863906f103e66a8800507b6034c07c876d0ede1d5c3f491ef20d63ac2084c105024a042469b8e64824b365469b8daa821337ac4a18dec820b042408581051b51042e13c80048213371c082c005141a3c4c927864b01063b2a076c00102ee27dc5228e05141a3b6c777924f1b8d03ae04c80bd800247f204cc1d101323ea437880030002255412282370816064c1e9805318b5026688f80990292074412292b305be0b8c00090231e9a064c312800300fa000411b81d120c646f439883d3081602f45ec8453006a002409240bd94923b3476f409985be00040e890630476064c25b8047046e3d3417191bd0e62113412292b300060264524842681331894850805f800a015e7828e6e808f3de4000cfcf2796017c25881d10002017c05e82450212042c0f584f30b4a061c3848003077202640a0813f20ea3f3c7ee8d5101d62f5c11b817700ae240403f840b06da0e4c08280ed1b46011c022864b1c69015e11b805f0212042c0f584f7202607440008141017a3ea437784f30b4a061c384812f0312))) (q (q (ReplayFast.packedGroup 6 0x42dc3ea87c901622f0c8d6824d0fae21cc08288d30d6e141c0bf8b9d05ce00141e1803924323502082ca2101522cfc7a68b6300f242dc3ea87c901622f0c8d6824d21fa1f7434f82730fae21cc40686510b0e161404981e903ce092c114928b0f3621848ea8663176e04141e182991a81044638e91bb21ae02fc04e809f044a3d248a4410580f21c7418189c5129625345ce859b2272028c84f834f0102177c88740b9a08a2c72058cf4d16c601e40548b3f144242dc3ea87c90fba1dec30d815b0db2327c24c8697207e0d0c17a40a9815211c405c8f4d138a02a405880a3100502c65b181cb00f202c45108af3216a1f7440687650fb21ef43dc871d0ca243540618091020a2c7416183ed0c8a2e7435b8fcb0a120d1c4298845042e468c5d7410580c22bcc238904505c209340a88a8901e60b3c13e40b985ce315c0b7910b25ce256c3488feb06920bfa054cb8300f23d345b1871d138a072c54488cd0aae2bf40338077173a36940f6821f059e0b24579941d163902668808a4480f301e47a68bc500f202a405c8bc70f76189411d80a915ea01e40ed8a8b05a6026416f8e88813301dc0548af501322a2c58f87b503de2d040b986571c6502e60d98078813301e40d98bb900f2026405c84b91e9a02645118bc7093e02a43dd86251dd102e60ea8bb9178e1a7404c8a23093e02a457a80791516000c4e381c500ce0fbc5cf80a301861d844398ff3068101e60548af51516000c4e38099144607145b282cf062a1f743b28105170a232c5cf8079178e0fbc05c40798006271c5b28a8b0132288c0e280a915ea0b3c18a87dd0eca04145c288cb173e01e40888bb90d5a057c5df911109c62f145d888330e42190403b85b50385057e25582888223000c4e38099144607145b280a915ea2a2c16783150fba20f41638bbf09660a22082c003138e026451181c500f22d940548af515160b3c18a87dd0eca0fb41ef40b98006271c04c8a23038a2d940548af515160b3c18a87dd107a0f7203cc003138e2a2c0338b85020a2f1c2858105178e2a2c00189c700ce2e1404c8a23038a2d940548af5059e0c543ee880d0faa0c0c5df8111093a2ee435692a502be05ec05c837700f20f841ab40798132288c00189c7177e12745dc80a915ea2a2c5b282cf254a113424c81c5062a1f74406883d178a0c6c03c415f8006271c04c8a23038a2d940548af515160b3c18a87dd0eca0f3a088cb65177e2a2c0548dd115e904165458b6501522bd4167815f020a225c5df410580062a2c4e3806703a902a612e819d176202a45e28a8b059a04445e381050132288c5b2928d0fb21ef43ea91a303ea45843eb88730f92057c3868953031248dc5a0869f21fa234c12a8f310da50626545825d01522f14166819d176204445e381050132288c5b2928d0fb21ef48d181f50fba1f4c001815f138e07144a88bb9217a4c3c0c48c3906dd0416a40819d176202a45e28a8b04ba0b340888bc70e1a09cc00189c70132288c0e2895112a62efc2508451020a07f480285a30bf609341718b412232349a0cec25d01522f145458003138e06745df8819170a119c16c82e303b63ea437781f285b302645118111178e06745df84a101522f14545825d059a225c5b2419d81522f14545825d059a04445e3870d0132288c00189c703ba118ca408b6502be4a343ec87d50f7a3edc0ce878101e645d4030880908b10676166819f033a055c27c868f0a6a01847c5807684bb2c7c12e81ab1682076c16d8111178e02a45e282730132288c4a88953290208ec7d48bbf0dde168c44e844d08a245cc5d8425d82222f1c0af809914462d9454580a9178a0b5458f870d0006271c0e282d904ba2d0216cd28d0fae21cc3ea87c90fba1dec34f85b7042243f481e86cd1e622f847ff8f7a82bf02645118b65251a1f743b28a8b0006271c2508bbf07f21252088c0a920e22d940888b1f05b60d2a088cbc50132288c54582d5074a1f744068003138e04445df815f10320d7444b8bb9170a1134228849900f301e45d84111822207561fc8b84822302645118a8b05aa0e943ee8765000611dc4e340a981523d345b240a981522efc04c8a230222437c5e3411195160b9c0548bbf03aa2ec40888b8509c60b241a58b1e8223186c16c8471204e2132054ca8b0006271c1fc8b8500ce026451181c51e5211bc0ee82e701522c7c18383ef09522e7c5dc80a31f2605743af83770222045c0a98bb10862140a1eec099144645dc5df431b977e1144252415f977e20f404c82c71445026600189c701322d940e5911f178e1c4c11b8bbf0636126426a88410fbe431204cc15f01310d765e28313254a0b046da82d106962bd20afc15f223e2f1a0afc15f06b90f3e899835787da2e7a0afc003138e08dc5df81cd0636126438884d510821f7c00081d10626057c5e2835708e2517c162888882bf000c4e38237177e073418d84990e22135442087df02bd06ee00081ba86370c6c1aec0eb16c90c6e88f8237177e00040e8831b25c22ee218dcbc70006271c0e691a710821f7c18d4343849a13b216cd11f1446000c4e381b316ca142c5df871f0932071426a88410fbe0d0c238891715ea0b645cc8b1e8687000c4e3911f144607140d98b650a162efc38f849909aa21043ef8bc502bf5024545407982be01e41eb41b3a0e2) (ReplayFast.packedGroup 6 0x7c476387e310220ff2195c0571aca012475c80d517d901ae2878eea80af0d0406a8eb917da3a140498f6b0fc62044604842d0fda1d4c3b9802900c20cac2fd8b3501f6015c0388e2f03c2011439a834300d60db46488add1b86020c1f18ed08687023c6e143419dd60ccc01480d50bb209ec07f877110ea226c1ea8ee48667033c742431b80920bba188d0671cad09066598240858b03bc73742a994f629a47dd90ec833312dc0c9419795e64a941228ad882f7073489b8f9282cb05ec16682d5160904ce23d85cf069a036e1228145089a31ec01a83ff0806018411f893b01b617ec28e8cd70f9a472481781330e52105c4228cad1ff6187433883f1172215fc38383d702ea12640cc82c502ca4a9414b899d135626c44d68197132505960b28f0b1576072c06182a912c21d7c370837b1756426c5e642c5858a05941648b2913462c940e5836e858b0a5c162901b133a26ac4d8819713590b164c882c913250a5e0e684d110763cd47c980c301422ae20ccc5a905fe0c4438f871114ed04ce06d83ff0ba2172c099851d0dee15bc23986210c92415c1e981ae826715bc28e8403127631ec79e81c30a0a23ac5f140db880624ec1228c7b03323f7485584f701b604fc22683ff176a100c03e83ff12ba09b477a8f911405036e201807d027e04cc1ff872901b6211449a8c3f1dea0b142c04199880624ec11f82450266113463d83ff00c207a40cc80db108a282c1f8863d076a27bc895846b254a0b2438f899f21d22c5a0ccc1e9027e0a5c01a81450806157449d807d18f60c6c0cc902106663cf42e885cb0df61092199c40300fa091409f814507fe1bbc37f85af20c648dc25c8db50c56349c513431b98f60ffc5da4311899e20ec4208f350fbe073406180a11476202c51942ff930243b44c5415f82be0bce89e85e4840b0ba43c540ab85e62c54102831103ba0474160828b03d240bc1019015015628a2147c28f0c3e0752102c2ff0b6a2c541798d230582000c109838f03d21b7c10285050406079c69183c51af60a2c80b818885ff000c109840a85e731ec58a800304260b0444e86ff00fa00d445c838e84272c541608bdd05fe4afc1098c7b0c45084e1098b1517ba0b0417f92cf06663dd4126831b0b6e0bcc38c8b9327422e5a179c213162a0b0417f831b05e60d0c877844d06810d0e95f8d4f22d10d065c382d51e650bce1098b1517ba0b0417f92cf06663dd4126815b08060bcc9cb87d50f920bd434b864d023a0fd425642ff87fe084c5c382d505fd0cce53082d516750c6e4ec82d5142d084e1ff8a6916a22c545c98b4d07e20b0470f8b45042611348b48b488427100c4d581cd09ae43a441a82131f6e423411f8aac86170c2c33b42ff95263cca179c98305aa270216ccfcb213e02442c3885285a7421c22942c780025172144d0af1f2509f66b78f0306fe51aa12fc03b027204ec12f8fdd052a00ec09d813907421a4201dc0cf0f9a11c401d815108f20cca01dc7cd074209f401d87cd017a11c434882950a7909f63e684710746420212fce4500761322009c01f0026306212ec45308e63a0212ac63306a908f6001922329363dfa110c5cf2569087e2389034841b00bc64c41fd8aa6155c54641f5836a22e432b41f38d6a31b20d9c0d30365075615d8ebf05ba448c5f141d382ee2c3a0d9c08122924a2a0cec0c30ebe3cd47db883b044213120c4c20504be0f32028c48d1c2100ce0a7800300663dcc0289071031201f49758d528313000c019814f00fa3dcc028861f0c2e41c4001824b11f630620bac07d0aba3dbc0ba4185898e16ba0c0c16f03363f3c375815082f72c641648b5a82e7126431091eb0bd2124c1fc850682df05cc049868102de0bac08e877f00221894391817b0a0217b42b785ab041905ee28a8093115905ce0cd943501264724866868102de1454001902b26be0e3a0b7c0930d0209140e9415f8da2189208bc1cb038e25da088c0a30b363eb486141058dbe1cb207cc23d07b502c67bb8894815302c488f81111e9a2d8c4e280a9167e2f0c40587d50f921f743b287d90f7a02c403c871d03960c0c17381d1000204146838b1d175e045c31d837d0b2a167403b815f034e03e40f6863f2345057e40587dd0eca072c0cf80c300c20b2a088cf4d16c627140548b3f1786202c3ea87c90fba1d9405881cb15e607440008105163a0d848b78157176e12c40c64105a08a0474170824d08ae46ac030881a816302a459f8f4d16c601e451090b70faa1f240588af3022204145e1411180f23d345b180a9167e288485b87d50f9202c4579815f163a337451089c500f23d340548b3f016204443908b63216e1f743ea87c90fb6219c579815f163a023c406815b1296253417a8f970d2e1b9435086a3176e1c0449f891109022e7455d90d3084e1424887415f82b60d848b78bc3176e12bc0af411195e62d8c85b87d50f921f743bd815b138a072c0c28499020a2f0c088815f1639044685b87d50f922bcc3ee877b02b6072c0c080f50eca252c4a69045049a0bd417986a30221057e39088a5064504160ad91ad06c202e612680b881633d345b1807901522cfc4e28a21216e1f543e487dd0eca1dec0ad81cb129625340588bc30d3e43f48d6824d020a060407980d3022a17ec36485850221041651080a9167e3d345b18079138a)) (q (ReplayFast.packedGroup 6 0x7c444f864b041a1f8c34c81c51e8e4a2c910822b04c61e4a0ecc5550aae14242a180810af2352410a903103b2356401781fb03e2227c32587a30fc61f2c7a391ad244107662848fdd04e60762124c0cf1fba3524139903103b30f440ec4243864a41dc0f841d99fba147c01e83d5007f347c6ae8d431ac6090c114803f03b235a201fcd5d0652347c6a18fcf051a00148148d4705321f840698209007e09d2121c5792516021c3ce8f4710aa164444c849f1ad21d6c11ecfcf000907ee28485570b7607c4106888f0f29074e36c8cda8387150c0a881c31f9e09020e1c543066a4c1c0f887e910421f8c7a385091f9e32cc0e182191d123a0422f8e491a1613bc633820d251641bc2de81c92201070e2a18cb3066a4c1c0f887e910421f8c7a3802f0a1235846b4845f1a86342c6e9820d0f564a2a0e0c729246a3fac11f84c0837b0fc470f41b79eca3dca0c7c2cf05a22a320afc24505d503d61228b4701ea0ffc5c14123823a057a07ac123023a057c07a412385c2063c95288970932048c2668003038206dc16d9341089a1c8c2af81c30d5a19bc7b383f1037906de39185cb089a04740e882431ede01f4229860f036e3d9a0e0c18f112e1264891812281eb063c44b84990246448c24c8723099a4d0407a81c2831f0c4c16082130b9e190c0ca92348247048c08e80ff0582057e09984568247048c266831304260ce444b41239712048c50990ec824703fc1608b8921be13340c7815f0c86048c0cac44d2661063e1608001026625520afc31305520b244f941238e521a4c6be85650ac2171c35a843481ff133444b849901fe33c444b40ff858e0ce207ec003137903d63568cba81ab076c234864109b90336000818e819712e428389e2817717742f0834e80d717ec36386d9144d015e2bb803187a63572007c0311d0a015c05d8e2f03c200c4742809301963b947758dc300d63ae401783251aca0114066930709b20f4c768808302461d7400791ef2452019c0a0800501ea2912066cdc31aca01ac75c8eeb196e033407d8e56819b370c06680811cad0336002803900d63ae46e180311d0a3bac0f887e3017638bc02281e1012600bc28883250c96074c39a40bb80623a140658eeb1b8601ac75c8511064a01c473781e51cae02042bc80cd1aca03540798fcf1dda176c0a08edf260e4a2412484ef041a192c3f18fe10d861cbc05d903d2332170a06ac0cd1aca370c72b80311d0a01c4737809301963b940358eb91dd632dc00280d51dda1dfc00880fb06da4c1c648868323e2057a07dc0810a22106c32540d5800a034c0858b34819b00c474280578126472409e80571dd9032e0358eb91dd6370c18880cb000a00c467a8e8481973bac6e1806b1d7212642468c671cad01ae19980319b86032c75c8eeb00d6001401880d5067e1fb40668d65260e1d7465b8e570836220a066c06b000a033413d8c691dd9033607d806b000a035476f80cb1d7200c4775833f0fda1dcc5548ed701fe034c73785f7019a0b047768cb320060cac2169307096903ee03580051dd6032c75c8031067e1fb43b980ff01a639bc1468dc300d6001477580cb1d7200c419f87ed0ee603fc0698e6f019a2aa476b85f704de0bb47f08e5681ab032c75c8eeb00d600140188dc301aa3b9419f87ed0ee603f406a8eeb01963ae4035800500620cfc3f687730a2212340ca8e6f1b8609cc13d8eed0a3a17b492780fb1dae03341a840d59b863bac035800501963ae401884d907a63b44041833f0fc61fb43f38f4b0ee621649e4847501aa03ec0bb84b903071af494740d581aa034c1628ed6824714443f6880510be07c41b6823c81972eb4024806b05820542042c1fb081501ae0658d6505823f3c776806b02460db40428241073e0e4c75c8dcb1d8d0216091836d1f9e3bb403580cb1aca370c0138eeb01e60b0472b80810af2070475c83251a1607c4277820d0c96227c3f180bb00c61b0c7a38085030643fc94541c19f9e3bb41cf8fdd07aa32cc1458ee50c1239ba091c57101963bac09190311b86395c2bc808103c63f3c776806b1aca009c0798cb7064a0cd40e08ed705fa2f5c73783410bb610ec7638c9103e213bc12487e30e5e1b0c35f88430a520ef20e0c027229a02ec03181c082473f3c776806b0196359406c8eb902463b1c6488dca8247370c77582c11f9e090406c8eb9064a3bb403580cb1aca009c09184f723b63b5c2ec8fe50fc61f9c42c8e5703c6269c6338ee509b22a246e9872f24a107067f287e710b21f8c0358e570102269c6338fe1190236dc2d841239d720b047e78241089a032c6b280031b86009c77680391dd607ac139828b1cde176c0918ee509b20f4c72b82990f3238bc00b804505362a2c4be8a57280a070206cc51f27c9032e0248eb91f9e0be4776405786563a1400280491d7200d402b809302923b5c065831b01b23fc2195c00500923ae47b587ed04f60cac7728dc302fe167a195c343065600121a1c0491d720be66e1802f058201ac2fd8035027e3b7c65983411cde3df417c87e91dae2084065831b1fde3b1a1a0c2c10bf632cc930817885f3039414582f88657012475c8dc300ae3daca0a8ed70fc639bc7a58eeb06560f4c768432b8aee020c49b83c080af035402b8d6506820cac742434180923ae46e1803502923bac76f831b0196) (ReplayFast.packedGroup 6 0xd403e8f6f1ee624ec3758149001231ec20591b9009a05140a48053078a0f4c7d481931b120c2c0f48b74806300fc004800d029200f46108031000631ec6c1814a807f00240068149007a1f3411b8031006a3dcc0268145000631ec1258d83071e07a427f859511f63a341328175115600fc26c80850c560ed403c90a112e6286c5188110807f000c03089f1020a05940e28f93014602143af83b5223500c601a8f73009a1bac006814918f6000c06d8f4d04960e3c27f8f9a801b00d463d80031ee601340069099239200c401f804b077e0ffc1c7404b809608fc449404ba142003a01fc031046e00d47b9804d007e1de40068fdd23924264001807d1ede091417480230d820b949d84031806a3dcc026803f0ef2003484c804f00063dbc49d8c7b009600c416f82e901d6102c02b845321423b7a02bc44918a60a94034404b806a3dcc01f800d03d613dc7ee91c92132013c001807d1276002463d85b9009619448d7931904da400c002800f05ca1c0c6498292809709147b9804d02860b0400182eb22d2114c0cb8bd90de6025417285fc807f00d400681eb09ee3f748e49099000601f400490f7103a062c0ee803d05de03d41368ef523f100f663d8033800600c2006c003001231ec049881d0316077400680319b06102a006c009012620740ee818b12c60034018851d0f9a1bac049800300fa3dbc49d803518f617442e586fb0c42150436782ef04263a0412e82d318a6508c2c140318012024c40e81dd12c6062c0d487cd0b96174408a86eb001a00d47b9804f000601f449d81e9006245a49da81848063024c01a800304ba0b94109400d8862024c3088003127600d47b9804f2632013403e8c7b28b23faca25869102060d24909838f0c3a18540d783c907a6141c6c24009829e04fc09e818b026e0004001803518f60a5414581e90f9a3dcc2ae804d001a0e3c12586ff0df22ecc47d81750bf2122c00483d6801b1bac09e83ff18f6000c095828b056e24ec3e68295001a04fc0c580350d2236d409f813d026e00040958a4704ba0ce422280091d0500360008035036e31ec001829503d224ec0198ea70b9e25b479e400b9ace002c7e7803c801700346ac80cf1a92002c0078bad1ac219840188d631ad21b643488c00807b00143f080312052064c0068d5907a2357468f800b001e14242f88d43007a2772018c00d07aa3562017c147260d003668f800d1ace3f943f18f47006200bc005800f1a8602042bc8dd3044a16e401e82290c522a32018cd1f1ace00bc005800f0a1a3f943f388590062358432c865f0caa35a428e803f000a350c7f08dd318ce32042dd817f077500fe7e3800c806300340a080311ac6347c0068d671fca1fa441787e31022194404982c1000600140c9902900d625cc6b4851d0c4a08c431386bd1abe174c2538cd10e8100c668f800d1ace3f943f388590ca2024c1e98d5d028200140188d6903061892018cd1f1ace3f943f18f4b07a6357404193c908ea1faca0a80311a8e176401f4031801a359c005800f0a1a0c94a0a8d4700e234d40f0852700ae1e0a006c1870062012c0068d610016003c68f802f07161f9c42c87ed0eba14346a18d671ef6220c01e9029052a0902025c00d0016003c68f8d49066a4c1c286804b1ac6061c0778259047a35a2025c18700633524005800f001a35843308335260e347c017838b0fd2208422f84cd006100360c3800d09b200c4025400d9a92061c00680ef1ad23f3c68f800b001e143494887ed0eba00bc81491e11a8503be005800f0a1a347c32d88c30fd221840bc8d4701ae0014814827b13d900360c3800b001e143468f827301de0a2c002810120522bec0068c8a82031364005800f07a635740ec8b7281df351c13981871a92347c01780ef1ad20a5400280d300961fb43b9810120521364018c03103b3347c04180e31acd03be68f800b001e143432d91d50d4e21d206bc03901ad038e2bb87e30fce3d2c42c83c1251e11d493140d78516038a025cd1f005e002c007850d1ef9002e2e780d720ea000c0258f4d00160eac3448c890a5e30b41c7400b80963d3406b90750006002c644852f0721002e6b0804b0ca2035c68f9075000a3f746ac901d002a0db41ca8d5b1ace48143f18737030235a433f8d47001603bc69a8071102903be1b68d611a66357c2fb90028097035c68f8fdd1ab2407400a85190f0e40ac2b9856d15b6304c6ad8d3506da14846b0804b1ace48143f187371a660d4c9068d5e81af150c5f782730126352407785b903b235840c08d691a3e359c6a1865d0af207c43c394291ab60db41d08d59005e481406b889f0fc617542eb870f1e8e0ef42ce928a83e307ec0ec80930302146407785b90c9e000c0f841fb83b2350c6b38d1f1ac203bc2dc85190006360439d83a1072a3d346ac8d5b074e092a0ecc0ef0b720eac6448c130a5e3d34049800303b107c67a681d99a3a092a077cd671a3e079c6a185791aaa44fc6ac403f81de357a01ec5090af2078c2ab85470aaa00f41218d590a12150c124403d8b7a16ec2aa85570a12150c2bc8bef03b2176c2ef85e31ad20d3c4468fcf0a3a00143f080d303e207ec6ac80cf007a3f746a483d520620f4401f41fb913e353436541f184e6094c7ee8fe11ab107666a385570a1202042bc81d9019e01c46ac8d35005e)))) (q (q (q (ReplayFast.packedGroup 6 0x120c183428185721e6206ac0d511ee13ec74e416d87a605b213dc2ff00ad09be73d80490015031e1ce80c68087010c022919484c31964944924b08bd0806794872b26320804a224257851e1b62129c3710a6614ec349424f88c6438a113c0450329044e08986a4832b15e4040802700de1a943a58f471086095c11341618aaa003a07cc845072e0de207bc011003207744864073a66202a2019c031006601cc33a8c57195a3d3407c8d2a80e70b9c019c03300621d3c4b684711e7100ce19080310db21264975896d07aa3d34019844d01ee172433a8d3d0582050417080731cf20c2c74d40f78062325c0198f4d0db20c849758d2b01ee3254170817f07a602cc29c828481ef00c434480f8806700c41908c970d561aa4860890f19123d3401940b98382005a018c619006202e430d84070cd620540f540b980621c849b08f4d0c26186447d88f500f201dc2d68595223e194435e80b90642015c05490ed048e1d9c3d5871b248a229c2e08b5521463f2c28491010aee486c42b859081733d34309861911ea01e42d6911f020a280450d9079272628841fc8a0e810718dc26a40318c361b3c01880831e522bca041cf4d0c3600c456c911f13da1ab45788179093a41e2018cf4d223e02e402b80310f921f543e7877b0d5a1abc04180052502411407b90ad062a0b0c58e40f796c62d846808a0081073d3488f80b900ae00c43e487d50f9e20f4356808300f202a485a829126e641ba041cf4d223e1abc01880b90f9e20343e9877b0c3223ac29086ad0d9e1af42dc8915001e0654494892b165e2d8c5b09373140221e46758ee702c203dc1da8577010614242c782b7047e3e0c1f888550016104418741959e9a447c01887c90faa02e402b90ad15960c5205cc6cf1e5100c635686af0d9e3d340188f29017100c635686af0d2e447c12781950061093e5978b61049e3e5c66e8b0681732edc59f916f01723e5a0cac313223e1b3c79480570d5a1abc34b861b05820b840ca807901521c6c99a87dd0faa20f43e4825313da50ec57842538626015c38d84d50e36094c1278b1b093a27d2129c9f928762cf2127c32322de287a0cac6af0c360b848f182c10d9e3ca4356911f0bf6065458e8af3176e2cfc510824f0ffe0a020cac16f05821b3c79486ad0c32447c9988897001e0fec65d838100da002a018c6f70e42065401841f58e421ab425786d6835b06b413740d5835a07d2063c2e901a9022604480c6832311bc17081911d161994218421b88e20d92015c02b04350636130919281fb03f45c188d1168d0136026818d04a60eac1284253875e01320c6c04d075e0134000818d075615ea0c6c04d08e20ebc023404d838e4ad43758046801b0db40268001001a3de20b3c36d0b6a05fa092c0010af501360008199050e01341b681c705c208dc0bf83d30a72000a026c36d14ea0c440e38237009a0c6c16d8bd4809b024c18881c705820ca40268125001d0136195827b15ee07440008f21254a225c3ee87d5089a126424d87650f9215ec0c682c700c2055c0b38bd1009a259c419915b168607f40d0885b15360bd417b85990b0e094c3cf432b8732003a194c31106371564007431185820c4422682370002362c00493f4862308dc88a430f80ee43845aa41c7801200049138fe3089a0a1c24c8245058208dc8978287000208dc9138fe3089a126412282c1038e2f3c033800a86172834007837f00150c1e2e884be85ff00040a84255860e095217cc461291d015e0c9805684db3d342394057974e015c13642ef9d824e72072c0e528990bb62d983f685cb190433642db83fa003a0f7c1ef1c650b4e8308fdd002d0b4625882c6858b2a2c58687dd0fb61d9440688671502040c998844d21da12640309133214619ec01382c507722792162c083093610f49e4428995160a240a489e113b6275c45d90b285130b1453b806b150a0a2485b42c5858a05145358a710146128422142c5a16e437c3ee8a8322ba01f215bc34507ad08d611a8d2a80af072c02b42a58dea19ca001c0031b050a6e00182fe833b000c0ce41178006045a149c0031f4102a600180a8851b000c209427b80061daa13ac0030dd109be001845c84db000c400426780064b42132c0030a59098e00187908497000c23e4249800613a2123c00304cd090e0018d52847b000c1874231800610fa115c0031369089600189a083f7000c9bf41f18006169a0ecc0030e59071e0018f0a836f000c7b74197800626a20c9c003048d0616001938c8307000c97d417f8006102a0bcc003133105d60018986829f000c4bd414b800625f20a4c00312dd051600189808223000c4bf4105800625ca081c0031309040600189ca81df000c4cf40db8006272204ac0031385021600189b680fb000c4c5406b8006263a034c00312e1015e001897480a7000c4dd404f80062622026c0031399012e00189b2807f071c289403d801e0864005403183021a4a004c031006a07ac27b800300fa31ec7b9804d0012110413680eb001a05243c582451ede24ec0a28fa91bae1bc4185840a801300d401881eb09ee3f748e48f73009a000c03e86eb001a05240048c7b01b60e3c37f8935113a2574136803d1dea29246f9403d80623f74001893b0dd600340a48f9080630034375814901b600340a480310f1600c400681450006) (ReplayFast.packedGroup 6 0x42c5068ed504b236a201bc0410be5007e01a814300ea04c403684f704f20eb40dd84f5000e01242118429003e00dc01982e501f212e48394037875a01b42798055012631ac0da82eb04760fb407f403196ce2e840bd8bc0800f04f409b800100ea035c0248035075a01841b6800708724264855853d21ee03146a884f300aa40bc0188037047609044ae826f066e01e43f1800f1c923a1c7448e7f0a8e24e201bc53d006e043a018c0d7027a40bc0008035021e038403a8439018a0eb487b9099026e012401893871f521bb41628497293900c61d68d5100c20db44ae826f066e1f8c408839704e1001e09e807501ae0eb40f483a91452001c094909101d233dc01893a9050903a61fc8075027a0eb400383a901ae07a4514804907ae12641d780e88257059452940e9996636d45b388971781001e03a83a9075a035c1398035027a04dc095800100920db43c5823b270e008c2b481190dde1bb416284b902e2125c1d785e701d2174c0078cb3000e10646c742c580920f5a138ce811cc239f46588e7e833b067422181c51459094e0028f131702391a100c30104e100ee004803a8237072c85883148077046c17381b708de1cac1f7803b06c615ac9fb940b218106de237811f04020de201dc3ef02360ba416081dd007611bc5c4830d0a86054e080807916d249245d1411b88de1cac0ee8b89036e0024877815304a6046c16241b79e5211bc0db90811fbe0f4c04642c580760c340a8901520e9010e021809e851308a40944227844e3a5a0a2c06106da37c46cc826e817b00cc05e83f91a26051453b83f921da00cc54e4145817a0fe4179870f0d7a05144eb82ff07b2275c4f08057058a0a220a2c0bd07f2015c179865105b2437c0a2830707da29aa183d1771076219c79a84a10e1e166c05191031a2a49ac7c9919b012250c216cc0bd07f2015c35e865105e601f453890b705fe1f741ec859b22721adc40682d905110bfe7aa90df07da2a0a17bca3f21be27420b3d37100f1005e00b8166846b005c11a4289802e0a22162c017058901ce00b8072807f005c01f4003802e000a0cec0170339045e00b811685eb005c20f4079802e01e2054c01701510bce00b8a8a84eb005c13a4023802e008a16dc0170e65099600b826484c7005c13142d3802e18a2161c0170e75092e00b824a850b005c1424249802e0922121c01704850afe00b88c8847b005c11e42b7802e1d52149c01721410a3e00b839883f7005c0fd41f1802e07c2143c017076d09f600b914284cf005c524425d802e2fea12bc01715b5061600b8184848b005c45d423f802e14ba118c01726bd084e00b8a58841b005c5b2417f802e05fa103c01715a507ae00b8ab0838f005c5ac4085802e02120e0c017141106f600b8b30835f005c5b6415f802e24ba09ac017126104ce00b8b768253005c6954123a43a1c9c16f85cc824311c40a840f595ee005c03c807715de291418484328173144493940b5806612cc3928a38806f0f94133403185ce1a4200bc3fb002d00be1198120802f173c00480b900621f3400b802f048a1e646488b15006d00be05c83ff016a2ed46a7802f001203d43e6801c816b00bc05c803107fe09741f88e62805f0024094803107fe09141f880b91c3e084c05a8123025200c41ff8473023a02e4017825702a104a609183f10172387c32683070d5a4252091c0b9024600240998031025204d4122821300620ffc05ac3d5016904d609480b9037a02e43269095050e4642094c009025104ce05c81bc82530ffc09485070f9a02e4017801707ae0f2c1e486df03ce07a41038504825302e40de8031048a084c3e6827c81ff08c43bc40b9812600ba05ac473061900be2e78fdd001202d407a8c910ba202e400883f106ce02d456e8129276e235c70f80f51fba002411f8635030600bc15f40b98ba208fc05a83f10172006407f8add276e0a4c70f864d18d604d42e5887a81ff02d407a8fdd0012324205cc1eb09e602d407a83f11fba00241b38c90816b00c40af8009047e0b4a018c245006204cc0e380318b9e02d400483f1276e08fc0188fdd05864182018c5cf047e1ca405a800907e24edc04981e7098643ec648803107fe00cc05a844d01fe173c39480f517122bfc11f84c31ff217ec34b816306722d344858330816b02e41ff8009016a3f7400b82c102fb00cc19c9140816b002405a40b9801202e405ac093016902e62e780ff00123f740058fd906fe003a018c5cf02fa002405c87290b9600c404982b88063173c348872902fa00241f88eff061a0b0457390c11aa200c407f865107fe16e411f800f1ff2366c15b921f19263f3410680910ab500c600485cf093200c40be85cb07e21ca40d793b71dfe005c2b7803101264e92018c0311d2106be2e7817d061a0ffc19c417d819e173c2e583d10e521a447f5856f0a3605f40d740ff8f9a03fa099c133030d03fe01980ff05ce00242e780ff07e20ffc00b93b70596324415440ff80120a3c2e783ff01fe07047a942c3992203d207fc28f0b9e324407f428f87e22b742e7846922f603fc00493068383113434881c1051e005a07fc2c100660ffc53480ff14f50ae62b782f300664e9215bc9fd112e2852044c0890ef100de73d85b91c9236cc01b8e86813f027c0614133838e04ca152c2a504710a3e7228150850f)) (q (ReplayFast.packedGroup 6 0x64c26b883b1e6a030c04d82f1068e1fe45a3410b8b2a49140e385b503d5041606282f102fd03e601980f1818a2d8c5b3829100f229b42aa80f101f228040858b6909420412085c07914da1554078810b089a11445af811f07da2d540518d151f5e12641a384368217073447780fe81f31554000819916d203e4082cd1501ff0fb45aa40f98932126c1638b6081eb094409240f1851e0222074c0c516c5034e00482ca818b29b406280d300ce0a42069c3f9168d0316004800a8177155c5a340b5a46e06f2058c6051785027e00781ff1c3502660d6873c811b4cc45004089a852003a03fc74302fd01d677a807480f701e45b380db08aa2e8203ac115007501b67b48be31d3a083a028c3c302fd01068bb883710e63ecc41a87c909421a7c3bb91ad207a3fa4278803b80820fe4020803b15b2081457b823707de092a01dc05100f601b40bc803b00ea1e1203dc03b148101b6179803b82f2072c020803b208e0b24036871d07de01b4020819102f22b3457e8ace80db01040c88206807701b401d807500f205e4020871d0efa155c3ec8ae10f7a20240308217036e064457291a3159901d61f78040807701041f781790626098c033804100da072c011803b0e260c5a036d42904ce003a028c3f9008305e4020812900f201b47a68af700a24e1c16f8ad10f422912028c05115f101b6020807680a3010403b80eb00da01e42ce8af3039a1c6c4e892db00a227ac3d4886b111e170c10b803e80db2bcc0e680790e3602648bb405195e620f48bb89ec808308ec56c804100a2126403a89ed006601b203acaf321be127457c81f515e1010656c805115e6073457b804100f22bcc24c871b0db217ec0d88a448083014424c804100db0b1c202404195ee01e456c805115e6073438d806d0aaa411c20481b110b644443638041171101b657982f714950146579823b20f22b62024c063013d01061f68aec806f1a7c0ad8305006e0a8c14f81a725d900de34f830506e600dc3e8829d235900fe003800a806f071403f40359e9a50a2004c007001100c61f3930c804712cc011402d8526003a011c725049e3a3c275819b07de0fe43d981df006602d400481291b5e32440558184803f167446c40078046007c003839b005a09cc14a8df1028a034c730401f800e14741cd8023005a007c08e90db22260f4c0ea401f800e060401683ad006a0e6c14a8c4300ea06a4018878b270e076c3628535011a00fc003802d052a0eb41cd81a9069a007c328851d07a605cc01b807b144100fe0188007005a0e6c0ed8295075a06a401a8c4300ea1b1404685350f160d3400f8651007e0f4c04a807b020900fe003802d07360eb41a680310f1608ec9c381db006a01d414a8c430d8a06a429a808d07da060400f86510a3a01841e98173052e00de3308051143900c600f865100c2084c0ec83f9161200dc1f68030806f1c5418c866121d100c6328812a805b4724003402399ae001a00fc00719ae001c01a801f07361e2c1d68fcf188601d41a6938703b63d3436280230bea0af2011c02d000e3f3c1d6839b035200d4621801f00ea076c362808d076a3d34546834d047604646eb81810f16147401184fd0bd607cc13a8e2d042a0142016c01f000e0e6c0ed8fcf075a06a401a8c4300ea1b140469387069a0f2ca4e4023800e0e6c00f8f4d270e508200fc007006a1fbc28e839b003e411436f90db053218841e99122803f007c6da80071f9e0eb41cd80491c9608a484580bd00920db403c800f000a15340118db91d763994728802d251645445fb4023866e2ff43f18e471b524aec738401f875a001c01a839b1f9e310c3f78db502520bb41424007800e0eb400f81bb00f201841d78cb301b60fe41f68bc11742028c221849903a5007e1d688ce800f01b427b8093006a1ec400383ad0286007c01182d3065a43041df945f02d603c2011c01f075a06ec01a87b10562024c0038061006200dc11d802309ca01dc4fb800f00f2155406d8b21144a07148734037875a06ec03c81290452003c01b855516ce2f2451290df07f22f0201bc07911c62a3453689dd13ee1c542a28303007e3bbc76d8dc71cb21f542dd80bb0f3d00c60a1807500da13dc04980350f620b0403c8061198600c401b86f30136003c020855514da13e4081404181b6046c5b34037806204a401a92eb0db21af400f806d09e6024c1608079000e01241b680f100aa0e5c1e983eb006e0b5c522855503f500de50680051e26394c4724031803e0eb44b68fe725d61af40498007009208ec011831f02461b5434b836d01ea042c1298a0c803f050c098807500da13dc2798093006a273c13c8055003e0104018896d25d63e5444a4031808200d40a18075026201b427b827901360bf41d681bb0126001c03080310476008c27289f7032e00dc24c83f900ee01e43d5819d0f422c7201bc23b006a050c03a813100da13dc13c81b5009202241eb4031808201b42798035028601d409884f704f2015404989cf05fa0eb40dd80490f620ac4160800706da000c0588005001e3c4c377803121c600da018c07900c212641fc832f048e1554018404180da00d40a18075026213dc13c809b0126273c02482b1058201e4003806106da0ba40028f13008212641fc80a90886091a020c0331e5200de01b8ebd1b8e09647744037806e) (ReplayFast.packedGroup 6 0x1265448bc1163a02c40f7402b80f22f0ca028100803701fc02a813f00421134000814108da006c01c80d703d2041c238806700164d5c0f680d50cf2012425c8171090a0174743800f1b6639247308e7f1cfa0f54284808103c603740158e7a810f059c0074049893241c4024805719c20a1c3ec878f02ce0872033c01b00fe04fc01e401b80aa11c42338021021a05042368001089a03cc06b81e9151a0afc24c83ed07a60a6400d903720e201240b4806719c209ac4824067857e2c240dc401b893212e435c806704762a3c54482f3034620f4043814f0222089434f801a810f068c41a82f3146a073404389d300822932043c63306fa298a03fc3ab00a9019611f8c9d0471015600080650252008426c805500c200cc25c817f01660f0c6d285f50c0600e426d406780920bcc14d871d2036278425e8a6480cb136402a8061018e09b202ac055006a3d345c3806380f2003c2aa8a7880ab13642268129009201e438e8499004211340798001185219e40ab8aff20361e043cb402180aa1364032806300023d9401080670a6e14fc299807f07d2086a03fc47306be05fa032c3930041018e09d80010e79015602a802100ca00841c9802108b6118c808405580420e349f284f300aa116c3c44055804209241f48062804300ec2268001028204ec09f805506da11b4238807f004241d406b8fcf205e35441f68099045208ec0428a5b233a002c4438749013d0216024818f222901fe1cf805581b201fc010c13b028200047b2803901ae1cf4617823300aa0084830407f827e01fc83a8c9080ff035c83a807f028204fc8178129270e3d346eb80691cb901fe83a813f028208ec817803900fe0bec89481b501c23a9203fc7ad00d32d2c007406787d23bca032c39300fd018e000813b0e7d01460bf894f037e018c105853909f613f43cc84f300a20f1c809844a80c7049c0b880ca80c301840fe807880c30db4044404d80a6012c0c380f5009a113400792a517822a242aa807880a7012c0c7803b0582034a025ca6d01d2012422680f9048a0a440e6804b00f22da48d3883b1e6a014c5008061168e113c57e800d000207445af8b550352025c29a4061940207341f68b551f260184023405381d20a4407880f9009607345b491a7106a208c987840d00a650f45af405381d20a4402480f9009601e40e68b69234e20d4411930f100e113c2178b471f9603fa025c07900960b445b0404b81f22da4074829101f2091402480f1018a29b4025883b10ce3cd441a880710721fdc0e69101089a2d845008053168e113c03380690aae2bf49958b5f011e2d5442283c3068e0e1419a8fe507ae1f8c0718f47251602dc72d405389422d840e683ed16aa3e4c8518fcb1a2a01841da8087068e150c7c0936721722cba025d1771401012607c8b6900a62d840258a01018a012c02b80e9048a29b40298a0509a60a4441a8823261e03c4206943d041a42f425c883b10ce3cd45af840f0092019c5a38471016e045478c4049925201247c98c7516aa02441f6827726562d1a025c29100f2012c07480f100ca026c056806280cb0bbc030806388e2011a025cb47018a05dc02980e914da012c13e822b273a155c033883910760bbc3fb8f3510ce02741c4806906764caa025cb4702ee014c074824514da133c41c883b0fee3cd44338065035e2dbc025855700c6019c03482ef07120274645406581d201940e6829080cb03a412284cf10763cd45a3817714da0194148806980ce02fa032c0e9048a133c41d8f3510721fdc5368065010a04cc033869d1f26030c0e3809b033e028404e847f03d60ed42da83eb068e0e1c1c1855119150196074824514da0a442ab933f0b2e166c267883b10ce109c41c87f700ce0bbc1c4819f013a11fc886868510d1018e2a685870b7d014e0748a6d0176014c14882d100ce0734122807909ae440441b8fb3106a1f245c489231242018c03289fd00d248dc5954069894222dc81e8f81235a06cc25d405380a6028c08280688127024c01d40a381d2014c05a810503820be4051810e80a702d4074810b0266014c17c80a307da2d72085c0e9016a0a44250824522f2067c85440b581d2091408280bb0522009c23a83ed016a070408589fe816b03a408c815f026a02d40994119820a0a4404783ed0176031402b802708ea03a41228a6d02322d742cd881721d6423c2bb89410a9a3cea08cc3ed01d20914062805709ae20ec433883710e63ecc05d8a6d0522018c078847100c2128408a908f084e34542cc8925124e058c08d85971e62046401d411ba46e4f9c6ec8b2c823305643008fd2822b03c4238806114da150c10c8e8105ce0b8408a8799228d04567ee83b2821707342cd881721d610f44a04105845a03c205dc0e90176042c08282d1048a43a4087c3ed13fd041609480e9048a042c87481cd017629b426b883b1e6a030c04d82d113fa07044ff91890b6a0d1c082410b81760b4403440bb852203a412290e9018a064c53684d710763cd406180a1017604cc5ae8ab307860fb436d8b89068e155c3fc40bb81d202ec12290e901fd02ee062819301d2091426b883b1e6a030c0508a6d10721fdc08580bb168e155c1c181eb068e099205dca6d064a02ec074815f016b51d405a410b81d2128412280c50326135c41d8f3501860284874810b02fe))) (q (q (ReplayFast.packedGroup 6 0xba4001803100e2024c06783b3063e0c7413990cd05be06940a684791e1a0abc11d804100ae1a542b78f570ccd015e02f800b042e3864719400380e204a40678003076601cc7e78fc7007213cc02b83bf00fa306202bc07301e6033c1d98071000604a4025809304e60b04175812d00ad01ce025803109320b040678897076601c40498273010e01ca044d147116a3f62043c0030252433414284ff0b660efc7b687ef0a3a00441ad836a80e704a4025809304e60bac2d090cd1fc6047414286bb00f61bc437c824d01921b5404385ee8063024c1398031063a01cc040c23b010101ce0498031063e0c7403880cf1f1a09cc16f82e9034a11e47868523147209cc34a805f17b22874630858d2052059c10b8d3e806300c40948071012604b406780031f9e3f1c01c83b309e601cc1df824300fb03947df407381e604a4025827305820bac02bc07d009e09343db4031825201c40498273219a13fc03980570cfa033c14287ef0a3a0ecc37c80110b8a00c203dc3010df20a1202bc5fb012609cc2d086250582012c02b82870fb21ee41399123112a093413f4073a19a01c404986d900e60efc142407384e60b042d080cf00060ecc1a3807909ce058403d4071812609cc03980710112051c139823502523acc119846d055a0ad41598203037e023404d80330131026e1398021019e2834094846d00ae0b042268499009633841b682870fba1f4c04c86bd206e3ab4789809b076a121c896409b9ca6227a04cc2f509721224152408d8cce485a038c0cf00e2024c13983b302120232038c0cf07661e647cc80cf07664ab4114904d19463ef4038809304e601cc24c836d0582012c44b8099013619f415c409b80be025c0054099819e024c13985a1001e002c04b866705b61a5204bc00500523c4c5068bd9071609843f18dc725763962039c073012609cc044c2df0c0d01ce044844d009611b403982c1012311b4025844d011f01bc88a4089819e0ecc3cc8f99019e0ecc3cc82e1019e0ecc82681090a7e01c404982730112023601c81390a79022606783b304e616840448273226217ac650882881131b6402f807909ce3b542aa8cda81074134140407d8d7602bc46b406f80f2015c14388dd240d01ae48e866707a62a64323406380c62a32033c25700320972027c3152486045a022c12900c202aa021c23b00ed0106094803781d60fe41b6807705e6023401b871b00ce01040a489e5117e22f44e981cd1e9a2a3402189d51a26020a021c633039a1674050871b06121a7c1be8447077a0fcc1b9875f0f4e152c2a287d129220224061404187f20234033803700ee3d340e482f30e3616740758309151a013c075804303920bcc2ce836d014201ac25091770082521c7ed87ab106a1614048804500de3edc3a58fed045d01ae17980a103c2072438d859d06da0c244798a5d0c6607e40fb806b106a20ec7db87c9069e3cd4433822f084e524406191c10a960652035c2f31a2641ba021c1c905e616741b6806b0142223c3d287a91f6e1ef441e876510c64e748bb949101862594330865511e623c452e808f01220aac021811280d70bcc38d859d0612013e035828d029618cc04b883506fa0d3c088869d246e013a033c2f3006e1c6c03b859d01d6076c18482df00ce3d340d58fa9151a1bbc52781ed255a4be403e81c9013201ac146811102ea034434f863106e90266179859d111e1ea441e91770aea2a5203ec2f30b3a01f2033c2df00cd01f60a489df111e429c2ba403780ee2a7401b82df00ce047416f82f30e1e01f405080eb13c216740ed830903563ea453286ef01da0aec0f6824d1d2e455c8d6403780fa0bcc54e80eb13c21c3c0e280a10b3a076c52b803705c6026c54b923714ca38dc0ad809881370bcc387807d038a02842ce869d02ba02662328007267a2a4201bca5700fa0bcc54e80eb13c202842ce803b006e3d3454680990d3a2a5c9f8816d20fd026631982f3153a1c3c2ce8309069e22346898ff2806f00ec52b82f3153a1c3c03e81c514ca38dc842803722ca031c548408d87f22a240468102812f3f44179408da70e0b7c1608033151a1af4179807701421d9c04b808d064e43841f688de812f0bcc0f081e511aa3a5c3df82a6811b0bcc838938705be0fe401982bf151a1c9c03b859d0132023404b948681330bcc0e680a100662a342ce80c11fb61d9424c8a550ec61a5c12a408d80661c9c1b6808d012f126451c408d8142167483792450f5620d428485451f6e1f24044c2271fa9020606780991d521cf203fc18100ea0ec480b820080cf019c004842080cf00847cc80a501d610aa00cc07f1b920ebc1d5821f0ac6164c03390750ea2006416e906c80cf3d341d783ab0ac601fc3fe827b025202f40f68067009600cc10f854320ea00e41f684db01021c4c58687d90f1e087416489f521be02a2040c54302a60b24591407f83020eac67b8f4d075e420414240678002087a02ec25f00c1014e0c086bd00a63d34094804b00ba139c37580cc80bb349c167803b01a602a486f8d27059e00ec16486bd13ea190c3e3808d21da1134283894521e2205448140538302349c02e804b00a60a8486f89dd05aa289202ec1811a4e076c7d486ef0586227402e8a8917820b3458e405d8302349c03c8543047603ac03b81f1003e040c07782cd01b5) (ReplayFast.packedGroup 5 0x13412d800f008e13f402c8fdf200e113400d848f076a0fb43f8804f00b61284037403f8012001c00181db008600dc9a59017008e00f4984803e800f001c23880050d223f3c003800500120482032cc0b20d900de114803680a308a4028404580ca01da010c273004100ee022803a80e301dc66a803a8027004c03b406d9b5e01da035c2731471017e13982ae80bb09cc0aa405b845207c202bc27320e9013e114912a809b343401d40478452195a020c229030500c6838803a805f08e403b402d851600ea014c1070075009e0f3803a8047043401d401784e609a2007c229041100366d980271b6639240078e871cf64a2c284920a800f001c00b800d0075005e0028017075a001c0f4812919aa008c09780d70cf236d44a48a2901164052011c005002e0eb40948cd503d2001c01184ff031a36d2011c017075a001480b812919aa079c0f480071b6a047436f8203031201d4011806c802f005c00483b3000a3f7c0a88815000e003401d828b020e0d64041805b1b69005e002800902a2001c7ee828b0a3e0f445148db4800f001400381870122001400380171b66003c74381c31cf5005e00b8fdc804701ac0ea4017800a001c00b802308da11340258187011d008e0f38005000e05447ef83b3020e3f3c1458359010600a200bc39f000a001c00b818703d23f3c1fc802280534d5c1204023800e3f7c1ea83d10db212441114017800a001c371400d831e012a002c009000a0ba4001802c800b001400182c1001a08dc03c8029008d0016001809304e60014010812d0272005c02e830d0072075a00bc0050006024c160802302fa001409c809304e610e40798003002e3f3c01c80d70e7a04a4175896d005d008e03c8273004203cc16080231712003c00b82e10e560fbc0258401009e1f643ea87b90506105411e401784e60b049d882830f72012c3ec804e800b000c3e680050062018416982e1002e11a46d78c90802f43341868017008100c6030846f260d001600182c1000a05f40164029889a03f2002c09300061f3413982c1099a008c0ee8b89001e002c0028029009604a414982290ca20b84794846f09323f8c866814d0062025c17d85fb281608447af808914c101063cc82848007002400180eb0082000c238846d009901060dd800380be0c7c001809304e611c4020851d04760fb415b404180be0104067807100ad01be03c802b0aaa2f22020c23b0081017e049800308e211b4025844d058201bc042403181ce2f2a001c003063a00c404982730101015e6a8836d0126002c007921f1e1e366c7ec8217004e301427781e30af20c9405c8e330fc6151c8bf40318006)) (q (ReplayFast.packedGroup 4 0x1084016804c802300f453c4005801e009c0048003030e00047a68033051201c4022803d000a0aa2007c001001201847a682890f9a000c0388045000f4c1c648846900d900160ee846f0e562434a2580f70eb2004a001c009000a000401a8289044250d48668044800300041d7800f0006015c0004003800e010c00080030f16003c9c380230756076c99e80190a860da41e980530b1a00aa007c0030002019c00380030002076c2108fa90dda01fa003c001075e000400180190586001c02b8231051230b401740078006000400c82c304620a141448070800700041d780031e9a00041d580010006024ca0b802506da05bca1a8dc904620c7c18e804307da010402f8a0d17b2029c288833d0fce21641fc82c30a860b7c07581a5143a025403c859d000e1af4035928f09324914027400780f202542c6801f0091000e00083af000250d40008093282e009400a8011000e029c0b786890ca2012c1608dc90a860db417090cd1fc60194142807b0b2a005c5ec8a0d0a220cf43f4882108be073c001400780020eac86682c304620a12001c1a100f1000601f80010012001c7a68003001e00fc00381db0042420406f8fdf181600e402e83590765003e0038003008600dc03480070006076c7d486ed0dde010c01b933d007e00c43c5802d1bae) (q (ReplayFast.packedGroup 3 0x18347e780551a4d002e000800700c250a40048003000a002c14487cd0019001e0048003000a002c0008f4d0512001c00880710f9a011400640079e9a0a2400480030002004c605800f000d004e7a68289000a0024001800100e21f34022801d00da11a469d401198160024005804b05120c0c6d98e871c92003473d854300ae03ec6f840058012000c0008187000a302c007801300c20042009c0331e9a012c14482cf000e0aa40c88f1a801f14640c0825d193a505c02b853100ea005462f40058012000c0c38001004e003c002942900764e1c3c5818b0086076c7d486ef00c6004c306826d005204bc02840138012) (ReplayFast.packedGroup 0 0x3806100020024001800500164e1c3c5818b1712)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29612 : (runProg 6 (evenMask 217) (s29612,get4 s29612 0) p29612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R (R Z5141 u42 42) u106 106),Z941,Z941⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6016,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2972,(R (R Z7125 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1311 u30 30),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2326,(R (R Z6406 u30 30) u94 94),Z2326,Z2326⟩,⟨Z3112,(R (R Z7638 u30 30) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4344 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5588,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2534 113),(R Z6668 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7762,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4773 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1838,(R (R Z5769 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2743 113),Z6860,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5174 u42 42) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2128,(R Z6084 u70 70),Z2128,Z2128⟩,⟨(R Z3012 u106 106),Z7340,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1350,Z5420,Z1350,Z1350⟩,⟨Z2364,Z6490,Z2364,Z2364⟩,⟨(R u63 Z3137 63),Z7675,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4513,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1655 u94 94),(R (R Z5636 u42 42) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,(R Z6721 u70 70),Z2594,Z2594⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z735 15),Z4832,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1856 104),(R (R Z5821 u42 42) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2823 63),(R (R (R Z6921 u30 30) u70 70) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1218 88),(R Z5225 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,Z6139,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z7387,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4124 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5490 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6527 u30 30) u94 94) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3185,(R (R Z7699 u30 30) u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z607 76),Z4636,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u102 Z1750 102),(R (R Z5690 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2645,(R Z6781 u85 85),Z2645,Z2645⟩,Z3324⟩,⟨⟨(R u79 Z754 79),Z4866,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R (R Z5848 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6988 u30 30) u70 70) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1265,(R Z5248 u84 84),Z1265,Z1265⟩,⟨Z2274,Z6272,Z2274,Z2274⟩,⟨Z3091,(R (R Z7567 u30 30) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),(R Z4224 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1430 76),Z5543,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),Z6588,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7725 u30 30) u94 94) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4684,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,(R (R Z5733 u42 42) u106 106),Z1809,Z1809⟩,⟨Z2678,(R (R Z6834 u30 30) u94 94),Z2678,Z2678⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z5930,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5145,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2076 104),(R Z6032 u70 70),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2986 u42 42),(R Z7143 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1318,Z1318⟩,⟨Z2331,Z6432,Z2331,Z2331⟩,⟨Z3117,(R (R Z7642 u30 30) u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z496 76),Z4392,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5604,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6683 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z7768 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,(R Z4779 u84 84),Z710,Z710⟩,⟨(R Z1844 u40 40),(R (R Z5773 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2774 u38 38),Z6875,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5181,Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z6100 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z7344 u30 30) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3992,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨(R u102 Z2376 102),(R (R Z6496 u30 30) u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3151 127),(R Z7685 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4525 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5649,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6730 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z4842 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,Z5829,Z1860,Z1860⟩,⟨(R u127 Z2837 127),(R (R (R Z6960 u30 30) u70 70) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1228 88),(R Z5232 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2240,Z6152,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R (R (R Z7423 u30 30) u85 85) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4152,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1399,Z5504,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6534,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3199 u30 30),(R (R Z7704 u30 30) u94 94),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4656 u42 42) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨Z2656,(R (R Z6818 u30 30) u94 94),Z2656,Z2656⟩,Z3328⟩,⟨⟨(R u15 Z762 15),(R (R Z4887 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R Z5852 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u88 Z2892 88),(R Z6992 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1282 u81 81),(R Z5258 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u76 Z2278 76),(R Z6288 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3095,(R (R Z7580 u30 30) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),(R Z4236 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1439 76),Z5548,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R (R Z7729 u30 30) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,(R (R Z5737 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2690,(R (R Z6838 u30 30) u94 94),Z2690,Z2690⟩,Z3412⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z5095 u42 42) u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2010 104),Z5960,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),(R (R Z7096 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z5151,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2099,(R (R (R Z6059 u30 30) u70 70) u94 94),Z2099,Z2099⟩,⟨(R Z2991 u42 42),Z7167,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨(R u82 Z1328 82),(R Z5299 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2343,(R (R Z6452 u30 30) u94 94),Z2343,Z2343⟩,⟨Z3121,Z7649,Z3121,Z3121⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5610 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6695 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7791,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4800,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1848,Z5783,Z1848,Z1848⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6881 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z5192,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2192,Z6124,Z2192,Z2192⟩,⟨(R u63 Z3024 63),(R (R (R Z7351 u30 30) u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4020,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z5461,Z1371,Z1371⟩,⟨(R u102 Z2383 102),(R (R Z6504 u30 30) u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),(R (R Z7689 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4543,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6764 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z746 79),Z4853,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1864,(R (R Z5840 u42 42) u106 106),Z1864,Z1864⟩,⟨(R u127 Z2849 127),(R (R Z6969 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R Z5237 u84 84),Z1238,Z1238⟩,⟨Z2248,(R Z6163 u118 118),Z2248,Z2248⟩,⟨Z3071,(R (R (R Z7434 u30 30) u85 85) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),Z4176,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1407,(R (R Z5514 u42 42) u106 106),Z1407,Z1407⟩,⟨(R Z2476 u40 40),Z6556,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3215,(R (R Z7709 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4661 u42 42) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨Z2663,Z6825,Z2663,Z2663⟩,Z3357⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5059 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5866,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7004 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3596⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3843,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1287 u81 81),(R Z5264 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u76 Z2288 76),(R (R (R Z6308 u30 30) u85 85) u94 94),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3100,(R (R (R Z7586 u30 30) u94 94) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z455,(R Z4249 u84 84),Z455,Z455⟩,⟨Z1465,(R (R Z5567 u42 42) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z7733,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4757,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,Z5747,Z1821,Z1821⟩,⟨(R Z2697 u84 84),Z6845,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3418⟩,⟨⟨Z924,Z5116,Z924,Z924⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5986 u30 30) u94 94),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7107 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5156,Z990,Z990⟩,⟨(R Z2108 u42 42),(R Z6068 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3002,(R (R Z7321 u30 30) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3881,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1341,(R Z5307 u84 84),Z1341,Z1341⟩,⟨Z2348,Z6476,Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z7656,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4476,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1629 u30 30),Z5630,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6712 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3271 63),Z7843,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4819 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1852,(R (R Z5817 u42 42) u106 106),Z1852,Z1852⟩,⟨(R u63 Z2811 63),(R Z6896 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3521⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3760,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1181 u85 85),(R Z5218 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2205,(R (R Z6128 u30 30) u94 94),Z2205,Z2205⟩,⟨(R u63 Z3036 63),Z7359,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z354,Z4036,Z354,Z354⟩,⟨Z1389,(R (R Z5481 u42 42) u106 106),Z1389,Z1389⟩,⟨(R Z2397 u106 106),(R (R Z6522 u30 30) u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7694 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4576,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5669,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6770,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3319⟩,⟨⟨(R u79 Z750 79),Z4857,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,(R (R Z5844 u42 42) u106 106),Z1887,Z1887⟩,⟨Z2859,(R (R (R Z6982 u30 30) u70 70) u94 94),Z2859,Z2859⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z5244 u84 84),Z1259,Z1259⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6250 u30 30) u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3085,(R (R (R Z7443 u30 30) u85 85) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),(R Z4212 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1421,(R (R Z5535 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u104 Z2491 104),Z6572,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7721 u30 30) u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4668 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1798,Z5729,Z1798,Z1798⟩,⟨Z2667,(R (R Z6829 u30 30) u94 94),Z2667,Z2667⟩,Z3376⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5063 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z7028 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3854,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1298,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1298,Z1298⟩,⟨Z2303,(R Z6335 u85 85),Z2303,Z2303⟩,⟨Z3108,(R Z7625 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z480 u12 12),Z4332,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1492,(R (R Z5571 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6656,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z7739 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,Z4766,Z676,Z676⟩,⟨Z1828,(R (R Z5761 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2707 49),Z6852,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3455⟩,⟨⟨Z935,(R (R Z5131 u42 42) u106 106),Z935,Z935⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5994,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2961,(R (R Z7120 u30 30) u94 94),Z2961,Z2961⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z5142,Z960,Z960⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6023 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2976,(R (R (R Z7126 u30 30) u94 94) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5288 u84 84),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2327,(R (R Z6407 u30 30) u94 94),Z2327,Z2327⟩,⟨Z3113,(R (R Z7639 u30 30) u94 94),Z3113,Z3113⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4356,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5598,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6672,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z7763,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4774 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1840 u40 40),(R (R Z5770 u42 42) u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6869,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3463⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3733,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1038,(R (R Z5175 u42 42) u106 106),Z1038,Z1038⟩,⟨(R Z2130 u106 106),(R Z6087 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3013,(R Z7341 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3946 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1351,(R (R Z5424 u42 42) u106 106),Z1351,Z1351⟩,⟨(R (R Z2369 u38 38) u42 42),Z6492,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3139 63),Z7677,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4515,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,(R (R Z5637 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z6722 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z737 15),Z4834,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1857 104),(R (R Z5822 u42 42) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2824 63),(R Z6923 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5227 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2236,Z6140,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z7389,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4132,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5491 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,(R (R Z7700 u30 30) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u76 Z608 76),Z4640,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u102 Z1751 102),Z5700,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2647,(R (R (R Z6782 u30 30) u85 85) u94 94),Z2647,Z2647⟩,Z3325⟩,⟨⟨(R u79 Z757 79),(R (R Z4883 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R (R Z5849 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6989 u30 30) u70 70) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3581⟩⟩,⟨⟨⟨Z147,Z3826,Z147,Z147⟩,⟨Z1267,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1267,Z1267⟩,⟨(R u76 Z2275 76),Z6276,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3092,Z7575,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4227 u42 42) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1432 76),(R (R Z5544 u42 42) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2510 49),(R Z6595 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),(R (R Z7726 u30 30) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,(R (R Z5734 u42 42) u106 106),Z1812,Z1812⟩,⟨Z2681,(R (R Z6835 u30 30) u94 94),Z2681,Z2681⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5954 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),(R (R Z7057 u30 30) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5146,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2081 104),(R Z6040 u70 70),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2988 u42 42),Z7144,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3871,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1322 82),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2339,(R Z6444 u118 118),Z2339,Z2339⟩,⟨Z3118,Z7643,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4396 u42 42) u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5605,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6684 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7787,Z3264,Z3264⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4780 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u104 Z1845 104),Z5774,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2775 u22 22),(R Z6876 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨Z2135,Z6107,Z2135,Z2135⟩,⟨(R Z3017 u106 106),(R (R Z7348 u30 30) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4000,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R (R Z5447 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2377,(R (R Z6498 u30 30) u94 94),Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z7686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4527 u42 42) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5653,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6736,(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z743 79),Z4849,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1861 104),Z5834,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2841 127),(R Z6961 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5234 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,Z6155,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7429 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4160,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1401,Z5510,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3200 u30 30),(R (R Z7706 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4657 u42 42) u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1783,Z5712,Z1783,Z1783⟩,⟨Z2658,Z6819,Z2658,Z2658⟩,Z3351⟩,⟨⟨(R u15 Z766 15),(R (R Z4888 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),Z5855,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6996 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3591⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3831,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1283 u81 81),(R Z5260 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2285,Z6292,Z2285,Z2285⟩,⟨Z3096,(R (R Z7583 u30 30) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R Z4240 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1442 u84 84),(R (R Z5559 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7730 u30 30) u94 94) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z5742,Z1817,Z1817⟩,⟨Z2694,Z6839,Z2694,Z2694⟩,Z3413⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5105,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z7097,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,Z5152,Z978,Z978⟩,⟨(R Z2104 u42 42),(R (R (R Z6060 u30 30) u70 70) u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2992,(R Z7295 u85 85),Z2992,Z2992⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3876,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u82 Z1329 82),(R Z5301 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨Z3122,(R Z7650 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4444 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6696 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7793,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4802,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1849 104),Z5784,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6882,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),(R Z5211 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2193,(R (R Z6125 u30 30) u94 94),Z2193,Z2193⟩,⟨(R u63 Z3025 63),(R (R Z7352 u30 30) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4024 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨(R u102 Z2388 102),(R (R Z6512 u30 30) u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3163 127),(R (R Z7691 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4560,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5664,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6767,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3316⟩,⟨⟨(R u79 Z747 79),Z4854,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1868,(R (R Z5841 u42 42) u106 106),Z1868,Z1868⟩,⟨(R u127 Z2850 127),(R (R (R Z6971 u30 30) u70 70) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,(R Z5239 u84 84),Z1242,Z1242⟩,⟨Z2250,Z6168,Z2250,Z2250⟩,⟨Z3074,(R (R (R Z7436 u30 30) u85 85) u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z414 1),(R Z4196 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,Z5518,Z1409,Z1409⟩,⟨Z2477,(R Z6563 u118 118),Z2477,Z2477⟩,⟨(R Z3224 u118 118),(R (R Z7711 u30 30) u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4663 u42 42) u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨Z2664,Z6826,Z2664,Z2664⟩,Z3359⟩,⟨⟨(R u79 Z786 79),(R Z5060 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5868,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2912,(R Z7006 u70 70),Z2912,Z2912⟩,Z3613⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3847,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1288,(R Z5265 u84 84),Z1288,Z1288⟩,⟨(R Z2289 u106 106),(R Z6312 u85 85),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3101,(R (R Z7587 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4251 u84 84),Z459,Z459⟩,⟨(R Z1468 u30 30),(R (R Z5568 u42 42) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6623 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z7736,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4761 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z5748,Z1822,Z1822⟩,⟨(R Z2698 u84 84),(R Z6846 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3420⟩,⟨⟨Z925,Z5117,Z925,Z925⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5988 u30 30) u94 94),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2955 113),Z7115,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5165 u42 42) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2121,(R Z6071 u70 70),Z2121,Z2121⟩,⟨Z3004,(R (R Z7332 u30 30) u94 94),Z3004,Z3004⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1343,(R Z5308 u84 84),Z1343,Z1343⟩,⟨Z2351,Z6479,Z2351,Z2351⟩,⟨(R u63 Z3126 63),Z7657,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4488 u42 42) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5633 u42 42) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6715 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),(R Z7846 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4820,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1853,(R (R Z5818 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u63 Z2814 63),(R Z6898 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5221 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,Z6132,Z2214,Z2214⟩,⟨(R u63 Z3037 63),Z7361,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,Z4040,Z364,Z364⟩,⟨Z1390,Z5484,Z1390,Z1390⟩,⟨Z2401,(R (R Z6524 u30 30) u94 94),Z2401,Z2401⟩,⟨Z3175,(R (R (R Z7695 u30 30) u94 94) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z604 76),Z4580,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1735 u38 38),Z5670,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2634 113),Z6774,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3320⟩,⟨⟨(R u79 Z751 79),Z4858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R (R Z5845 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,(R (R (R Z6983 u30 30) u70 70) u94 94),Z2860,Z2860⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,(R Z5245 u84 84),Z1260,Z1260⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z6252 u30 30) u94 94),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3086,(R Z7465 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z4215 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1423 76),Z5536,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u104 Z2497 104),Z6580,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7722 u30 30) u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4672 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,⟨Z2668,(R (R Z6830 u30 30) u94 94),Z2668,Z2668⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5065 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1989,Z5872,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R (R Z7029 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3858,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1304,(R Z5273 u84 84),Z1304,Z1304⟩,⟨Z2316,(R Z6336 u85 85),Z2316,Z2316⟩,⟨Z3109,(R (R Z7633 u30 30) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4340,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5573,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2530 113),Z6659,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z7759,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z680,(R Z4769 u84 84),Z680,Z680⟩,⟨Z1832,Z5763,Z1832,Z1832⟩,⟨(R u49 Z2717 49),Z6853,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3456⟩,⟨⟨Z937,Z5136,Z937,Z937⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5996,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2965,(R (R Z7122 u30 30) u94 94),Z2965,Z2965⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z5143,Z961,Z961⟩,⟨(R u104 Z2073 104),(R Z6024 u118 118),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2978,(R (R Z7127 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z211 1),Z3864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1316 82),(R Z5291 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2328,(R (R Z6408 u30 30) u94 94),Z2328,Z2328⟩,⟨Z3114,(R (R Z7640 u30 30) u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z486 76),Z4360,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5600,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6675,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3260 127),(R Z7766 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1841 u40 40),(R (R Z5771 u42 42) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2755,Z6871,Z2755,Z2755⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z5176 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),(R Z6091 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3014 u106 106),Z7342,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z5427,Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6494 u30 30) u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z7679,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4521,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5643,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6728 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z739 15),Z4836,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1858,Z5824,Z1858,Z1858⟩,⟨(R u63 Z2826 63),(R Z6929 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z7392,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4140,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1396,(R (R Z5492 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6531 u30 30) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3191,(R (R Z7701 u30 30) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u76 Z609 76),Z4648,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1762 u106 106),Z5709,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,(R Z6790 u85 85),Z2652,Z2652⟩,Z3326⟩,⟨⟨(R u15 Z760 15),(R (R Z4885 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),(R (R Z5850 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z6990 u30 30) u70 70) u94 94) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3586⟩⟩,⟨⟨⟨Z153,Z3828,Z153,Z153⟩,⟨Z1268,(R Z5254 u84 84),Z1268,Z1268⟩,⟨Z2276,Z6279,Z2276,Z2276⟩,⟨Z3093,(R (R Z7578 u30 30) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1433,Z5545,Z1433,Z1433⟩,⟨(R u49 Z2511 49),(R Z6596 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R (R Z7727 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4696,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,(R (R Z5735 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2684,(R (R Z6836 u30 30) u94 94),Z2684,Z2684⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),(R Z5955 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),(R Z7066 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5147,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2083,(R Z6054 u70 70),Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R Z7165 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3873,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1323 82),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2340,Z6448,Z2340,Z2340⟩,⟨Z3119,Z7647,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z499 76),Z4408,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5606,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6688,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7788,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4782 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1846,Z5779,Z1846,Z1846⟩,⟨(R (R Z2776 u22 22) u38 38),Z6877,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5188,Z1142,Z1142⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨Z3018,(R (R Z7349 u30 30) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4004,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2378,(R (R Z6500 u30 30) u94 94),Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R Z7687 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4528 u42 42) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5655,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6737 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z744 79),Z4851,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1862 104),(R (R Z5838 u42 42) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2846 127),(R Z6966 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,(R Z5235 u84 84),Z1235,Z1235⟩,⟨Z2242,Z6159,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R Z7431 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z4164 u42 42) u106 106),Z406,Z406⟩,⟨Z1403,Z5511,Z1403,Z1403⟩,⟨Z2454,Z6548,Z2454,Z2454⟩,⟨(R Z3201 u30 30),(R (R Z7707 u30 30) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4659 u42 42) u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1786,Z5713,Z1786,Z1786⟩,⟨Z2660,Z6820,Z2660,Z2660⟩,Z3352⟩,⟨⟨(R u15 Z767 15),Z4896,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1907 102),Z5859,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u88 Z2903 88),(R Z6998 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3593⟩⟩,⟨⟨⟨Z164,Z3832,Z164,Z164⟩,⟨(R Z1285 u81 81),(R (R (R Z5261 u42 42) u84 84) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u76 Z2286 76),(R Z6304 u85 85),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3097,(R (R Z7584 u30 30) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),(R Z4244 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5565,Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6612,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R (R Z7731 u30 30) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R Z2695 u84 84),Z6843,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3415⟩,⟨⟨Z917,(R (R Z5108 u42 42) u106 106),Z917,Z917⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5982,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2947 113),Z7099,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z5153,Z979,Z979⟩,⟨(R Z2105 u42 42),(R Z6063 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2995,(R (R (R Z7296 u30 30) u85 85) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3879,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u82 Z1334 82),(R Z5302 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2345,Z6464,Z2345,Z2345⟩,⟨Z3123,Z7651,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z525 15),Z4456,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5615,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),Z6700,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),(R Z7835 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4806 u42 42) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1850 104),Z5785,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2806,(R Z6888 u70 70),Z2806,Z2806⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3758,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 Z1162 88),(R Z5214 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2197,(R (R Z6126 u30 30) u94 94),Z2197,Z2197⟩,⟨(R u63 Z3030 63),Z7353,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,⟨Z1376,(R (R Z5466 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u102 Z2389 102),(R (R Z6520 u30 30) u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3164 127),(R (R Z7692 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4564 u42 42) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1712,(R (R Z5665 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R Z6768 u30 30) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3317⟩,⟨⟨(R u79 Z748 79),Z4855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R (R Z5842 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6977 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1248,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1248,Z1248⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3079,(R (R (R Z7440 u30 30) u85 85) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R Z4201 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z5532,Z1412,Z1412⟩,⟨(R Z2478 u40 40),(R Z6564 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7719 u30 30) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4664 u42 42) u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1791,(R (R Z5725 u42 42) u106 106),Z1791,Z1791⟩,⟨Z2665,(R Z6827 u118 118),Z2665,Z2665⟩,Z3372⟩,⟨⟨(R u79 Z787 79),(R Z5061 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5869,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2914 49),(R Z7015 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3848,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1291,(R Z5266 u84 84),Z1291,Z1291⟩,⟨Z2295,(R Z6328 u85 85),Z2295,Z2295⟩,⟨Z3105,Z7592,Z3105,Z3105⟩⟩,⟨⟨Z465,Z4320,Z465,Z465⟩,⟨(R Z1470 u30 30),(R (R Z5569 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6624 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z7737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4764,Z669,Z669⟩,⟨Z1826,Z5750,Z1826,Z1826⟩,⟨(R Z2699 u84 84),Z6847,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3451⟩,⟨⟨Z926,(R (R Z5120 u42 42) u106 106),Z926,Z926⟩,⟨(R u104 Z2063 104),Z5990,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2956 113),(R (R Z7118 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5172 u42 42) u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2122,(R Z6079 u70 70),Z2122,Z2122⟩,⟨Z3006,Z7333,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z302 15),Z3884,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1344,(R Z5309 u84 84),Z1344,Z1344⟩,⟨Z2352,Z6482,Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z7658 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4500,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u88 Z1649 88),(R (R Z5634 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6719 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3273 63),(R Z7848 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4827,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1854,(R (R Z5819 u42 42) u106 106),Z1854,Z1854⟩,⟨(R u63 Z2815 63),(R (R Z6899 u70 70) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3762,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5222 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2217,Z6135,Z2217,Z2217⟩,⟨(R u127 Z3045 127),Z7367,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4121 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1392,(R (R Z5488 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6525 u30 30) u94 94) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,(R (R Z7696 u30 30) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4624 u42 42) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1736 u42 42),(R (R Z5688 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),Z6775,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3321⟩,⟨⟨(R u79 Z752 79),(R (R Z4861 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R (R Z5846 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,(R (R (R Z6986 u30 30) u70 70) u94 94),Z2870,Z2870⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R Z5246 u84 84),Z1262,Z1262⟩,⟨(R (R Z2266 u12 12) u42 42),Z6256,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3087,(R Z7467 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R Z4216 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,Z5538,Z1424,Z1424⟩,⟨(R u104 Z2498 104),Z6584,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3232 63),(R (R Z7723 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,Z5731,Z1800,Z1800⟩,⟨Z2670,(R (R Z6831 u30 30) u94 94),Z2670,Z2670⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1999 u40 40),Z5890,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2926 49),(R Z7030 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5275 u84 84),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2318,(R Z6348 u85 85),Z2318,Z2318⟩,⟨Z3110,(R (R Z7634 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4341 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5574,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2531 113),Z6660,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7760,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,(R Z4771 u84 84),Z682,Z682⟩,⟨Z1833,Z5764,Z1833,Z1833⟩,⟨(R u49 Z2719 49),(R Z6854 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3458⟩,⟨⟨Z938,Z5138,Z938,Z938⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6000,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2966,(R (R Z7123 u30 30) u94 94),Z2966,Z2966⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z963,Z5144,Z963,Z963⟩,⟨(R u104 Z2074 104),(R Z6031 u70 70),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2980,(R Z7135 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1317,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1317,Z1317⟩,⟨Z2330,Z6416,Z2330,Z2330⟩,⟨Z3116,(R (R (R Z7641 u30 30) u94 94) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z488 76),Z4364,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5601 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6676,Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7767,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R Z4778 u84 84),Z704,Z704⟩,⟨(R Z1843 u40 40),(R (R Z5772 u42 42) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2764,Z6874,Z2764,Z2764⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),(R (R Z5177 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z6095 u70 70) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),(R (R Z7343 u30 30) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3984 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,(R (R Z5436 u42 42) u106 106),Z1363,Z1363⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6495 u30 30) u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3149,(R Z7680 u118 118),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z556 79),Z4523,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z741 15),Z4839,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1859,Z5828,Z1859,Z1859⟩,⟨(R u127 Z2834 127),(R Z6931 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5231 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2238,Z6151,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R (R (R Z7412 u30 30) u85 85) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4144,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1398,(R (R Z5493 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6532 u30 30) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R (R Z7702 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4652 u42 42) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1765,(R (R Z5710 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2654,(R (R Z6807 u30 30) u94 94),Z2654,Z2654⟩,Z3327⟩,⟨⟨(R u15 Z761 15),(R (R Z4886 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),(R (R Z5851 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 Z2891 104),(R (R (R Z6991 u30 30) u70 70) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3587⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1273,(R Z5256 u84 84),Z1273,Z1273⟩,⟨(R u76 Z2277 76),Z6280,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3094,(R (R Z7579 u30 30) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R Z4232 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1436 76),Z5547,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2513 49),Z6600,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7728 u30 30) u94 94) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4703,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,(R (R Z5736 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2687,(R (R (R Z6837 u30 30) u94 94) u118 118),Z2687,Z2687⟩,Z3399⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5091,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2009 104),Z5959,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7071 u30 30) u85 85) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5150 u42 42) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2096,(R (R (R Z6058 u30 30) u70 70) u94 94),Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z7166,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨Z1324,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1324,Z1324⟩,⟨Z2342,(R (R Z6450 u30 30) u94 94),Z2342,Z2342⟩,⟨Z3120,Z7648,Z3120,Z3120⟩⟩,⟨⟨(R Z510 u106 106),Z4432,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6691,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z7789 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4783 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1847,Z5781,Z1847,Z1847⟩,⟨(R (R Z2777 u22 22) u38 38),Z6878,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z5190,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨(R u63 Z3019 63),(R (R Z7350 u30 30) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4012,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R (R Z5457 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u102 Z2382 102),(R (R Z6503 u30 30) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),(R (R Z7688 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4541,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5656 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6746 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z745 79),(R (R Z4852 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R (R Z5839 u42 42) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),(R Z6968 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,(R Z5236 u84 84),Z1236,Z1236⟩,⟨Z2247,(R Z6161 u118 118),Z2247,Z2247⟩,⟨Z3068,(R Z7433 u85 85),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1405,Z5513,Z1405,Z1405⟩,⟨(R Z2475 u40 40),Z6552,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3209,(R (R Z7708 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4660 u42 42) u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1787,Z5714,Z1787,Z1787⟩,⟨Z2662,Z6824,Z2662,Z2662⟩,Z3353⟩,⟨⟨(R u15 Z768 15),Z4899,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6999 u70 70) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3595⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3842,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1286 u81 81),(R Z5262 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u76 Z2287 76),(R (R (R Z6306 u30 30) u85 85) u94 94),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3099,(R (R Z7585 u30 30) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),(R Z4248 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R (R Z5566 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2522 49),Z6615,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7732 u30 30) u94 94) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,Z5746,Z1820,Z1820⟩,⟨(R Z2696 u84 84),Z6844,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3417⟩,⟨⟨Z922,Z5111,Z922,Z922⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5985 u30 30) u94 94),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2952 113),(R Z7105 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z5155,Z980,Z980⟩,⟨(R Z2107 u42 42),(R Z6067 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,(R Z7304 u85 85),Z2998,Z2998⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3880,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1337 u94 94),(R Z5303 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨Z3124,Z7655,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5625 u42 42) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2570 113),(R Z6703 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z7836,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4816,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1851 104),Z5788,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z6890 u30 30) u70 70) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2198,(R (R Z6127 u30 30) u94 94),Z2198,Z2198⟩,⟨(R u63 Z3031 63),Z7357,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨(R u102 Z2394 102),(R (R Z6521 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3165 127),(R (R Z7693 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4568,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5668,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6769,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3318⟩,⟨⟨(R u79 Z749 79),Z4856,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R (R Z5843 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2855,(R Z6979 u70 70),Z2855,Z2855⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5243 u84 84),Z1254,Z1254⟩,⟨(R Z2263 u42 42),Z6248,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3083,(R (R (R Z7441 u30 30) u85 85) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z420 1),(R Z4204 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1418 u12 12),Z5534,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2479 u40 40),Z6568,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7720 u30 30) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z618,(R (R Z4665 u42 42) u106 106),Z618,Z618⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨Z2666,Z6828,Z2666,Z2666⟩,Z3375⟩,⟨⟨(R u79 Z788 79),(R Z5062 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5870,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2917 49),(R Z7022 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3849,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1292,(R Z5267 u84 84),Z1292,Z1292⟩,⟨Z2300,(R Z6332 u85 85),Z2300,Z2300⟩,⟨Z3106,Z7618,Z3106,Z3106⟩⟩,⟨⟨Z476,Z4324,Z476,Z476⟩,⟨(R Z1471 u30 30),(R (R Z5570 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z7738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨Z1827,Z5751,Z1827,Z1827⟩,⟨(R u49 Z2706 49),Z6851,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3452⟩,⟨⟨Z934,Z5125,Z934,Z934⟩,⟨(R u104 Z2066 104),Z5992,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2958 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z995 u24 24),(R (R Z5173 u42 42) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2125,(R Z6083 u70 70),Z2125,Z2125⟩,⟨Z3009,Z7338,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z305 15),Z3885,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1345,(R Z5310 u84 84),Z1345,Z1345⟩,⟨Z2358,(R Z6488 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z7659,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4504,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1650 88),(R (R Z5635 u42 42) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z6720 u30 30) u70 70) u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3274 63),(R Z7852 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4831 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1855 104),(R (R Z5820 u42 42) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2820 63),(R Z6920 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5224 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7369,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4123 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5489 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6526 u30 30) u94 94) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,(R (R Z7697 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z606 76),Z4628,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5689 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6776,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3323⟩,⟨⟨(R u79 Z753 79),Z4864,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R (R Z5847 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6987 u30 30) u70 70) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3577⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨Z1264,(R Z5247 u84 84),Z1264,Z1264⟩,⟨(R (R Z2268 u12 12) u42 42),Z6260,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3088,(R (R Z7481 u85 85) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z434 65),(R Z4223 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1426 76),Z5539,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2503,Z6587,Z2503,Z2503⟩,⟨(R u63 Z3233 63),(R (R Z7724 u30 30) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4680,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,(R (R Z5732 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2671,(R (R Z6833 u30 30) u94 94),Z2671,Z2671⟩,Z3392⟩,⟨⟨(R u79 Z794 79),(R Z5067 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),Z5918,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R Z7035 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3619⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5276 u84 84),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2319,(R (R Z6405 u30 30) u94 94),Z2319,Z2319⟩,⟨Z3111,(R (R Z7637 u30 30) u94 94),Z3111,Z3111⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4343 u42 42) u106 106),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1496 u94 94),Z5581,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6667 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7761 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R Z4772 u84 84),Z689,Z689⟩,⟨Z1834,(R (R Z5768 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6855,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3460⟩,⟨⟨Z940,Z5140,Z940,Z940⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6015,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2969,(R (R Z7124 u30 30) u94 94),Z2969,Z2969⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29612 ok29612)
