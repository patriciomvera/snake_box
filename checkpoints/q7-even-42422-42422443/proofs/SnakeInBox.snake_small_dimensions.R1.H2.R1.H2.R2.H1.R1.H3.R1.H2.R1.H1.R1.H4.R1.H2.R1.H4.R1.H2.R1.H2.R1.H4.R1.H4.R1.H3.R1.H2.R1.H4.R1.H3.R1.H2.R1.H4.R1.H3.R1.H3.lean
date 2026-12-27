import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s33600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 7231952432688632627242) (lf 57349)) (node (lf 1581231) (lf 7084369458605781860368) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 9150548944137946316878) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 115455096979538) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206973497100812292) (lf 113260637044764) (lf 8707773031077955321912) (lf 1206973497100812292)) (node (lf 8120639543) (lf 963880277192015900) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 1098953083654496264) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 6936777487219280986120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 981884785264377910) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1116994970222805044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 990882084351082532) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 9002812825677532119052) (lf 3440913) (lf 3440913))) (node (node (lf 3154436103) (lf 963883580894396494) (lf 3154436103) (lf 3154436103)) (node (lf 58829979639883) (lf 8265042167208377647162) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1004410481391730744) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 9002857874867945439268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3441023) (lf 1098971775352111146) (lf 872488965)) (node (lf 92487031319406406334308386) (lf 8855337954478412857360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 134148203995224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706439) (lf 819750800632234030) (lf 7453376421863937851452) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 1117024657037197340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8707691939896383438856) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 981886984287633466) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 963883575726948404) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 990868890010189836) (lf 3178789) (lf 3178789))) (node (node (lf 466983) (lf 1117010363385823267) (lf 466983) (lf 466983)) (node (lf 13624713357) (lf 8265042170506912530496) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 891817742196850748) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440975) (lf 9002956954059747770404) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 882803389405626418) (lf 13355835527)) (node (lf 64325524299813) (lf 1116988373152940060) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1004379691844468744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707493781512778776584) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187977) (lf 100066497314868) (lf 7748524331441874059332) (lf 1187977)) (node (lf 35738222026805) (lf 9297996778346138517550) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 1062972117002059788) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 7453376393276635529224) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 981891934036115520) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 1117024657037197364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 6936741473815424745508) (lf 3506479) (lf 3506479))) (node (node (lf 102816082649227) (lf 1117015863829921888) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 9150566950839874437184) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 6936777503711955402790) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033271307) (lf 1116982327450206224) (lf 8707709980683172020280) (lf 5033271307)) (node (lf 135802102669491) (lf 1135007169977434140) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 882780300131205128) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 6789149491433807593480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 131948912074804) (lf 9002956972751445442630) (lf 14429642887)) (node (lf 138551351550138) (lf 9150548926545760272430) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 1004406082002976804) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 927851487487967304) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 8855401025763917086774) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930661) (lf 882803389875388466) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440955) (lf 6936804524210208047140) (lf 3440955) (lf 3440955))) (node (node (lf 1941645) (lf 1008885487810871312) (lf 1941645) (lf 1941645)) (node (lf 16175079631) (lf 8855401035659521736776) (lf 16175079631) (lf 16175079631)) (node (lf 16980549875) (lf 122608834773062) (lf 16980549875) (lf 16980549875)) (node (lf 3342691) (lf 7305757421183091310630) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 828755795830571050) (lf 548869)) (node (lf 1974465) (lf 9297996761853464100880) (lf 1974465) (lf 1974465)) (node (lf 16309248211) (lf 9150593980134220103758) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 1062964968028889170) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 119857706909724) (lf 990893079266000952) (lf 1171471)) (node (lf 8120705081) (lf 1117002666804314140) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846287716380) (lf 1004392886252634124) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872510601273245884) (lf 7748434226463977652232) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 33537051025421) (lf 1080963977066709046) (lf 33537051025421) (lf 33537051025421)) (node (lf 17248559293) (lf 963875879145439284) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 1098983323445657636) (lf 16443547845) (lf 16443547845)) (node (lf 3391763) (lf 7748461250260765179916) (lf 3391763) (lf 3391763))) (node (node (lf 127005875364007) (lf 1080977171206242382) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 8265069188806141919290) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 105015709204536) (lf 7449927727) (lf 7449927727)) (node (lf 3211591) (lf 882795692824231972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 10939293724) (lf 7748461271151486107698) (lf 4630618117)) (node (lf 1089973376620322978) (lf 9150548910053085855760) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 9150666047623862812768) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 1099000919389798492) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 900827139535339566) (lf 7748542341442337062972) (lf 9346855575561)) (node (lf 138001394393267) (lf 864786790262145070) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 7453331357280361742344) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 1116994973108994106) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 1135020364117164084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 6567788577942053109796) (lf 3326245) (lf 3326245))) (node (node (lf 303113) (lf 1135024766928781398) (lf 303113) (lf 303113)) (node (lf 1810629) (lf 7896134310629814681664) (lf 1810629) (lf 1810629)) (node (lf 1990771) (lf 1004418178241675324) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 8707854084876131860516) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 878307490117713936) (lf 9002902918560800620594) (lf 7305658333200028598407)) (node (lf 11363716799950764785700) (lf 109955995041820) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526963769417) (lf 860278797419986952) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250203) (lf 6567779555349635563528) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 105564055535668) (lf 9002902928456405270596) (lf 3422773267)) (node (lf 68723570860085) (lf 8265006131814288850990) (lf 68723570860085) (lf 68723570860085)) (node (lf 876579) (lf 860278799299035172) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 9002902895471056437256) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 1008913531800387648) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 7379535399074901999670) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 105014769680426) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 7748398213060121411620) (lf 3277107) (lf 3277107))) (node (node (lf 1400973) (lf 1117024659922944112) (lf 1400973) (lf 1400973)) (node (lf 13893198023) (lf 9298167925027583557696) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 990899676537126980) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 8707664934791293583398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 95668450738204) (lf 7748515317645549535288) (lf 11476770955)) (node (lf 100617327796375) (lf 1008908577555300380) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 909832137216704520) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 8117315064743311228936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376969) (lf 138549404860468) (lf 9003002008747719229510) (lf 12416376969)) (node (lf 516151) (lf 9298239972726016966702) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 891817740586237988) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8117306059743079727116) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 1008916278633300040) (lf 417827) (lf 417827)) (node (lf 4899528713) (lf 9150593966940080570422) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441600868452) (lf 1004413779524010034) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326269) (lf 7748461263454904713252) (lf 3326269) (lf 3326269))) (node (node (lf 1433647) (lf 783705503489703952) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 8855419050058031251528) (lf 1646737) (lf 1646737)) (node (lf 1135043461982863588) (lf 1099000917913403462) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3244397) (lf 8707709970787567370278) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 882798991359115306) (lf 286739)) (node (lf 1466419) (lf 8043645186436697161744) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 9150566962934502342742) (lf 16443400389) (lf 16443400389)) (node (lf 8121131065) (lf 120959097602136) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301739535) (lf 131952334995484) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 16711688377) (lf 1135020364117164060) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 860285394758287372) (lf 1810651) (lf 1810651)) (node (lf 1007679) (lf 9002812823478508863496) (lf 1007679) (lf 1007679))) (node (node (lf 10478164982626875817996) (lf 1135007172595253302) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1597507) (lf 1116998268757737524) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 7748479264659274694668) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893197963) (lf 9150566947541339553850) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 1062972119954849848) (lf 16040943791) (lf 16040943791)) (node (lf 3424585) (lf 7453376408669798318116) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 109964249595939) (lf 7231970451485188653106) (lf 4764803079)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 122606552866852) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 6124949611188743929864) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224988445433233416) (lf 963877534318641198) (lf 8707809062073997606972) (lf 1224988445433233416)) (node (lf 138001260109979) (lf 1080959575597154350) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010313305) (lf 76971720040460) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023615) (lf 8707709954294892953608) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 900827140743299136) (lf 1564833) (lf 1564833)) (node (lf 1876165) (lf 1135024762163740724) (lf 1876165) (lf 1876165)) (node (lf 925797) (lf 860285396771553322) (lf 925797) (lf 925797)) (node (lf 3244331) (lf 7305658340891777351716) (lf 3244331) (lf 3244331))) (node (node (lf 58827831894059) (lf 1080983768276009050) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810573) (lf 9150512907644345892928) (lf 1810573) (lf 1810573)) (node (lf 7986896979) (lf 1062972120223285308) (lf 7986896979) (lf 7986896979)) (node (lf 3424599) (lf 6789167522324991524902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899086345) (lf 963859940119330832) (lf 9003001997752602951730) (lf 4899086345)) (node (lf 31339772698647) (lf 123151745187868) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987498056) (lf 860285394489851912) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072701) (lf 7305649318299359805448) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 113262784528436) (lf 9002956971651933814852) (lf 1237015)) (node (lf 68723839311901) (lf 7896107279136445759534) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 765702102982148132) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 990866690986934280) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 1080971125838446656) (lf 4362346513) (lf 4362346513)) (node (lf 127008023044231) (lf 8265006136212335362102) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1062954526829281322) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 6789203550022498926628) (lf 3359031) (lf 3359031))) (node (node (lf 12684976269) (lf 1135043456478969976) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 7896134315027861192776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 1062972120760156228) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473761) (lf 7305739406784581795878) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476885643) (lf 100066497314844) (lf 9002893914660080746552) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 900825483422728220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 105012487979016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 6789167505832317108232) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458889) (lf 878304194132918326) (lf 990907372917162066) (lf 12416458889)) (node (lf 1564855) (lf 1008906378532012084) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 1004413778584485924) (lf 958565) (lf 958565)) (node (lf 3211529) (lf 6936723446222775697420) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1080973869248479299) (lf 1466531) (lf 1466531)) (node (lf 5973286921) (lf 7600923351756606799930) (lf 5973286921) (lf 5973286921)) (node (lf 16980517101) (lf 990896933328093234) (lf 16980517101) (lf 16980517101)) (node (lf 3440961) (lf 9002839860469435924516) (lf 3440961) (lf 3440961))) (node (node (lf 11142328850567594852366) (lf 900799095143563280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079625) (lf 9150593976835685220424) (lf 16175079625) (lf 16175079625)) (node (lf 7986896951) (lf 122609103208522) (lf 7986896951) (lf 7986896951)) (node (lf 3285391) (lf 9002893904764476096550) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 9002920928561263624234) (lf 1597575)) (node (lf 63225878454323) (lf 9298023783451228373008) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810629) (lf 9150666042126304673878) (lf 1810629) (lf 1810629)) (node (lf 136905775554745) (lf 129755190755416) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892722831) (lf 138549404860444) (lf 882808886963765308) (lf 13892722831)) (node (lf 67624059232283) (lf 1117012562409111580) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980386013) (lf 860290892316508172) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 7453313342881852227592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020239958028) (lf 900822190994817082) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 1008916274136809524) (lf 680003) (lf 680003)) (node (lf 843815) (lf 860290894061338662) (lf 843815) (lf 843815)) (node (lf 3408159) (lf 882782498684698636) (lf 3408159) (lf 3408159))) (node (node (lf 3825524773) (lf 1008923975214694486) (lf 3825524773) (lf 3825524773)) (node (lf 1663173) (lf 9298276008120105762874) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 882810542942093372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 7748542328248197529636) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 89619861766160) (lf 9002857882564526833714) (lf 10134560903)) (node (lf 64324987412517) (lf 95661001654300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 107764958093380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255266875) (lf 7231754255613330292744) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956873) (lf 1080959579020197934) (lf 1098981670956761148) (lf 9731956873)) (node (lf 9224227824150620029082) (lf 7379517380278345973806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 990868890211549196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 882780299661443080) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 963877535526600768) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 1135026961187029044) (lf 47834057990151) (lf 47834057990151)) (node (lf 991305) (lf 882810541734133802) (lf 991305) (lf 991305)) (node (lf 3359023) (lf 8117315080136474017828) (lf 3359023) (lf 3359023))) (node (node (lf 12550791339) (lf 1135026963804553306) (lf 12550791339) (lf 12550791339)) (node (lf 15906611341) (lf 9150548936441364922432) (lf 15906611341) (lf 15906611341)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 8117333095634495160358) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 1008895936393117712) (lf 7453331383668640809016) (lf 13490069641)) (node (lf 93696104730989123407855638) (lf 864791188308672540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 846751500964691976) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 8707601867903835865096) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237127) (lf 123156241842228) (lf 9003002007648207601732) (lf 1237127)) (node (lf 12953559227) (lf 9298059828740921819182) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 860288694903832612) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 9003074032256896827400) (lf 17249018049) (lf 17249018049))) (node (node (lf 1581217) (lf 1116999922857476160) (lf 1581217) (lf 1581217)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 1004403883919212594) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 7748434241857140441124) (lf 3506487) (lf 3506487))) (node (node (lf 1351821) (lf 837748699420655632) (lf 1351821) (lf 1351821)) (node (lf 1695889) (lf 9150512912042392404040) (lf 1695889) (lf 1695889)) (node (lf 13724936101522781798452) (lf 1004413780866187334) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3162467) (lf 8117396146029278461990) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1155085) (lf 105564055535644) (lf 8707755016679445807160) (lf 1155085)) (node (lf 35737953558581) (lf 1008911876090232860) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 1004423672310235144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 7453250292487068925960) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946378251) (lf 900827140072210486) (lf 1099008059235991640) (lf 1946378251)) (node (lf 70922862567481) (lf 864793387331960884) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693637) (lf 105014367027236) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 6789203536828359393292) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927598900822020) (lf 1135017065582231587) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 8855301948771138011194) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 1099000916571226162) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 7748479277853414228004) (lf 3547567) (lf 3547567))) (node (node (lf 16040452263) (lf 1008885487811067920) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 9298276015816687157320) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791)) (node (lf 3506545) (lf 9003001991155533185062) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 7305739408983605051434) (lf 90117)) (node (lf 1433745) (lf 9150404794865009737744) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 9298122896727891165262) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 122609640079442) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094170578948) (lf 113262784528412) (lf 945857082723811384) (lf 1206980094170578948)) (node (lf 4362543157) (lf 981894675969933340) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 1099000913752653832) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 7231925392399170682888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 1135009369000722484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 1004423674189283364) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 6936804511016068513804) (lf 3457297) (lf 3457297))) (node (node (lf 6912598055) (lf 963883583041880142) (lf 6912598055) (lf 6912598055)) (node (lf 50033081278475) (lf 8855337977568157040698) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1004411580903374904) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 7305793448880598712356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 6936804531906789441586) (lf 2483101701)) (node (lf 92487031319405306755432466) (lf 9150485859658302554128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 9150666044325327929434) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 134155384815704) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 7748524327043827548220) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 1135039055815114780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1004410478438940684) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 9002839845076273135624) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 1008908582051905594) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1008919572671742004) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1098955282677694476) (lf 3227941) (lf 3227941))) (node (node (lf 319497) (lf 1117010366271782998) (lf 319497) (lf 319497)) (node (lf 15906611403) (lf 8855337980866691924032) (lf 15906611403) (lf 15906611403)) (node (lf 1974511) (lf 1004411581171810364) (lf 1974511) (lf 1974511)) (node (lf 3457359) (lf 990882084149723172) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 864770297587589136) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 11363464596172608782372) (lf 100059182432284) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332287348809) (lf 860277697908342792) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 9002641686692668473352) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319057) (lf 102265520603188) (lf 891820484265033796) (lf 1319057)) (node (lf 35738222026781) (lf 7379562416274619760686) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 1098983321835044876) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 891787498916200456) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 1008911876090232867) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 1135039055815114804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 909832139498405930) (lf 7449960523) (lf 7449960523)) (node (lf 3522863) (lf 7231889378995314442276) (lf 3522863) (lf 3522863))) (node (node (lf 8633913991695749628042) (lf 1117015865977405536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322848423038629232654) (lf 9298140903429819285568) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 107758045659199) (lf 16577880275) (lf 16577880275)) (node (lf 3178845) (lf 7231925408891845099558) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5033517067) (lf 1116999919636250640) (lf 9002857885863061717048) (lf 5033517067)) (node (lf 101717107859607) (lf 864793387331960860) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1004410478170505224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 6936723444023752441864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 131954482479156) (lf 990900775847395398) (lf 14429905047)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 882810541331480612) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 963880282359513160) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329750628) (lf 1004410480989077554) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506491) (lf 7231952429390097743908) (lf 3506491) (lf 3506491))) (node (node (lf 12684927117) (lf 1080943082922541072) (lf 12684927117) (lf 12684927117)) (node (lf 15101190289) (lf 9150548940839411433544) (lf 15101190289) (lf 15101190289)) (node (lf 16980582645) (lf 1004423676470984774) (lf 16980582645) (lf 16980582645)) (node (lf 3178857) (lf 7453331373773036159014) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 90119) (lf 3539321) (lf 8707691958588081111082) (lf 90119)) (node (lf 1974417) (lf 7379562399781945344016) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 1062972121699680338) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 119859854393372) (lf 1062950674377670712) (lf 1140973579)) (node (lf 12953526455) (lf 1135017065582231580) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1004393985764278284) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 801715506368626696) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069837) (lf 1080971125167358006) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526433) (lf 981890277923356724) (lf 12953526433) (lf 12953526433)) (node (lf 16443547813) (lf 1098968476817285156) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 828739303156154380) (lf 3375389) (lf 3375389))) (node (node (lf 127005338427527) (lf 1080977173353726030) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328519691862294538) (lf 9298086856935755857978) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 122607895248952) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 8117450188125295378468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 13086654499) (lf 828760193877082162) (lf 4630814725)) (node (lf 133053122240674) (lf 8265123208911926280208) (lf 133053122240674) (lf 133053122240674)) (node (lf 48934106488855) (lf 9298240000213807661152) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615731) (lf 1099008059235991647) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143082815497) (lf 927837191689322542) (lf 909830484728037436) (lf 18143082815497)) (node (lf 138001394393243) (lf 900815587817979950) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7748479262460251439112) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1008923970718318644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 1062972118746890278) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424553) (lf 6789149506826970382372) (lf 3424553) (lf 3424553))) (node (node (lf 466953) (lf 1008926174237950042) (lf 466953) (lf 466953)) (node (lf 1941701) (lf 8043708263219759530048) (lf 1941701) (lf 1941701)) (node (lf 8255348851) (lf 105015977639996) (lf 8255348851) (lf 8255348851)) (node (lf 3195219) (lf 9003001990056021557284) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 900827137522073616) (lf 9002956961756329164850) (lf 1122313)) (node (lf 11363716799950966136868) (lf 113254932578332) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12691900407449987498056) (lf 1004393985495842824) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250171) (lf 6789140484234552836104) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 107215269134388) (lf 7748542345840383574084) (lf 5570256915)) (node (lf 68723570860061) (lf 8855301942174068244526) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 747687704472633380) (lf 942147) (lf 942147)) (node (lf 8657838145) (lf 909801897425715208) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 1080969471201902627) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 8855274924974350483510) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 122606955724842) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 765702102512386084) (lf 3375413) (lf 3375413))) (node (node (lf 1941675) (lf 1117024662070427760) (lf 1941675) (lf 1941675)) (node (lf 13893197967) (lf 9150666030031676768320) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 1004423676336767044) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 9002812839971183280166) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624254603) (lf 107214061027356) (lf 882806687940509752) (lf 13624254603)) (node (lf 135801968418983) (lf 1080966172666970140) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1004413776705437704) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 8707610875103090622472) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319049) (lf 138546787147828) (lf 9002956974950468698186) (lf 1319049)) (node (lf 516143) (lf 9298276001523035996206) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 891802892548751396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8707601870102859120652) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 5973286981) (lf 9150666024534118629430) (lf 5973286981) (lf 5973286981)) (node (lf 16980484331) (lf 1004418177570586674) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 828752497295687716) (lf 3350935) (lf 3350935))) (node (node (lf 25841409253391) (lf 819734300642934800) (lf 25841409253391) (lf 25841409253391)) (node (lf 1974497) (lf 9150566955237920948296) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543)) (node (lf 3260781) (lf 9002857875967457067046) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 9002893906963499352106) (lf 77978150488493595035746308)) (node (lf 32439284441139) (lf 8265006115321614434320) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728709) (lf 8855446079352376918102) (lf 1728709) (lf 1728709)) (node (lf 66528305946681) (lf 120952655151192) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 131954482479132) (lf 9003074058645175894072) (lf 5301985295)) (node (lf 136352328261814) (lf 1008923970718318620) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353243) (lf 1004400582834143244) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 6936804508817045258248) (lf 974959) (lf 974959))) (node (node (lf 10478164998020239958042) (lf 1135014320695902262) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 1135012667535654964) (lf 565315) (lf 565315)) (node (lf 909415) (lf 1004400584578973734) (lf 909415) (lf 909415)) (node (lf 3490077) (lf 9002857861673805905932) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772377291) (lf 9298140900131284402234) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 1098983324787834936) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 7748524313849688014884) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 113260637044803) (lf 7453331380370105925682) (lf 4764917767)) (node (lf 64325255864371) (lf 9150666003643397701648) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 122607492390962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 6567671468958578475016) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224996691971784716) (lf 981880387217866798) (lf 9002956967253887303740) (lf 1224996691971784716)) (node (lf 138001260044443) (lf 1116988373152989230) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555800609) (lf 105012756414476) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958079) (lf 9002857859474782650376) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 927847087293972544) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1008926169741606964) (lf 1630279) (lf 1630279)) (node (lf 8121098313) (lf 1004400584847409194) (lf 8121098313) (lf 8121098313)) (node (lf 3260715) (lf 7453232293481722200100) (lf 3260715) (lf 3260715))) (node (node (lf 10994520702000933650442) (lf 1080983770423492698) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1941645) (lf 9298086860234290741312) (lf 1941645) (lf 1941645)) (node (lf 7986896947) (lf 1098981670956818492) (lf 7986896947) (lf 7986896947)) (node (lf 3178841) (lf 6936741474914936373286) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 963877532305375248) (lf 9003074055346641010738) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 131948911951900) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956297288) (lf 801715506838388744) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 68727732084845) (lf 7453223270889304653832) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659603) (lf 117660831105076) (lf 990899676335767620) (lf 5838659603)) (node (lf 68723570810909) (lf 8265042160611307880494) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 1004396186398179364) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 1062924286098604040) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 1116998268757737507) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 9150449851752004452406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 1062972119015325738) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 6936777502612443775012) (lf 3408183) (lf 3408183))) (node (node (lf 15906349227) (lf 1135043453861691459) (lf 15906349227) (lf 15906349227)) (node (lf 1695945) (lf 8043708267617806041160) (lf 1695945) (lf 1695945)) (node (lf 68727329300533) (lf 1098986074036666436) (lf 68727329300533) (lf 68727329300533)) (node (lf 3490145) (lf 7453313359374526644262) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624369291) (lf 107214597963804) (lf 7453376419664914595896) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 927847081589604380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 74773166751752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 6936741458422261956616) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101165808402568) (lf 864791194952532022) (lf 1098993765584666706) (lf 101165808402568)) (node (lf 1564847) (lf 1080963973643681844) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 945860936114782244) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 7231871351402665394188) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 7896071256936496496698) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16980517101) (lf 1004423675128807474) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 7231970443788607258660) (lf 3473729) (lf 3473729))) (node (node (lf 11142328850567594819598) (lf 927820693310439440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079569) (lf 9298167929425630068808) (lf 16175079569) (lf 16175079569)) (node (lf 7986798647) (lf 990902975072010314) (lf 7986798647) (lf 7986798647)) (node (lf 3375473) (lf 9002902911963730853926) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 9002956957358282653738) (lf 1335435)) (node (lf 63225878470707) (lf 7896107262643771342864) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007261) (lf 9298239994716249522262) (lf 2007261) (lf 2007261)) (node (lf 141303956283577) (lf 129749620613208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 138551552344092) (lf 8117450201319434911804) (lf 11745222795)) (node (lf 32439015923739) (lf 1080987063388209180) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072797) (lf 846753702135431180) (lf 2072797) (lf 2072797)) (node (lf 2105595) (lf 7748461248061741924360) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 900827140340645946) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1080973869248479284) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1004406082137194534) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 891789697939456012) (lf 3473695) (lf 3473695))) (node (node (lf 2617548809) (lf 1008923977362178134) (lf 2617548809) (lf 2617548809)) (node (lf 1810635) (lf 7600959383852160712768) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 882808887433527356) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 909817290588504100) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 107212047810576) (lf 7305793456577180106802) (lf 11208302727)) (node (lf 33538930286629) (lf 900815587817930780) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 14965997631) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7305541231908302716936) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 1116988376039227438) (lf 9003002003250161090620) (lf 1187983)) (node (lf 9224227824150619963546) (lf 9150404811357684154414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450662432) (lf 1004423672578670604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 8117450172732132589576) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 981890277923356707) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 1080987063388209204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605658701896) (lf 882798991828877354) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3408175) (lf 8707610890496253411364) (lf 3408175) (lf 3408175))) (node (node (lf 11745452171) (lf 1135026965952036954) (lf 11745452171) (lf 11745452171)) (node (lf 1062970471896088716) (lf 9298122889031309770816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 8707628905994274553894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576454) (lf 1008913528579162128) (lf 7748479288848530505784) (lf 109960827576454)) (node (lf 93696104730989123407757334) (lf 900819985864507420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 860290892048072712) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558109) (lf 9002749773083725561864) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1499287) (lf 123158389325876) (lf 9003074065242245660740) (lf 1499287)) (node (lf 139101174472891) (lf 8265069182209072152622) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 6125057699778824273932) (lf 17248952513) (lf 17248952513))) (node (node (lf 1843361) (lf 1135012667535654947) (lf 1843361) (lf 1843361)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 860290894866645042) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 801730899531415588) (lf 3522871) (lf 3522871))) (node (node (lf 1941669) (lf 864770297587531792) (lf 1941669) (lf 1941669)) (node (lf 15101190345) (lf 9298086864632337252424) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250566708) (lf 1004418178912763974) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3228003) (lf 8707691956389057855526) (lf 3228003) (lf 3228003)))) (node (node (node (lf 15944059559947) (lf 107215269134364) (lf 9002902921859335503928) (lf 15944059559947)) (node (lf 3825655861) (lf 1080969471201902620) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1062954524547579912) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 765686709349597192) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 900822184887795764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 90166329540644) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 6936777489418304241676) (lf 3326221) (lf 3326221))) (node (node (lf 15302172834) (lf 1135017068199903304) (lf 15302172834) (lf 15302172834)) (node (lf 13490495625) (lf 9150449853951027707962) (lf 13490495625) (lf 13490495625)) (node (lf 1941733) (lf 1004406083345154104) (lf 1941733) (lf 1941733)) (node (lf 3178821) (lf 846766895805202468) (lf 3178821) (lf 3178821))) (node (node (lf 16040452239) (lf 1080943082922737680) (lf 16040452239) (lf 16040452239)) (node (lf 50033618214931) (lf 8043744299713359953998) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 1098989367538212938) (lf 16712130775) (lf 16712130775)) (node (lf 3539313) (lf 9003074048749571244070) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7453313361573549899818) (lf 155653)) (node (lf 1974447) (lf 7084387473004291375120) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 8265123242996786741326) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155211) (lf 117658683621404) (lf 8707809059874974351416) (lf 1155211)) (node (lf 66524816023605) (lf 1008916274136809500) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846489067610) (lf 860277698176778252) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513899808129212) (lf 7305712368694143107080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 12953559225) (lf 900825483422728244) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1062954526426628132) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 7231952416195958210572) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 1008919577168183374) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328519692063694914) (lf 9150485882748046737466) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 1004413779926663224) (lf 7449960527) (lf 7449960527)) (node (lf 3342661) (lf 7453367401470543560740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 7231952437086679138354) (lf 4630585349)) (node (lf 133603213631667) (lf 9298059812248247402512) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254355) (lf 9298239996915272777818) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754200477880) (lf 1062970465587028060) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842263877932630150) (lf 864786796906020910) (lf 891816086218522684) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 1135043453861691420) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1008913531397734458) (lf 188431) (lf 188431)) (node (lf 1459221259681833026) (lf 1080977167783411764) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 9003001976861882023948) (lf 3260709) (lf 3260709))) (node (node (lf 3825508361) (lf 1117010368419266646) (lf 3825508361) (lf 3825508361)) (node (lf 14832722061) (lf 9150485886046581620800) (lf 14832722061) (lf 14832722061)) (node (lf 1974509) (lf 909830485197799484) (lf 1974509) (lf 1974509)) (node (lf 3490127) (lf 1062939679261392932) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 7748524321546269409330) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 102258474123292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 738665112055087112) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 6125057697579801018376) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422740499) (lf 107214866432052) (lf 8117459212916736180292) (lf 3422740499)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1098955282677751820) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 8117459179931387346952) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 1008911880586788928) (lf 1826959) (lf 1826959)) (node (lf 118211393167559) (lf 1135043453861691444) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 1004413778987139114) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 7305676355290286866468) (lf 3162419) (lf 3162419))) (node (node (lf 1400997) (lf 1135030262339436640) (lf 1400997) (lf 1400997)) (node (lf 12322920488879339945998) (lf 8855446067257749012544) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 107758515585092) (lf 16577880243) (lf 16577880243)) (node (lf 3244381) (lf 7453286337776762372134) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9597722763) (lf 1134996725959720976) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 135802102669479) (lf 900822184887795740) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 891817738707189768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 7231871349203642138632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237129) (lf 136350381572148) (lf 1062958370959065158) (lf 1237129)) (node (lf 532543) (lf 9150593962542034059310) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 882795693293994020) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 7748371178268217606156) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 5973286983) (lf 9150566945342316298294) (lf 5973286983) (lf 5973286983)) (node (lf 1639378441600868458) (lf 891817741525762098) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522875) (lf 7305739405685070168100) (lf 3522875) (lf 3522875))) (node (node (lf 15906349221) (lf 1116971880478375952) (lf 15906349221) (lf 15906349221)) (node (lf 1843401) (lf 9298122893429356281928) (lf 1843401) (lf 1843401)) (node (lf 16712114405) (lf 1062972120894373958) (lf 16712114405) (lf 16712114405)) (node (lf 3211625) (lf 846767995316830246) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7453331375972059414570) (lf 155655)) (node (lf 16174817425) (lf 7600923328666862616592) (lf 16174817425) (lf 16174817425)) (node (lf 16443482323) (lf 9298239990318203011150) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122649) (lf 1098993765584617535) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1140973575) (lf 123156241842204) (lf 1098979471933505592) (lf 1140973575)) (node (lf 136902151184567) (lf 1080977167783411740) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 860280996711710732) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 8117369107938839773192) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 1116992774085738550) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559289) (lf 1008911876090232884) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 1099000915631702052) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 8707691942095406694412) (lf 3391773) (lf 3391773))) (node (node (lf 127005875298439) (lf 1117005968225271886) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 1004423675531460664) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 8707745998485074772004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 100066497421366) (lf 8707691962986127622194) (lf 1105927)) (node (lf 133053390676130) (lf 9298140877041540218896) (lf 133053390676130) (lf 133053390676130)) (node (lf 65426915254295) (lf 9298276029010826690656) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615723) (lf 1099008066416705644) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 927848737299611694) (lf 9002920938456868274236) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 927837185984856110) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 945832893937762316) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 846751502642413576) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 1080981565829988404) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121098343) (lf 1098983323579875366) (lf 8121098343) (lf 8121098343)) (node (lf 3506473) (lf 6936723459416915230756) (lf 3506473) (lf 3506473))) (node (node (lf 1333096278577676296) (lf 1008926169741606979) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1613965) (lf 8265069192104676802624) (lf 1613965) (lf 1613965)) (node (lf 7852679251) (lf 1004423675799896124) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 9003074047650059616292) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1140924423) (lf 927831143100301328) (lf 990889780731117618) (lf 1140924423)) (node (lf 1499191) (lf 117653515960348) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977352) (lf 860280996443275272) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846119099) (lf 6936714436824497684488) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 109964249595956) (lf 909834882774548548) (lf 5570453523)) (node (lf 35738221977629) (lf 9150449847353957941294) (lf 35738221977629) (lf 35738221977629)) (node (lf 942115) (lf 1004393987374891044) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 945830694444744712) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 1080969474624847936) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 9297996782744185028662) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 990896932791222314) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 8117333094534983532580) (lf 3391797) (lf 3391797))) (node (node (lf 12684976293) (lf 1135039058432458864) (lf 12684976293) (lf 12684976293)) (node (lf 16040714439) (lf 9298239982621621616704) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 1062957277017636932) (lf 2007157) (lf 2007157)) (node (lf 3408225) (lf 6936804525309719674918) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476787339) (lf 10939170844) (lf 8117450199120411656248) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 1116994970222805020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 945830694914506760) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 9002758780282980319240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1515681) (lf 138551552344116) (lf 990902974870650954) (lf 1515681)) (node (lf 1581247) (lf 837769590141796404) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1004411579561197604) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 6272640659568023879692) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 1080973869248479267) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 9298276005921082507318) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 105015306551346) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 8117396144929766834212) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810471) (lf 837748699420852240) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843345) (lf 9298140907827865796680) (lf 1843345) (lf 1843345)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479)) (node (lf 3309933) (lf 8117450189224807006246) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 9002902914162754109482) (lf 1138823)) (node (lf 63225610018867) (lf 8855301925681393827856) (lf 63225610018867) (lf 63225610018867)) (node (lf 2007251) (lf 9150593984532266614870) (lf 2007251) (lf 2007251)) (node (lf 8120901689) (lf 122610311200856) (lf 8120901689) (lf 8120901689))) (node (node (lf 9731956875) (lf 136350381572124) (lf 7305793462074738245692) (lf 9731956875)) (node (lf 1531963) (lf 1117010363385823260) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 828739303625916428) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 7231952413996934955016) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 864793393975787578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 927851479636181044) (lf 581699) (lf 581699)) (node (lf 974951) (lf 860288695038050342) (lf 974951) (lf 974951)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981061849222) (lf 981902377450422358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504331) (lf 9298167921729048674362) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1098979471933562936) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 891802892078989348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 89619861569552) (lf 846774592386596914) (lf 4765048839)) (node (lf 33538661834789) (lf 9298239956233342550032) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 122608163479612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 6789032397843495747592) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784712) (lf 1008901984982138926) (lf 990895278289256508) (lf 1224996691971784712)) (node (lf 7010609527555859234970) (lf 1135002771930906670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517664) (lf 76972190007308) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 7305793433487435923464) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 927848738507571264) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 1080983764853276724) (lf 47834058006599) (lf 47834058006599)) (node (lf 991345) (lf 1004403883382341674) (lf 991345) (lf 991345)) (node (lf 3309867) (lf 7748380198661611896868) (lf 3309867) (lf 3309867))) (node (node (lf 10994736874783047434250) (lf 1117012562409111587) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906611397) (lf 8265105220901695832128) (lf 15906611397) (lf 15906611397)) (node (lf 8255332435) (lf 1099000917242314812) (lf 8255332435) (lf 8255332435)) (node (lf 3211609) (lf 7231889380094826070054) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9731907719) (lf 981874338628845584) (lf 7231970454783723536440) (lf 9731907719)) (node (lf 65424767508503) (lf 136347495333916) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 738665111585325064) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659591) (lf 119857706909748) (lf 1062957271447437380) (lf 5838659591)) (node (lf 11658900736126696767516) (lf 8855337970971087274030) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990885) (lf 860285396368900132) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1098953083654438920) (lf 17249018097) (lf 17249018097))) (node (node (lf 6510092321) (lf 1116998271643877440) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 9298023804341949300790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 1098983323848310826) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 7231925407792333471780) (lf 3424567) (lf 3424567))) (node (node (lf 15906201741) (lf 1135043458626453624) (lf 15906201741) (lf 15906201741)) (node (lf 1843407) (lf 8265069196502723313736) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681444) (lf 1098986069003329604) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3514795) (lf 7748461264554416341030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624500363) (lf 102265520603164) (lf 891813887195267128) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 963875879145439260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 122604674023432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 7231889363602151653384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1062970465587003480) (lf 1269787)) (node (lf 1581121) (lf 1116992771199516724) (lf 1581121) (lf 1581121)) (node (lf 827429) (lf 945846088077295652) (lf 827429) (lf 827429)) (node (lf 3178765) (lf 7453232280287582666764) (lf 3178765) (lf 3178765))) (node (node (lf 3557072901) (lf 1117002669690388552) (lf 3557072901) (lf 3557072901)) (node (lf 13490512069) (lf 8043645209526441345082) (lf 13490512069) (lf 13490512069)) (node (lf 1974509) (lf 1062954527366152242) (lf 1974509) (lf 1974509)) (node (lf 3506497) (lf 7305757420083579682852) (lf 3506497) (lf 3506497))) (node (node (lf 11745452199) (lf 963849490866274320) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069697294480) (lf 9150666034429723279432) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986667575) (lf 1004423676739420234) (lf 7986667575) (lf 7986667575)) (node (lf 3457393) (lf 8707773021182350671910) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 990885382684606506) (lf 1597579)) (node (lf 63225878437907) (lf 8043681215233716191248) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007237) (lf 9298276023513268551766) (lf 2007237) (lf 2007237)) (node (lf 140754200477940) (lf 129757338239064) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892706443) (lf 95668450787374) (lf 8707746011679214305340) (lf 13892706443)) (node (lf 67623924949035) (lf 1117015860944044060) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1004406080392364044) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 828737104132898824) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 927843788759089210) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1117002666804314164) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 882796792805621798) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 9002902897670079692812) (lf 3490079) (lf 3490079))) (node (node (lf 319525) (lf 1080981569252753494) (lf 319525) (lf 319525)) (node (lf 1941707) (lf 7896107289032050409536) (lf 1941707) (lf 1941707)) (node (lf 7584211053) (lf 1004410481660166204) (lf 7584211053) (lf 7584211053)) (node (lf 3359055) (lf 8117477209723059650596) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 7453367409167124955186) (lf 13355786375)) (node (lf 64325524332597) (lf 927837185984806940) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 134155384815679) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 630578720528236552) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940489) (lf 1116999921649516590) (lf 9003074060844199149628) (lf 9731940489)) (node (lf 9224227823600260169882) (lf 7084387489496965791790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1062954524816015372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 8707745983091911983112) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 981890282822516800) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 1117015860944044084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 9002758795676143108132) (lf 3440943) (lf 3440943))) (node (node (lf 12550758539) (lf 1080987066810892384) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 945863679390810175) (lf 16846332147) (lf 16846332147)) (node (lf 3473755) (lf 9002776811174164250662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 1080953530431176720) (lf 846777890921480248) (lf 1138699)) (node (lf 101717107957927) (lf 1080963973643681820) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 1004406080123928584) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 6272640657369000624136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1761431) (lf 131948911951907) (lf 909835982286176326) (lf 1761431)) (node (lf 16980091067) (lf 9150512897748741242926) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 860290893927120932) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 6789140486433576091660) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813457) (lf 1135012670153392192) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1004406082942500914) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 8117369123332002562084) (lf 3359035) (lf 3359035))) (node (node (lf 1548429) (lf 900799095143366672) (lf 1548429) (lf 1548429)) (node (lf 16174932169) (lf 8043744296414825070664) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028083) (lf 108864469663814) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260771) (lf 9002839861568947552294) (lf 3260771) (lf 3260771)))) (node (node (node (lf 15944059559941) (lf 109962102112284) (lf 7748542339243313807416) (lf 15944059559941)) (node (lf 66524279136309) (lf 1116998268757737500) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1062972116733624328) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 8707628889501600137224) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107144219) (lf 963870386754863158) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 1008908577555300404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 122606553071652) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7305712370893166362636) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 1135017065582231619) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 9298023806540972556346) (lf 110514207752328) (lf 110514207752328)) (node (lf 2072813) (lf 882810542673657912) (lf 2072813) (lf 2072813)) (node (lf 3195205) (lf 8117414159328276348964) (lf 3195205) (lf 3195205))) (node (node (lf 131403384971431) (lf 1116971880478572560) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421186) (lf 8265105228598277226574) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 1099000918181838922) (lf 16712130743) (lf 16712130743)) (node (lf 3178869) (lf 9002812842170206535722) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 7748461266753439596586) (lf 286725)) (node (lf 1581201) (lf 7379535378184181071888) (lf 1581201) (lf 1581201)) (node (lf 16309215443) (lf 8855446074954330406990) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187981) (lf 117660831105052) (lf 9002956965054864048184) (lf 1187981)) (node (lf 8120639541) (lf 1080973869248479260) (lf 8120639541) (lf 8120639541)) (node (lf 1567305453124927516) (lf 738667311078342668) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9335178535360133824700) (lf 7453286321284087955464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119859250946186) (lf 1008913531129298998) (lf 119859250946186) (lf 119859250946186)) (node (lf 141300197728441) (lf 927847081589604404) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1062972118612672548) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 7305739392490930634764) (lf 3522833) (lf 3522833))) (node (node (lf 100617059360903) (lf 1008919579315667022) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 9298059835337991585850) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 1004418177973239864) (lf 7449960495) (lf 7449960495)) (node (lf 3162439) (lf 7748515306650433257508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 7305739413381651562546) (lf 2483134469)) (node (lf 102266796662946) (lf 8265105194513416765456) (lf 102266796662946) (lf 102266796662946)) (node (lf 48934106587159) (lf 9298276025712291807322) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200461496) (lf 1098999263142862940) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187857) (lf 878307492130979886) (lf 9002902924058358759484) (lf 1187857)) (node (lf 103916399648923) (lf 837765192095268910) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 909832137485139980) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 7305757404690416893960) (lf 2056431) (lf 2056431))) (node (node (lf 516111) (lf 1080966176089964602) (lf 516111) (lf 516111)) (node (lf 1459205866317692932) (lf 1117005965339246644) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781927) (lf 122606687289382) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))) (node (node (lf 466981) (lf 1135024764781297750) (lf 466981) (lf 466981)) (node (lf 15906463885) (lf 9298059838636526469184) (lf 15906463885) (lf 15906463885)) (node (lf 2105585) (lf 1004413780195098684) (lf 2105585) (lf 2105585)) (node (lf 3539279) (lf 1098968476817227812) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 891810588660383794) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 105557411659804) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882121) (lf 1004392885984198664) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 6272631650169745866760) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 105557411659811) (lf 8707755023276515573828) (lf 5570224147)) (node (lf 33539064504349) (lf 8043645202929371578414) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 1099000914021089292) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8707754990291166740488) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 1008911876090257472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 7084387493895012302902) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266859) (lf 1004418177033715754) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 7453250307880231714852) (lf 3227955) (lf 3227955))) (node (node (lf 1548459) (lf 1135030264486920288) (lf 1548459) (lf 1548459)) (node (lf 12322920488879339913230) (lf 9150593972437638709312) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 122608700555332) (lf 16846315731) (lf 16846315731)) (node (lf 3277149) (lf 8117369124431514189862) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10403029131) (lf 1135014318145765392) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 135802102669463) (lf 981886979388424220) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1004411577682149384) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 747672310840082440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1515671) (lf 136352529055796) (lf 1098987168514900038) (lf 1515671)) (node (lf 516155) (lf 9150666020136072118318) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1004410480049553444) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 738667310608580620) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 981894683016511560) (lf 352291) (lf 352291)) (node (lf 48933166964745) (lf 8855446061760190873654) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441399517284) (lf 1004411580500721714) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277117) (lf 7453313358275015016484) (lf 3277117) (lf 3277117))) (node (node (lf 1062952877562298508) (lf 1134986279256293392) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1974473) (lf 8265123239698251857992) (lf 1974473) (lf 1974473)) (node (lf 16980549861) (lf 1098987168514957382) (lf 16980549861) (lf 16980549861)) (node (lf 3178861) (lf 8117414160427787976742) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7305793452179133595690) (lf 155659)) (node (lf 131954281660560) (lf 7896071233846752313360) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 8265123247394833252438) (lf 1810643) (lf 1810643)) (node (lf 8121131097) (lf 1099000918718709842) (lf 8121131097) (lf 8121131097))) (node (node (lf 3154255887) (lf 123158389325852) (lf 8707854095871248138296) (lf 3154255887)) (node (lf 16711622839) (lf 1117005965339246620) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004396184787566604) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 8707664918298619166728) (lf 1007727) (lf 1007727))) (node (node (lf 10478020867438799962124) (lf 1116999922186387510) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9445602264933595545760) (lf 1080969471201902644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820014244) (lf 1004396186532397094) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440925) (lf 7305757406889440149516) (lf 3440925) (lf 3440925))) (node (node (lf 819750800901554310) (lf 1117005970372755534) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 8855401027962940342330) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 1062954527768805432) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 9002893903664964468772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 102265520676922) (lf 9002839868166017318962) (lf 2617319431)) (node (lf 33538930286643) (lf 9150593946049359642640) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 9298276037806919712880) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 6051162634893771505672) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035172900632860393480) (lf 963865988708352046) (lf 945859281747066940) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 1008901980485484590) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1004418175020449804) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 8117414143935113560072) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 1646789) (lf 1117010363385823284) (lf 1646789) (lf 1646789)) (node (lf 925799) (lf 1099000915765919782) (lf 925799) (lf 925799)) (node (lf 3162411) (lf 7231871364596804927524) (lf 3162411) (lf 3162411))) (node (node (lf 1400875) (lf 1008926176385433690) (lf 1400875) (lf 1400875)) (node (lf 1941725) (lf 8855365002464456196160) (lf 1941725) (lf 1941725)) (node (lf 7852679219) (lf 1062954528037240892) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 6567806593440074252326) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1140924421) (lf 927848735286345744) (lf 1098976173398622258) (lf 1140924421)) (node (lf 31339772796967) (lf 119852807651356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510664) (lf 1004396184519131144) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9298289549712696230074) (lf 7231862342004387381256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10109185075051814371347) (lf 113260637044788) (lf 945863679793578052) (lf 10109185075051814371347)) (node (lf 68723839311925) (lf 9298023799943902789678) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 860280998322323492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 9002956938666584981512) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1080969471201927232) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 7379562420672666271798) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 1004423674591936554) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 8707628904894762926116) (lf 3424565) (lf 3424565))) (node (node (lf 11476967565) (lf 1135039060579942512) (lf 11476967565) (lf 11476967565)) (node (lf 13893165199) (lf 9298276011418640646208) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 1062957271447494724) (lf 68727329415221) (lf 68727329415221)) (node (lf 3440993) (lf 7231952430489609371686) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 13086654492) (lf 8707746009480191049784) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 1135009369000722460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 1004418174752014344) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 6567806576947399835656) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1515657) (lf 837769597188259894) (lf 1098989367538155594) (lf 1515657)) (node (lf 1564859) (lf 864791188308672564) (lf 1564859) (lf 1564859)) (node (lf 893029) (lf 909832139095752740) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 6789149493632830849036) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1080973872671359048) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 7379562422871689527354) (lf 4899512329) (lf 4899512329)) (node (lf 1941739) (lf 122607492595762) (lf 1941739) (lf 1941739)) (node (lf 3408193) (lf 8707691955289546227748) (lf 3408193) (lf 3408193))) (node (node (lf 11142112669538808283150) (lf 864770297587728400) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974417) (lf 8855446071655795523656) (lf 1974417) (lf 1974417)) (node (lf 8121147447) (lf 111063492919370) (lf 8121147447) (lf 8121147447)) (node (lf 3342701) (lf 8707745999584586399782) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 8117477213021594533930) (lf 1335431)) (node (lf 32439150206995) (lf 9150449830861283524624) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482309) (lf 9298167937122211463254) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950812216) (lf 129749620555839) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956871) (lf 136352529055772) (lf 7748515319844572790844) (lf 9731956871)) (node (lf 33539064487979) (lf 1080983764853276700) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 1004403881369075724) (lf 1843421) (lf 1843421)) (node (lf 909375) (lf 7305739390291907379208) (lf 909375) (lf 909375))) (node (node (lf 10478164998020038606860) (lf 878307492936286266) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 963880277192015924) (lf 614467) (lf 614467)) (node (lf 843847) (lf 1004403883113906214) (lf 843847) (lf 843847)) (node (lf 3359007) (lf 7748515293456293724172) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1099000916973879352) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 9002902910864219226148) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 107212047613968) (lf 8117414167024857743410) (lf 9597689991)) (node (lf 64325524299827) (lf 9298275985030361579536) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 122608700391487) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 6936606350433440595976) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224996691971768328) (lf 1008913530592428078) (lf 1062952873400926268) (lf 1224996691971768328)) (node (lf 9224227824150620029098) (lf 6863008546213539004462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 122604942458892) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 7453367386077380771848) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 1117012562409111604) (lf 56630687948871) (lf 56630687948871)) (node (lf 925769) (lf 860290894329774122) (lf 925769) (lf 925769)) (node (lf 3326251) (lf 747687704002871332) (lf 3326251) (lf 3326251))) (node (node (lf 10994736881380117200906) (lf 1117012567442522202) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832672909) (lf 8855401031261475225664) (lf 14832672909) (lf 14832672909)) (node (lf 8255332403) (lf 1004411581708681284) (lf 8255332403) (lf 8255332403)) (node (lf 3277145) (lf 7453250308979743342630) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004103) (lf 981891930814890000) (lf 7305757431078695960632) (lf 13490004103)) (node (lf 65424633258007) (lf 138546787024924) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 1004403881100640264) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 8117306057544056471560) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838921751) (lf 119859854393396) (lf 1098986069003272260) (lf 5838921751)) (node (lf 11658900736126696718364) (lf 9150485876150976970798) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876163) (lf 1004400584444756004) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 9003001974662858768392) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319057) (lf 1116998268757762112) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 8265042165009354391606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1099000916034355242) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 7305712384087305895972) (lf 3473719) (lf 3473719))) (node (node (lf 1548453) (lf 79168327090192) (lf 1548453) (lf 1548453)) (node (lf 1974479) (lf 8855365006862502707272) (lf 1974479) (lf 1974479)) (node (lf 13724918087124272316468) (lf 1099000917779185732) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3539297) (lf 828753596807315494) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7453250302387237781643) (lf 107214866432028) (lf 8117459206319666413624) (lf 7453250302387237781643)) (node (lf 1515577) (lf 981890277923356700) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 990896930509520904) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 7305676339897124077576) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378259) (lf 900819991971561526) (lf 1098999263142838360) (lf 1946378259)) (node (lf 35738222010401) (lf 1135007169977434164) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852630117) (lf 1004418176631062564) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 8117315066942334484492) (lf 3244301) (lf 3244301))) (node (node (lf 6778429477) (lf 1117002671837872200) (lf 6778429477) (lf 6778429477)) (node (lf 110514274869385) (lf 8265006138411358617658) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484325) (lf 1062972119552196658) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 7453331372673524531236) (lf 3522881) (lf 3522881))) (node (node (lf 11745419407) (lf 981863889644191760) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 9298239987019668127816) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803)) (node (lf 3482023) (lf 8707854085975643488294) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 106663500660870) (lf 3408255) (lf 1062942977796276266) (lf 106663500660870)) (node (lf 92484965266054652776169490) (lf 8265042144118633463824) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134155184259268) (lf 9150593986731289870426) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410315284664) (lf 134153237332056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222791) (lf 107214061076526) (lf 9002893916859104002108) (lf 11745222791)) (node (lf 94902964506261946789871642) (lf 1135030259721961500) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 8117396129536604045320) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1135017065582231604) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004410480183771174) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9002956940865608237068) (lf 3522847) (lf 3522847))) (node (node (lf 3825524745) (lf 1080981571400237142) (lf 3825524745) (lf 3825524745)) (node (lf 1663117) (lf 8043681241621995257920) (lf 1663117) (lf 1663117)) (node (lf 8657969261) (lf 891816085010505788) (lf 8657969261) (lf 8657969261)) (node (lf 3408207) (lf 945846087607533604) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 7748515314347014651954) (lf 11208351879)) (node (lf 64325255864357) (lf 1080959575597105180) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 860264503768612872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 8117197971152999383048) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 1135002774548742190) (lf 7453376426261984362564) (lf 1187981)) (node (lf 1548349) (lf 7379535394676855488558) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1062926485121916940) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 9002893888271801679880) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 981890277923381312) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 1135030259721961524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 6789167521225479897124) (lf 3457327) (lf 3457327))) (node (node (lf 15772115115) (lf 1080987068958376032) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556295) (lf 8855419045659984740416) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 6789203551122010554406) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885787659) (lf 1080971122617221136) (lf 8117414170323392626744) (lf 2885787659)) (node (lf 101717107957911) (lf 1116992771199516700) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 882810539452432392) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 6567788562548890320904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 131952334995508) (lf 9002920943954426413126) (lf 12282159239)) (node (lf 16980123837) (lf 9298086850338686091310) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 846766896274964516) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 6936714439023520940044) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075617) (lf 1135014321366990912) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 8265069186607118663734) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 9002812838871671652388) (lf 3391803) (lf 3391803))) (node (node (lf 1941693) (lf 981863889643995152) (lf 1941693) (lf 1941693)) (node (lf 13893181585) (lf 8265105225299742343240) (lf 13893181585) (lf 13893181585)) (node (lf 16712114419) (lf 108858027212870) (lf 16712114419) (lf 16712114419)) (node (lf 3309923) (lf 7231970444888118886438) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9887580933094851559428) (lf 109964249595932) (lf 909828285704781880) (lf 9887580933094851559428)) (node (lf 4362543159) (lf 1135012667535654940) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 1098983321566609416) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 6789203534629336137736) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 1080966172666970164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 990896932388569124) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 8117369110137863028748) (lf 3408145) (lf 3408145))) (node (node (lf 3691372583) (lf 1135017070347386952) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 7600959380553625829434) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 882806688410271800) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 8707709969688055742500) (lf 3227973) (lf 3227973))) (node (node (lf 8781505959233624260750) (lf 1134986279256490000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 8855401038958056620110) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 115461539430482) (lf 16577880279) (lf 16577880279)) (node (lf 3277173) (lf 6936804527508742930474) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p33600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d60b68192a21705b4885516b85da077c187516581fa11928b1c58302fe07ca8abc645081211d28a9c49f02aa449c25c91518eea1f4e3ea87d2a29f0ba413f912782aa0c0a3c9c0db02b20a2c079472f8c7603fc15046f185de192c2c686b48dcf12a4177864d0d6914362f186828a0f172c1154505899e46342b344cd8a3e00d41a044cb901e1bc2192c3251d3a132c37383251d3a1414266907f062e141c845850d20d614fc1b784ed22fd189e32186b48c47189c34e86228dcf141c845912722ae4232282c025004645d483544cd899a0c4c1cc906a899b0c9474e8505099a41aa371d1790e4514161cd9089064a3a741b79127211a13b40d48f6b0a0e422c32e81c522fe150480444cd8a1a132e0d48f6a891319742b34325a24e423424486e70b5e40ac192906b0a1a14147b5908b099641fc0358f0b004e45ac39086e30e5e46248b844cb89120c948a7906a864b1b9c265848909da458c192877b0dc61cbc3c98f0b00d24024893908d0dce16bc81584cd098e122402e84d909aa454a3c9c323224e423437385af2056133426584c7098a122402e84ed09b213548b187930fd2143c3bd86e30e5e45448049153836e0a54116515180524602373c6e721161e4e27684890a0a41ac8b187e90a0e3dac00a879320fe45448a99008a2a31dec371872f0a0e3dac0b1805d002a13642688549033a06d48c38fd68f2736246c5807300de4522373c48900ba13b48c58f6b0a1a41ac18991630fd21dec3bf86e30dce1f643c986f720fe01d403590091e16059c2a080290102133c053851722a20de483a47e986260c923c9c53f0912462c7b5850d20d60c4c02e8015224e423427687930fb20e241de919120ea145c1b084cf0fd2459482e91938cbe159a8c8c4d709a20de41ab516582ce05a4804916520551fa618984ed0fd21b9c3bf8324a3171574244912702e6143c8a7918aa31f133c8c6c7e7101a1f628c5d12709124234276907f00d63c2c013819d1fae462439786e30e4245ac8c2823920554626244907f00ea40242a0816300ba005426c84d1036a461e0f48192a30b058c0138178a2db14fc2b14489891245b28c1c16322ef09040bc517386260cb28acc5410ac51e1e32f85648913122401d8fd7033a3dac286906b005207647854489a2e63dac8ac90090912073c7854489a2b2402401d8fd722ee41ac8b98f6b007a41d41b08517062a00b427683290ef61b8c3c3833f077a13b4283908b06521dfc37387c502ca449c84684d709a6460429f907f072e11540e6905d0cbe0e6c844810d0911460627683290ef61b8c3ec85072116133c8bf85af0cbe40ac8b2905ca2b300ec7eb917720d645cc7b58507211600f483a8361062a449c84684ed0a8245628bfc32922fb159c8bdc77f22f320143f451778a1a06747b551758a1a3daa8b9c03b22e306747eb516f8482197c2ec5127a24e142c7b5819d03523f5c74e803b22d9456e8ad872ea2db136426b801ea2a71364268819d22a5449e2858f6b0a1241ac015831309da449c194916386ba458a893c50b1ed6140c845805d002a058c26c84d10ef61b8c397819d1fae064c0fa81e9224e4022374c6e90ffe17628b5c16309da136426b84d509a236246c58179035206741208e9d1fae08b4115905d007609a40c982a7003e026c0758146a2d306dc39786e30ef60cb28b3c60701c609c28b2c4d909aa0a941165163802a0dbc8b0ce9d22bf030402d514b80ce452a8aec79322b720343bd51518a1a41ac268801d002a456c1b0907506ae0f24286906b0626059c83f91510659456e283908b0a82143483583130a1642348acc3290efe1b9c3f4856722af197c8aac1d720b9454e7eb81f503254546268877b0dc61e4c397805d003600542a481b5071207a41de91511ed6064c02d8fd703363a728a8c77f0dce1fa42858507211a422c2b385630cba166c844849707e9453e02e8505211614fc18b8509211a13b420c84132112420c32e8457226e446c1c5514d8f262034390514b80ca452607580e5028d451e2e4864d0459451630380e30879450e0a78129096e1c5c40e87caa28302442b385630d76199c05a8813102a1bfa89fc1290f76205438c513d8f26203437a45698c8211d22b2c569097e159289dc0ed2273039c0a351378a7e159a89ac64b056d44ce27585990b7a1ad2344c4ad0b2e0f42343c6870d361a22882c17122091e3e3e4878ea23344643975131903a1fca897c80d0f2544b637187869e8f150429f8f46a257203439751238a82448a894c0070006449e2a081b48f5f1ba43d751258a2e0cfa3f2c50d222d1b9637287e48e931ba43a447898dca1e22891c7e70acd44861c4911f8dda1cd288ec56722371e4c88cc80d0fcd445e0b5817a8f3307747b946ed8dda1e623a3c7470e6320143985115816e444e3e887038fee1c0a888c0e1003d037e06f801ea21f036400f510d811e02d2885c04703290c061728300a2130a0c143827b16a5441e1ac83d306b544162e0822aa20305b400c84df032d43fe84882411ed943f61b0836f06d63b0a789d0ff220243f277dcefb1dbe08e47895101a2023e041189038a2071a8c34d81bd057543fe87f823d045e08ec7af5101846608fc7a950fda1fa43fe87f823704823d4287fcf71046a40ba87ecf61204608e4831432786260c9a87dc15505fd) (ReplayFast.packedGroup 6 0x1d943eb517f835e0a8a8b7c5cb0459459633384f70cd1454e18f91e8a29f059c8f05143893e450a892c31322fd064e0b68192a24305b48ef510d829e4632194c313065143ee0b69210904f13fc8b7448989ee1222412c2e522a5208e2539200904300948e1481f80c6448240ec2eb23a1205617991d890270b948d3432d86260cb2407c313233920362a4919e901312848b24805862a44923fbc4ff23051f56365914e8f9317e430e450d8d9a143210fc169043d0c0e172830283e30bac0f841b782ce06da0dac16703690e3618b838c8f7f054488644b9893e12e219dc31506750d0618a834084b70ba412d41f385d607ca0f7c2eb03dd0e2618b83888367059c0d9417982c605e2111c169044508860b482208ef30b9487d42ff85ca0bfa17ec2e505f90bee17282fa88030c64200433d862a0cf219fc315067d0d0e18a834287fb0c641fe43ff86320ffa230c4a108c111962508464878b12941e247098ef21c223bbc7790eed1d963bc87648eb71de43ad47438ef21d0a383c7790e0d04a63ea81288e271f5438947a58faa1e923b5c7d50f7d1c163ea870480271dac00947698ed61da2394c76b0e511bee3b586fa8de71dac37946eb8f921baa37cc7c90df11fd63fb87f48f471fdc3d1473f8fee1cfa3a7c8090e9d1ec640487b08f2320243c840cf902a033a3ffc81510251eee40a87ba8ebf20543af474d902a1d323edc81d0fb51bbe40e86ee8f7320743dc479d903a1e723aec81d0eb91d4640e87508fe31fc43ff47c78fe21f1a3dbc7f10f6d1d9e3f887668f8b20143e24795900a1e5237bc8050ded1ed640787b48e3f203438f46e1901a1b823d4c80d0f511a6641186989037209c34c47e1903e1a623efc8250d311f7641086988fb7206c34c44cf8fba133a3ecc7db099d1c7e3ec84ce8e3b1f84267471b8fbe133a094c71d02511c5e38d81288e131c7c09446ef8e2e04a2067c709019d004e37780128dd71bac00946e18dc2004a386c14f093e12e43e688150e1a47ea912c3c9072d45de0b184f722ed0a7e173829e85430b9c15042a385ce0a8a231c4a108c510ce2518432886b128c21a43c3894a0f0a1e3c4a5078d0e1e18b838687170c5c1c54385862e0e12201c319080512de24f84b6896b127c25a520382aa480a8fac2ef23e915a62548568a3a70bb48e951e3894e478a8eec16d23b946ee25591baa3af0bbc8eb51998a524662911c1532349449e3659126a36b15248da440b8b96102a910c4fb2309451e0b891468e5f0b9c39744cd862a13328abc4a922ad44d6177913483ff0bcc0ff43d1895a0f42238c4a908e10e5e18f839684df0bc4137427385e209ca13ac2f104e90af617782bc856f0bbc15b42b585de0ad20cac16d032906460b68190832f05b40cb422782e2089a115c1710455487e190840a831f05b40c74359863a0d62220c4ab088110fe255843e887b12ac21e426d85e209b2138c2f104e108a60b88228845b05c411641c382de070a1adc31d06b50d5e18e835686a70c741a94355863a0d5221cc4ab087110ee255843a861f0bb418744bd894e12f223cc4a908f111d6254847488e712a42394477895211da905c31d241548161479204a43b142c88b514589564512283c1710a0d459e1789166a42b106c20c92151e79486e2408483166e2cf425491e2a42b485479747198e3204a20c9c4d1241a064a90cc4dd0bd11cae404872a8eab20243aa52179002175a0bdc19109a205ea90ac0252427175c19588018f062002908c03f241245d2907c15b01e5483601d804706f9482e023852906b5482604f809b003d0cae189832aa40f137c00c9174a40b0bc42fe80db04e1480e24f86cb096d480624c84bca207040488151ff81ba47aa8fec14d058647ee07d8112a3f3053c8fbc7d702261c563bc8714a3cf05548f351f58c860ada25dc49f097516362c7858d09d547ce17880db04d947c63e788079012201a8f7c69d0d4a19fa8f6c6cf0ae61a028f5c4ab0c060d2421f51e986fa0f241ad51e7893e1b2c25b915106014796253815b0da212f215cc2ef0571478e0ad84bca3c3150402f84cf036a1f8439bc76b0e6d477e8ed91dd807606528edc5270a461ad28ecc1b9056d475e32182b8a3ab15040b38504a3a71b4c187513182ae03ca39cd1310e71474604781f285770bbc15d51cf85de190c15d51cd8d72174433351cba382471a8e4c5950b2213aa227c423089d471e0b3805f036d47161b783692185441e883837ca3870dbc279832aa38344ac37a51bf8d4a1a6c31251bd8d76199a8ddc0dd0879448618b8549224246d28dcc029065946de17785bd0b820ada8dac16700c606da196c4f9065945a627c85410626059c02f802922d11e0e3e48782a36704ac09a80f2a363142c2f451af8a0619f42f4510b8a52442a8d6c2ed0dba057c18751ab8da61a128d4c58305d6023c0f851a78d7e0bfa8d2c49f0d8e12e28c9c4f72325468e27d854102ce017c8c281b522561c828d0c31d095a12ac1ad519f80c606d23a2c80d0e89132e26581a5033e3cba265cfcf03363d8a12cc2e904b10ca6012832900a6132c3be512785ca449a8cec0250651466e18e804101460d6a8ccc25d2215465e17286c7229e458c8cac76d2323207439c518d893e12e4088918b8f9a462640a870ca30f05648c0c0dd01e518f631f863d09d5)) (q (ReplayFast.packedGroup 6 0x4b6692180b4a5af124492f52d58e261d8a39dc75f0e754b4e241870ca5a308441384b3d878e0f1428b8b3d07154b3e2029144a59b0204965c6fb0f094b263758734a58f1b943be52c5a3c2007a961d22f096d49a63209268a5831dac07e862f0252109c23152bf9fd2066c7bf415d8da2057295ec1bd003d4aee3d887cea5731eec3e652b78602045495ac7130ee94ace04880b2a4ab4a5419548e5a4aa2392151c0fb05451ce62c191630e721682151c2cb05454ac60a3826903fd4ab63818716a50f1b7425e527d8d3a1a9434252718df61fba930c1c303cd49069549222a44f1afc1629280a3bf17fc35a51d18b160f122e2c5c50d692d162c581f096831dd43e984ba967b1bb438d4b378052020a597c55703852c9e20284750d4a10f258ec641091e1a12588c15f16031b444114af5811e160c8ef4ab385a2490252ad243016527f6165928691cf023c05948e591ca0fac93048e594aa27f40a58ab3167a4ab45a288e507ce0f5c2d385a524fa2c7459392710dfa1c0c048879d0fa212e425a868b0d96110c1e38b11165e0ccc24d80dd087e1a948d548e593fa2cf49568b451566239c4728b410d8e4744588820f244e0b0c58081b9239e04d409b810502022cdc23f882504ee09fc57a801f030e09cc957c6ad03fd47465a089fd255a2d1436991d10afa49c28e8c6c7029612e495491d0a55b052c95587d10e0649f45a092992552474458852ab89061af425c52a98fa21c0c3e59191011e160c953c81d034602d294cc2d124f149c6559847b08fe1a143208b36a44f27f45a08b3d0d96052c90d924b08f611fc3ba8773166e1f4c3d287f50c8212ec9389299163a01e41e99226854718c415152a58d7e0c0433492a38ffe1dba913d22725014a863ee929f8f6210d294ec15524351fe63fc85a0a53327f45a08b3d0d8e4a6458e832f07a62c9c2c08091078a16841bf929b8aba0eea94ccb3d24e2110c3528b2f252f10148dd52958e521e12949d11309754a468c886fca51f037c139528d81260f1a938cb3d06ba110c93883f4a4f3053493c528b8c9a11e2944c0f702254a1e07d848323f14a1606d8270a4931604924528381220da41e352818602476405952578b064964928c7fb0b4148f638a88188c7703fc31d82a295672acc9288b3d057e29540a783e7163a082c4fe805124ae2c4492d87750e0a48f293fc5e10cfd49f61f383d7163a2c9c93dc051233949e6241921aa4ef0cbc20f527581b609ca939c03b22e949b61c78472a46348c425c525784122aca928c3eb1565490635f83009567490459e8ab30d6e2d0493686df0cf2495c9285271965e0e3c2028470a4af29540a7832f24ad49be2c083c4a4af0fa41e989fd24ae2c9a936c3091565490655986b7057e1b7458883e524822c72931c52906b149061f683d513fa2c9c0a880512481494e07e8481233f18bc2324ab396822acc8cf82bf14aa498c588814d0d9249643ba87d30e0a498459e921b097611ec23f8b370c82494c4fe926b164e0e3c2388405165e110c1e98b1ca4d702440d480b4a4d30e3c23b526789f6499691086e30acd498e16f8ab2a49b053c9264ab3a33e2d045a286bb057e29549308b3d0906053c25c921b0f962c448c88207040227f45598583033a2072930cb4107ca494292fc38f24bb04143268476a4b30534925c6c9060149060488301247f02d48ecc7050ee9467e8cf8a5524822cf40a7924b08f649544fe925907ce2c74028923f016a02448ec523f829e0afc3818773247e496e3658300a4b32cf40a78b410d8e4944197925907a62c9a92ccb4113fa495e2c08091057e0b7c2be8b1106021dd438287a501660f1403c837f07754956105925396820fa4928c5371639493e2bb85e70cfd492e52a9241167a053c8cf82bf24954936911918b0229492e91f921b8d96486a924c091078949162c08335078d49060ad84bd0932467a3fdc7770ff548fe16f8b1082bb057441147f98ff212ea8d3d1e100b5467e5a28a55234e29548cf8b45057e491458886bf029a0c043ba87d30e0a12e459e9241247e27f405a809107aa2c9a920c051248227f291fc3f3247d491e25c87f98fa61fe2922d19f041248fa921c79d0df94906105923f8a6e2d0291ec7bf040a2aca91dc58b03e548e63d78780a46b0b6411652298c5e118a8fbc0910ddd467e58e91f7233e2d143158a5524522cf435e8483246948de09e80f2a46b127c15f82d9040e08041048b0113fa2acc5a082e701f6488c2c187cb0fb61d742d982a0a46712dc918c669245f1ffc3e6522da44648ae88980b4a3ef47dc588522987ca2c72913c091164d485690a82fea33f467c58891f71639486e18092158eea1f4c25c52118f061c6a900c7370e3947de5a28a55234e1afc0a682bf06021dd43e983e509722cf28cfc1d7233d478601b8039028d47661eb8b26a33f467c5a28b1d14aa469c1f28b3d23b201648f089fca22b445491151e982521f7a8f0c14f057e0b641048b01168203ec8fb9222a3b32d1452a8159234e1e4c07980d923b1477e05985a10e0e1fea8ecc20115ea2acc0c7817f1e72391420d8419242a3cf427e84caa3a3080455951c389fa484a8cfc305163a2c445a28a55233e469e23d921a901318bc404519f84ee2d1435f83e5104a2cf28cec091016946361168274a3071af424184b68ecb) (ReplayFast.packedGroup 6 0x316c00a84db18be4e640e1832b189a1dfc2a0934a96ff29840a184f518924ddc393878316fe4e2c6244b7fa70a0caa5a4c14309ea05cc624817918a24e22530cc49268e050c01180270056317c1d68c3e940f021c107421d80c20e220a1cc49268e281c0a1821d18860084642421d8286281c3f2821c8e8f0a5c3a34a0783b24e540a193a5075a338a10ec21d004a008464f421d98be00a461f417b991a4e0c653414382f6298467183ab05de0bcc62482f10322136c0c78015038605ec5308ccf005a4ddc6748ce3268e310c1b483ad190a017c9c98cd502d20c5428886b302863414277854107320f4410e859b07ce0fbc1f585631692281a10ec16905e60bb410793a907d20fb437a821d232d29865bf81d905de0bcc62482f10322136c0c78015038634e40ed81d705de0bcc62482f10322136c0c78015038634dc64693931a6205a49bb8d3f062a144435586a31aa213bc1d483991a9a1a146a1810d0cc614fc5378a61043614125bfcb7f18924d1c9bb8c7118ca0dc46ee4c7186d20d946384b7f82ce312417982f1032214440c7802d27264ddc0ec81db03ae35c42cd820b07d60f9c1eb8d5b140e0a5c6d78da1193213bc2a0831500be158c5a4c21d0fcd281e17782f105e60bb45038b6f16922afc5c08b7f0b1620748ca87d49ab71aac3518d5a9ae331249c986ab0d460bcc176820f014e0fa41ec83ed232e4eac6adcd5f1922356c6ba83a90d0a35c4086866315154eae0b382f318920bc40c88511031e00b49bb82971b5e368464c84ef0a820c5402f938d0dea0876370821d0e3d465e17782f105e60bb45b78b49157e2e045c18b7f0126465a0bdd3ab02f631229d6c19109a2445a9d5c2ef05e63124178819109b6063c00a81c30a2213cc9bb934727320cac3be86e50f0a1bec1768c43199e06ac66c93a90b3614ec3058292a7530bcc176820f014e021c9c68c84a74f0a5c69c53a58056009462153a389c6070a9d0c78f0e354e7e2a4920123694e768ad832aa73744ac0db539986c20dbc632417b82da0bc4179817aa4ab00ac92a5395a68e31226e9c4e30bd1314617782ed269231446718d5f272a08d46e9939b1b3131469a48c5119aa4e6466c939718a233e49bb8ce9268e310c018802506c2145c9ce877b082a44b4679842306814e6617782ed046608bc684939b19b93146628823527314e769bb832b06da47129ccd34727314e6e33e82e0a73306a40ef8c5a98a34d240d4934718a14e5e17882ed1a294e5667182391abd4e4e17782f105e608a426e8190a7230bc41798cd5031e00ec0d48c50a70b0d841b79384a71f01a40e1538d80be02029c5d34718bd4e269a38c7aa70f1dec1955385a68e31929c1c2ef05e64e062ac807503854dfe2a0871ea6fb15241c4537b868210043d7878ca6f316e438f537785e20bcc9bac529008e065a6c9cd930c2a184470f4d939b12183c6c9537389f605e43719136a61f01849878082a6e345cc6888784a6df4ad40895255a4aa05e219dc51706754db601e8358a6d7018c2a4838aa6d3018404153678b9608a29b2d35b01011d1e0018005036e1d1c111536385862c0a9b0c05f01054d7e14b935d8a82471a9adc6f70e454d661b6832a948b291c52282c514ad4d5e30788e4a6ab0da428b803106814d4e35186b10c494c5e0159316a6a316e40668400a69f1884472534d8fe21c929a5d17905de0bb42b38d198ca20b8268acd190525312668a80ef189133262d785d6989333246244d2d89fe16bc401c5d7100634463948178999334440d48cc89a2b345468881a71991344690e8d111a5a0bc41768d1911ca0a4c3088d149a331a8c358861c9a234d2468882ef05e20bb49a58cc9046208e411a8d151a5a346414985e305c14d2e9a48d110d460bc435882ed243a34b41198d150c3a0a4a9a4c2ef05e2089a9a3c2f105e64d1601d818ea687160c2d05341859e204a99fc2e70c621f6a99ed33d160a0b1457d533d85920b3c5b7533b858a035c2fa821304f2096440987510ed94a060a89280a673292458f82cb15f517162e485c4a66f18c433453358bc2179c8e4533382b6037425e869d087d474604991d0a5d31ebc26752ab88fa18bc35e814f25560b4c97452f782a6024497b84baa66304143268474a65f1b342f18620a5d71af4975532d8dae1882995c095012e007a8ecd1d906054ca607d86310541473e16e91cea64f181413a53258d7a11f425c53238dae4c8624b84bca567054c959531f82a612ea98ec5f501ae096a98dc48302294c66394871ca62f1404195522fa45e19aa98ac5810b4111e62068478a627183c30a9092983b3074989844517d611f45fc53139502120c5f24c1d8892110c608847d183911060718440a62317b430b530f89020e2a400c8010ba94b8606b92e0a61b089c789530b8ebe1dba92dc15524b54c26048814b25564c1e88980b2a60b06e415d5303a55a02ca980c40508794bfe28185e8a5fb053c95552d5a5aa044a97dc22d228e172c23a52f98d4a451c13852f7878a4bd63d187d0a5e7180411652f184260a82973c0d725cd4bbe071843ea5db037421f52eb896e4ba69178666a5cf128c17385f504264b9612c875b8eb6206a56ec091011e2b72918c6bd24614b8e190831f08e54b862fa8258a5bf1f2c25c52dd872a040c23b529fa53e1e8296dc7090f4d))) (q (q (ReplayFast.packedGroup 6 0x318c1b881a31a3e482c6db837d17b22fc45f58be307820efc25984b108b61164215842923d134ce5768c791bd234cc308860f1b1601e40778c75035233f40ed83ba9a6713146994df5895612b4693920b1bc137a66f485190a2e35a26f4ce231a6618546cb841f1ae6135488b8d0d1bc703bc0d48c829b4703bc1be44c589e6131428c85171ad2107c01484ab095212b4190840b22e61e043f885d50bae19743308de32416368c6f28d6703ca08e46764de39a56346c68981e5047233326b4c4ab095a34bc9058de89a6700a42798313095612a46998dfd22e61dec8978d69083e0c842058d7902d21c7c29f85491c5a072c6ab4a8f894e12b41c08c0908fe2a3a6b9c4ab0952487a6b4c4ab0952131c2d48b49243e383a699c02909e645cc3bd87810fe2107c0e9c4f3062612ac25483210816487c2d484d50baa175c32e8661222e35cc0b182390e3e35dc6b48d5d0a92074c6994d7389e60c4c6788d0719ae33840b4871f0a92074c6694c7995da12ac2548e2909e237d463c8dcb1bc6381c190840b1ae6385490f85af06d6183c26a92130472445c6814de395da31e41fb841e98f338a435086af0826381c30e8e150c1e46bc1b8836518f24ee46f151af895612b48c284231bc6482c9dc8d29034631e28c2c4ab065e2f8a6facdad0002001401480211b9631e420993b91c0e38546f185ad08460d949bd4dad895612b428c85171a52482c6f14c5f89ea461261ac45710152bb620e8c35083a10546d68c5f00be059c5768e151c0e37d46e583190a9213cc01491730ef61e1489587a927964eac6b980cd0b721004009871f084600b428891a11bc52bb620e84151b5a317c02f816702761aa435086af15da37b46f88dbb09e600a48b9877b0f0a1ea49e784c727a235a42e093ab057607948d78cf10c4a09dc0ce93cca7a310546f683191be212ac25680cd0802004c211802d1bb20d549058d23005e0de463553cf8f5244ac18c805f02ce4f2c9d58d69019a16e420080130e3e108c016851123423762576c54915da370422b8b490f361e5c39b87af1016358c9e593aa95db1524279802922e61dec895912f16924f2c9d58d6b279e33dc576867d034e0b841828d86a79f07946d4829723694f2e14a91c698bf1aa4255813b095a34f46a28d471a96353c279802908ae45cc3bd87850efe44bc3d486fb22f22d244058c5f098e34cc6a983fd0b8208b421182bb1a8207949058cd3033a343a6d6c41d00f2072c1dd4c3580f20eea576c02709ea1dec3c2912f0f521bec3948aed034e06740d493cf00c2020c9e58dad1b52115c61a53cf9b4e08d49e64c358b9a202c61a93cd9a4636146b4825d220930d64058061070e020c1c58081098e052c0488403018e032c61a93cb821a4f2663c80ef1b1930d624e8c35048e1d3438c53c78f0a1bec04153c5a6c24b2c19653c3898e0e2a9e0c0350a3e0cfa9dfc53f0f5a1ebc3ca87810716000c19653bd807a46829dcc4ab095a4ee29ddd399083d4ee601e837706a94ede197844717cd4ed6271921ea767075c34253b1895212b49d7c0750ab20e5a9d5c5c1045910be218842f27530f041df91e8a74b1fc42ea52a3a54619929ccc4ab09524e0a9cac4ab095212b41a9835509b600541cb5391828204cc02c80f2968b024c5a2538f889a4e2e3da877ca7131b2417e537782aa1b2c317847d059e4d049a5d2a30ccd31069a59377243a310464b534b996e1a843578cc70c3a183c9a55385895612a42d485ad243e32ba9a5c8e5270a3274120934aa70b4ddc64b81e5188332240d480ef18814e0e190840aa6ef069c9a5c1db19114c3e652920b19154ade25584ad06ba0dbc1b08c41194a498e01e83548cd71af433552278c9a041415d51978a7e31a627c8c689bbb011c9314daf8daa1892313c6cf0c4d2d260308b489aeb0974113400d880200341a04d718c8211c26adc3bd1a99354603080809a9b018429f83889a8709740ca4d3184ba08aa684c35f06551106303844099ff018429f911d071133ce01380231c711d160de81010569088e066823504461d140bc4cefa47245ca66ec19d028533561b5832a987f03bc61f4c858d9612e263bc50115db00ac0bc47458e8a1c82533c14d256d202e06685b90805153e3bb880a874f4d246428c7719ba335435586a305e20bb457682371a120e9c164829704260b046678b550a9e106c34243a799ba08dc68486ab05de1a8c098813905da105420d8cf308ea33fc25e8cef17261a141d38b75059a299a677c2ef05da0b3c1698a6297272e4c5ca847f14dd2bb61778c7719ba4d2466a8c850392333c14b82f115da050c179817f154d33a63f887ea994f1b1430b880b0eee0c0a33dc6c506050e9e33d83a719fe115c6774c7783ba3212638c08f02a2489a634d17322f6158a413c827269a45da632c32b189348e42004b7f89461002530c6110bad02f605e805a8a9f0bbc179854f271d050e9a48a61028605cc9c88c48891315042444b4988ae0e2a530cb49075a31249a38b7f169229840a184f5035230fc63281790472107463f4c658e4645e439386f90e4244bc5a483a9073229840a184f518ee31a462fd1370a7e4c3a628c2f305da083a5bfcb7f028631249a381a918f52dfe1d58b49828606a4530814309ea31249bb82ef05e20bcc5bf8179169208d40c78191268e) (ReplayFast.packedGroup 6 0x445a06ac0d50dda30ea627c4ab095a146428b8d1a987706a40d38c7d01de364261bc35d272a37941b28e1c935b1e1437d938c8ddb1bb42a08007004e13d44d693610df61e143f785630352069c29b832b073231aa4d6c00701aa1bb461b8541004e13d40b184a7095212b41cd83991876158c2b3859b189e1c84393912b0df21e0c9ae938d052a029c1fa835d0656372c25884890902120c6eb89ad27561c7c59982191ac5313e2a0802709ea058c91081a9034e14dc2978c6b06260cac3bd912b0e3e4d7431582190b9e03ec15082470e9e1d8261dc02709ea1fb43c181a9034e45cc6354c25984a11fc6154c37a76205cc03c82bf03cd1bb600393b1034e34d40d480ef189d03561ce800680674b1c1954011a78e45ca003c011081e035461d84ef000e00cc376853f19aa10646958d0d19ce30dc67e836b224a197c0e38ce09a571abc350861d187614fc00384ef081e12ac25681631a8a06a4695819d18de320c6258c6318ea482c307836b18ce0df42118be29a8b0c5c39087270f0645cc6e08dd7096216b438f4d2b8096058c61d853f00c20c5c00384ef08f648840d38c6b22e6465c3bd87850efe14dc297912f0e3e1bec8bc91251a9a0e2c6a880830c5e173c0a582d32281335620d801098d7318c0778d808ddb1bb46784c3d86de203a376c6ed035231aa376c0ef034e3612019c01101aa30ec277840f08361bb400880d5187614fc030840f083234ac66a800709de11ec24e91730ef61e143bf912f0df645e46a6838b1aa2020c2b185670122052c07e859d0b3e18bc05a86fd0dfe1e743dc9189078e118c08985170cbe30f4217803299ab13bc6dd84b11b820c5c90e8cd49a57004406a84191876103c69583171a8a370420d84b109de33566eb85ad03ae07146ce8cd51a79351600880d5187614fc030804b000e13bc23d84a7095a0dbc40791250ef61e143bf912f0df645e46a6838b1aa2020c2b180fd014e02ac054859b0b3a106c1fa837d06660f1c3cf91890226197c0d18d689a5713bc20786ed9bda1bb418c921d03ae07146fe8da71a8a16b466ac65f23a9001e0148007083236ea003c027005230ec003841919cd001e29f8009000e13bc20784190962370490e8dd70b5a141432f81d71b3930ee61d8029004e37443f28d06987737e4030840f1c1630ec63e8419083633546e88e2d1c3a1e143c084f30b5a183c37d87f10106175c2ea81a905a6341c0eb8db0987737e461d877b19ab10646e884f322e530ee0308317081e382c6f48cd5007634ac0b286e1019a35dc07781410d5e09cc882822b1876135488b8d069bd300b466ac0ef1b22103c7058e1d0c2a030402d835d06f60de46e88de509e633546bac7810f6e113a68dcde5241634aa61dcd910d421abc716861f08bf184411f88e481ab004420c8d1b08be03542798d7488bf00a46ba40d58022346c6f48785083230ec3bd8d750f021fc43d481db0df6106c189840f08f6127466b8d0d19ee30c46788169019a16e4405806108be004c20080830102023406a814b0dde33f4385860f022608dc2eb4de99a3610648b98d7583b6339a68dc40f0836346c0d381a91b2e03bc6414d1b804e13d461d8d1b22e61e143948c5f048208e40ef8d5c9a3713d40b18c3b083236ec6e084b11ac60c5c2dc823918be1c8438f8549039634f261dc4190d5204ec9cc841b03b6072c0ef82bb186e058c27a802718761c84393878322e636ec6eb8dc1096234f418b85ad18f3152438f4c3b9876069c0ce8d971aea34ba61dcc5f034e067412082271af6097468d4c37895612b46738d0d19ee33c4669831309e600a42d6917302ce15243bd871f15db146428b89b5999a482c676445b82aa1b2c181915124050efe965832a806700a4279836106561dec8978d4d07821e1437d912d00c212741a080310066020c0a592ad016900465768c79077e30dc00884130d421abc30e845b082626d422b8c3b065e2d9261dc37106ca31bc9dc8dda936b129c25584a9183e3044197844316c9116e24e84a91876388c7018457136a46bc22d401198f22bb41df8c37082637a4278860f1c0616b40084df5835233f2008d2131bea146400852138a2e004600891af8a7e0eac70e4de9894e12ac2548e231c1e115c6f493b7181d37a625584a9088a11241978bdc9a6734cc308860f1b1534ce71186151b2d30de6fe8d33186e183c6f84d338d421abc30e4c379be20cbc5b2837106ca31ac9dc8dd896cb129c2548a8f97d61c6e5f8847f15111bb625584ad0a32145c691920b1bb1196e96d83c4801b131c261800c8cab0fec19c86e08a2b02440a98513a52602d2008c457062e2d243cb86ed0f5e1c6c0088402896312ac25685190a2e347c9058db688b7115c2d684f1062e2d243cb86ed0fe21ebc38d85d507fa100c28985150a2e195432d80d325410efe63c8aed0d421abc30e8d331b76375c6e3860f077e116c68f84b11a3e050425586af095226dc20f840b1ac609d40778b65049e3602258c4571b8235cc26a819d0961116e6eb8dc70c1e13c418b84ab095212b49058db70a2e116c22b8dc10642102c6b98d63151e16a426a81690e3e1ff42eb82390963445c673445b828212ac35784a9136e107c2058d7309ba03bc13891dc88b3116c22c91e8877f375c6e3860f186e1abc350861d094e12ac24e84a9095a)) (q (ReplayFast.packedGroup 6 0x64c0038c9d09e601a42968821192632bc64485b9019a108c0158c649043002c20a80690a5a1f8c0c98c9d09e60c541998aed10420df41cf8b6502c600ac195877b01de069c6c38d851ab2364429f937896cb0c5466b8cf71a0e33c40b484230b72033429f8c7c9043001c0c980690a5a0c545b280ef184a335c67b8821084616e40668c48984b13cc015832b0ef61ea40d48c6f18aa2f8e211935090432084623400b8326001c000910504ba002c64481a7192d002e034852d193a064c3f18001220a097420a8be309e62bb41cf8c2519b6361c6c88d850056108c29f832b0ef644b4897834100160e2c22b841b1b1930960348193082a0004882825d073e2f8c35786a10c4a069c67b8cf1184a115c20d8d0296cb1abc35086250a5a2d945f1ccfd034e362a5b2c4ab09522d9430a8d87192e108c1cf83b117ba361422b8d8c96cb12ac5f18423195e2d941d88e068d23118c34886ee993b371c034852d0666001c0c98ca319ce10546e084230836372c6528c9d06f9329625584a917ba115c1cf8dba993b03bc0d38d80991f17042f44c8b860a102a000c0011a4d074e37792de801b103430e400180d20d946478c9d1a3e13cc000800d06561dec3c087f103a531e62408a9283a72bb420784151a5234bc63c81d2801b00ac0c98ccc8003327468f84f300d20d945768d25084600343d587af0f121e041a08001065500366928c8b00d232742118d1f09e6323c691836515da1fa43bd912d225e0d04006800b0716115c1d88d28993b01a41b286a10d5e104c20e8d250c3a31e42119184991f0e7c645c007191531f6974840098f334bc3078d26986f0c141494a618372473a034c069032626d625584ad136901a603481a918cd102e12e829280d307540348cbb19d901a690e806883ab0de461b40699956138426f84db15da12ac2568d6909e2102c0ea920b277200f461b8d1f06ba0c4c003819318fa333403581630056007c691832b00d21dec63c8d0e881712ac25485ad0b5e32742058ca483ab064c67681631ad213c465584dd09b62bb4530800718fa35cc0358c9d1bb20c6438f85490a7e35040ea8de494c31ff469084f11956137466a80ef14c2323a66ac239047e32946988c8e9977069c65d4caba77a32ac660c19319d932ae6608cab1949334e01584f522e533069de8d2100760504357821101de09c40ca4cbb81de323a655ccab034e323a655d3bd1955329625584ad194932ae690803b1a852bb665585170a32064c57681a901de319a655c5190a2e323c0c981a715d932966b3920b1a25327625584ad1a4a482c6ed4c67895612b4633920b1895323e25584ad1b06482c68b4c7d895612b49874c6b833a06a46254c4184824d5a576c4ab095a2bb261bc4ab095a498a612c4ab095218544d0c42318211f8e00381e1188101ae25484ad00d60e5a0c9c1d9032514b61b283611b8d064e296847b000e1a8425384ab0d5e103c6578c41198213bc4d08277186e329490e8cc7270a10646128ca30c3a32dc64592b70c1e108c88b87e3182a2f8c0c9859f104a08045dc4c379882330425684ab2416322c612c4ef081e32bc18c84190836328c66392b7270a30943bd87e8984b14640b284ef1849268664b89a10342322a612c71f101614fc64793b1195528a629f871e9343325c2078caf08f61a8425384ab0d5e12b49058ca5243a187c6638611134210646518cb7256e108c5f18c1506fa06ac0608a291727054c88a49a1a43a331c9c28611095a12ac9058ca51882330427787e38a2e103c6578319095610646518cb7256e108c29d89a10fc644b43d4800d0e3d202e0b384ef26fd14b635486a103b64ecc0ed80070a5a076465d8cc10cc6075c64e452d800e14b2376c22b057914b635484a7027612a40ec81c503ae32ec15d8c8f193a2e4c14b8c9309631bb411640d5984a2a8a003c007073a30dc06a8007276212c4669839b1a0614b4673841319ee33f4405841d1a19202e277860f0b5a12246748c3a8a5b33f46278d0d0052150402f84ef06d6449419591690ef61e1414a87a90df64eac0418cd70902202c20a8cf6898b157c29d44b1986e001c1cd87e5276214b42588d4b1a7a00a46a784ef06d60cac3c087f1098a30ec90e8d56987719742ea44c58b5235cc6a3921d0b5a1312258c7e5276212c42d48d7318d6487426249d3852a45a2262ce23187638a2258c52d0fca13bc35486a10d5e487433f861d096231f42628dac896315040b384ef0962372c6eb865d13a6141263ec3130a82059c63e4c6b8a82059c2778c6b0626313c6d68e070b5a31f690891b898d715040b384ef1b8212c46358dca8a5b1f942964c6b863219742d685048a5b4ec4296860f1a96371c70a8c4f862612248bd91b88a5b4ec46278d4b1b8e388c014852d06ba0d849ca8de08a5b150430584ef224a14b432885a92361313e627921d1c51313e9d8921d187514b62a0816709de0c4c195877b0efe1c7c8bc852d0ac530ee2778dd71aae00a41b58541224a198c0eb8db4986f30dc27984f1189e374261bc0d51a0e30dc0148c6a986f001c06a8d07186e30ec1958c6b8fca3742627c41d1c5930ee6838c3b243a38b261dc77b1876382c18c93b11aa6059c61b8c4f095212b42d6871f0a7a0e5c00a877b0f5244b488b84d12342379400684231c3930ee6b986ed89aa) (q (ReplayFast.packedGroup 6 0x67472b544b833a38c2a24c1a31db5511e0d18f38a88b068c799544383463cea94acc77252a4c5aa20c7f10e6550fea1e8e611c8a06847254e61834e3982a1ec1ab0352068c795543b8a4645d2730c19d1cc13a262d685af1d1150e63bd912f071550de79781a31c9d39760ce8e5c8bb316b42ec5435a86639340ce8e62a86706a40d18f2ca8530b0ca14543182e247d4083542f9fae068c74e542d834606a4793542ba21e03caa14c0fb14cd509e07e847f18495096448847f1361508e3648302a8431b242d0541f9682449a3fcc6c70ff150760aa91518d9612ec8a8925aa8370c7418d837ca83318bc07e848108c5505e07a810e8ecb4bf43b282a2a82b505416282d114d9505655282c31731504e2818c8ea82308ac15b52dfa5864b7a6e8c6c3088a3744410540f93b22862a06c22b09ce443aa05c135027a01dc88745ef8bde048609082a0a813286416989eea80f084c3f0875f1a9527664ec89db05962812a02c2c7059229fa56dc091011e2b6aa01c2d323992e561698b9493b30b1416889d88a9f153c988532182b64c82a00c47d14ed4ffe0aa84baa7fb0b7c9fdc57d235515e62bc84ea815f02bc25c448f891e19fa1a1c03506854fe635e8d22a7ef4fdc16782d113ad4fde4f382cd13fd4fd61a68048a7e70b2453253f18a8236ea93fc6a70d3e49fa9f7d07506c241aa9f6c2c716f54fae1638b6ea7d306f403b53e7858a29929dbd3b7161e2de41638a7aa7cb1b0c3628bc4a7c711fc5e04097812e01229f0ca4f14a211f452b5041a1ae08e482053df86d60dc475253dd85a62f3a9edd09906de3ab29ecc52106a54f5e53f847f17851d36121874d0edd4f4e87183691da129be16082cd059e29ba9e8d3d327a24f5c2228964a7a74f4c4e153d788924f429eac44315294f4e4d2844312ed4f464cd844712d54f3e224844517394f365e3844317714f2e2f38c7ca56b0534166930f256a043a9e3c2cd059e2a929dec2cd058229b29dbd3b314a60b0c57f53b3859a0b0453550e9859a0b3c55150d9a1b20d8487453b190fe0b3446651b18b8246c2032c06700ca051a9cfc2a7044d4e6610992e098334e6460c844317e94e66224844517c14e56190831b083d4e1e1b78e3ca70b184487b537f82de05c449e8e2d12294dee2488470a3af04ac8eb537981fa04a28e6c62f090203f48e6537188fe03f48a15215890648546d8535982fe4c729a3c7a50ee94ca619a84bb25ea4a3298dc01706ad4c3e0a682cd05fd48f626e84e30b314736089923d23994bbe203843c8c2f1ae40a78616881310241c78470a5d305b40b8826e8c2f0b4c24185d10c2e12da96acd4b059603ec96a52dfa5a613aa96dc407087a10e40708356a5a70c8418e8438a58f05c419085cb09d54b0e20391baa56f101c8a252ad85064d02950c0a5028d4a7e0a789da8d1b125423b46178f9e1f3440387ff0c2e1a348e65213a42612d28e2c09301ae4712949c62f01fa199c91e8112a38b0cd42fa91c4a50f1d5412c52838e0a1d8a92bc6c30975493e07182748cd74b0c335443381ae10ca917c48325fa0b4c917521b8d3e1ab430e51f9a3f212e290ad18b096d484e8c58b64a4071ffc33551d585b608b23adc2e90bea1d6c98e51c5a53e0f1a8dcc13504e946be3659214a3431b1c25d4e1da38a38728c2c02b22e5194e32987da8687147c1a1516381c609ca8a0c023005639d2057d113015d3b1e0a68de585a2204a08dc7bb0edd04666f28ed31d8e0d7c75e4117822e046c08c5125892e328a890c48325fa462c08c4da78d7a369a88ad2c70fd143f60218194a1f345bc13a50c7892a19fa716c105057938a602391749bf3010c6fc4e1da1fa3ae270acec906c23afa705c2a70459381e2488405083d380e35c85d10c2d37f610882449bf3098c0ca4df19be237e4727835f1ca137e61b3836d1f05376e0aa8dda9be339547c483631f2937b63bd912d068137a619a84349bcb0da41b790c69bb71b2c5a087789bb3184487c4dd1a3e212ea0fec1fd0b31088e2dc82229b970c5c9cf4dbb89f2449261dc4f7187534260148d089b63053c98d4dad8d92495a6d3c2c925a536769a391209b1b13e43f44ced829e33b2655c1531955312623f8c488c4f0bbc3134d77805245ca6b7c4f9226d355e24d924e91cf05444734d5382a6486a6a7c2eb22c533ce0158cf29a970b2c9944ab3829a2aca6a3c49524d135160ad91809a830c4c8dc480d82ce20323bcc6cb0ef134be6978d41125a0b0c44c4d41858a0b4443a4d2f922a25741658878987b13cc61e4c9d8a023272695c05f0a8206d2694c4fd26b1349e30392ee8bdf17bc12c4d258372489a691c4b925ea0f1a690c04506a9346e02081469a2f02441e14d13a43a4e5a687c13b027233c62e2822c99db11fc25b4821888a208266ac7c50f59333672a8e8b046a3ab2517cae5011e28ba65dc2c10586294265bc213048d32be2c080910eea1c143d29283016932ae0479307244520963658824994b02442c083c69947057c9434c9d80564dc263ec69f0d4e19fa632c6cd0c39312607e8b64984b053c0894b65829e0452410c6c3262101ae25384a917ce2a0c2418bec80171074034831515da14b464e84f3000e064c3f184150016208465b8cfd1c3a380c6b78163005616e4035871f270d01ae29e853f00d637c2410c00b082a) (ReplayFast.packedGroup 6 0x1a8c1768e110d0619845818b130586295a0e7c0c9083a03120c2c061021a020a064c0c91c32076c0648e1903be36ac67c93491ada08d464e40c981924d246b640c98192337496c40c9839e35246598def19f237fc6d5805f0052150427c831302860bbc17680c922564d7469581851a3249920c2c1650432085c38f81850dc1032617782ed0fce03226ffd35f046a44ac39092209bdf32cc0e78d4903ae36ac14b916883a3075c6d541cf83a200a40158cb3039e33e20e8c1c71b560bcc17793811bde074470f84f9039232cc6ff81c519f137fe030853f046a488493287270df2020c1658415044637fa0e8c4f906260bbc17991df1a924e046f7853f03a232cc6a0877b028605949a48d6d0b5e146438f41d183a2073c6d594d119f1477e8ef92cb1bfd477e9d391df19654e9e627840f1c21477e8ef92d983b233e2965d1df19f24d246b685af019a4b2c6a081d919654b2e2a084f90626050c0b2877b22561c7c0ec8cb300be34ac0c280290dc1477e17782f1193a08e41138d6c9b9b12ac8ef40b79b4e2392058c0b1023e02da6ccc6bf01fa12045334d7d81224b646524d5f89724ae42324d398c8646aa2f7c2c90bdd338e1449126993f05fc0478583103a30e694880b4968f0a3455ec5fd0c492ade356943b04e501fe965807e8e9305bc0b581e68e674b4c995814685f305bca4c42f7a28a442a171cd271c52458a110c285059e1744123421f8bfa09c2062c0c519ba338a064c2e10ca24f22062d3491abe2adc61c814305de0b8c17882ed1a2635f412781d9193e075c0ed81c5157a36646e68d39168e08bc9af82f705f207b40f587330e92087c11080c9018a16dc2d991e8956f344c55b93491abe2af60eb81c5274e366255bcd7d05de0bc417982ed156e09fc55e4d0f81b60bc435a82750562343a8e2c58b23894f262a085669a074f240c98d02a6ab108c9aa53c9834e06a49e4466b8d7a19aa3a5c5ad080517be13e82130c6217442f7874b196d17be3a8875d0bdd539e241814f25d5390e2f285df09d538ce7198e43047238baa72c49525b9538e081801ea9c3082417042b9820a193415c54df852253760ac830ea9b720643bb8300a9b30a44107537b87264dea945c10525151916322864909d5176627f866104821762a6bc4fd1aed53560fa8e28a9a700a4a5f915d065553461208c9ca99f009c3fb54cd894a128403185490719532e25284a10946127c607834518091f0e1c287c30909529e36a94a6a9931f9c89b54bf894a1284a5f54c7881e32b2a62c5ad0942128c1fe4cd58942128c2d6848519aa0ff2242c4a1093e1212a61c4a1094616b4a61832c890b197424254c3a4720ff2a60c7b70f190e1625284a10a7e0e1219dc4a509460cea715c1db1c5552fe03083868f8744bc3e154bd8bf646eaa5dc1d91989015602a9130a57714fc1c54435a3424aec21a54b98dae478aa45c093291552de88b84d124e548060b39200a35f05548d7500f85e217f435a4357808e0d5a73ad00f06d239d277fcee904723bfa1abc52906ad52d6301843e900713fc40154b38b8e170c35a54b18b7a16ec35a454f82a21b142a7830288131914204523b812648ea6c5c2d1284d36266c58d89028d52be2c5817f1039507e365941ea95b46243b782faa9571b24a0fc155283d15e62fc85f709d515b62b68578a3b305448ec40e38c0e038aa54c28f24e9529e2fd861ca3b3476405a54a58d8e4c7aa51c6cd0cfd17762ee8c64a94317ec21f549f85a2299aa4ec35327b2526e29286b4a91b4cf4a46549982da07faa4bc01700b552560a8944ca55f4abc13a549387da083aa48c04106a9523e0a88300a6b74d6c9b0548d974e0b045c3548b8b164744a3f81f2a9134764059531b89c24c6aa43c581289937a62f684471bd150360b880db2819096601e805a82431dc43b687550eba048412c50f98d361a9431040e381c6349c8a28e2921f152160ac82df23a5520e35294818bc631925a0c6c502aa449c2248b40a8ff1e943a052518d92494417e50e786d2439aa3eca7316e20b2c5d9547b8d8e1af45e6547994f22f242408bbc9a132fcc5d082d11509154e27c8d0883fb154c0fe52ef8bfe4bba9f2c6c127c9208e0ad8822a51b162c9464d29804a34a2961c5ff2585458e30391629c5314a4714445989421162217c4a5085d4b0625092c08cb7129432d4655862a195239cc2eb0e714ac617992b0a20f506c8835475a8ea0a041448b4ea8ef45c47b5547596b609fc5d254738a6a14e4a38cbef17d211fc543546f834e068479b546d8d8612daa35d17b0fd126b64d6832aa8d306840d38f38a8cf3f740ce8f70a8cb3f640ce8f6ca69b3fa40ce8f7e8bb74d342ed543b807650ea23ac13508e9518e3e2877ea8c301cc2358106a8bf3f7c0ce8f729fe306747f8545d9de6067477054479fda06747c54e699cd206a4a23545b9762474456654598a460642a2bcfcd1d26066c7b052018a92480440652478d8e491c2d047fb8ff6508a0fec52303f9401629f8541200939ae0d581a11cd55156a2b8f6f28aa3962a2bd45728aa066473554579d42066c7ed5455834a067c79d54539cce067472a5443a88639640ce8e6aa88706a4a2154519d26513e0d18fcca7bf14841e68598a7b74f7c9ed544d8ff6492a71dc3611c751fee3fd9420a6fb018c9be4e699cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x13e41df424f86360c7470e824e888344ac8da43f3a73a34aa127c31b114e093c75c81a91f11093ea0d88a7119a139c18f832112623e6c7cf83f311f208ac7ad82131236115c7d1824f1ed611047bd830508b60472220cf5b046e106c7d3424f84f2093ca8391011e6d0fcea0d88a7126220c446683f305061e4c08e43f38642229c18d83f30b9a107c220847b08b7116c24b896a87e7229c1f993b10883541c90381a31e6d0fce4538f6b119a3dec182811d04961d3c22087711096496c9c4896b07e625ca220c31d064211044b2828f0a9e25da498c8a7035220c6a0d88cd09ce0c7c1908ecd1d96395441888f904563a2c11c8213126a3b52418ce5512723a7428089312836233418d831f1062333474582391daa07740ef894188360eea418d41b063a0c842208965063e3b2c7668ec31062139c188825d045a399c14a803512360fec195877b225a1b841c193c092730c7c76583211d9a506c46684e7047e08c476a8e8b045a0a5449ac91b08ae106c7684931804a00ac72a491789f2158c8bd880e914f135c88b488385be1a0a43dc8831566264a424c45726d515c6031854928710476a83831d0642229c175811d12be15c442489491262544c43d814f2a5e54b41ec88cb122e0fbc49a894112a211fc3639329228624e4068843a926315c41f48930922f04744af88cb128203f443d48cb892a546a424c571023a05744af4571aa0e083c08e895f0ae21b3c424849b2a3654a41f5894100f225241f381531262544c43d80fd08fe484c15f86850c86245c16388ca823b047443d4de9811e25660a980b291eb1094231475f82a64c1c25c448d8b06491a08ed4a9129204740a583ed1091047608e913f12b21ae4a84952d2a0e229c175950f295225246f487e10ebe352c108881b01f654bc18f83210e120344a93893901ae23d48cf8941091a11c4352920704e9467ea8388a705d644fc4ac950f0d725424a9694a9129237a440d811d01f654bc384952712721f7c3b5831d0902118c9608431092e438a6f4c4a52a610476969919f023a54cc89f89590d7254b4a8388a705d65424a878321063e245c945894109421f743d894a9129237a4a8b519faa665424190831f122e4a2c4a0848101fa44fc4ac86b92a1e541c45382eb2a5a12843ef876b08c6467c3d2881b2a5e1c24a9392651271549e0689526aa6752a44a4953187aa24d2a84c31f064218c4a8454a9aa5a44fc4ac86b92a1e541c45382eb063e0c8424f814f090652a425b87cb0fa61f7c99f9508aa5b541c45385830b1625441eb8934a9531114969d50d127144fea979507114e0baca958949093e1af40a7848325a624e4a96894101fa18bca549513258224c41e989350b161f7c212842d227e118aa54d2d31272541c45382eb26e2035c47a85fd240e52a2a97d507114e023c049884907b224d2a96d52b12920c7c190928b122e369c465552b8dae4c82792d5191e4a226aa83c2032a0d54a618d831f0775549e18e83210875246e18f832112364a2c4b3544983525122a92c55d0b41548ea9189c30d8e272aa91c6c10d8626faa90d4432a3f39a43319434aa0f0804a834f259e4a271aa8ec69b08e13c9623f89ba9dff3bfc792551b863e0c846b847f98b021fe24fec9fd25f95466a8c8481090626baa8cc88f08fa222aa87c31d2a1d541e1029506aa270c84224844312b252f449c550d863a0c84a85c0dd08754b4e2fd92d2aa0f541449a89511092544c4af950b2a0e54344a4551787ca24c2a85d50b10920c6c18e9516aa27542c424831b063a544ca8bc05106fa24c2a8ac6d11045544e4a89505126a0244a89894912a254361f285371261542e4a888492a0a24d404880190096016ca86895f2a16544e0a980b50e061f44911847b0a6a2564a88c5e32729543e2f585ed25da24e2a86d5052a1a24d2a82c5972a09543602595072a170f944a45509922e18bc9458940aa0f02440a980b50e061f4497e887aaa0b0c7418f80a307a1540e0778622a18b0da48625291a5664a445a2468981461a22a80c2411eb54d8e16881ce94df073c5379362a9ff29c45d394fd8eca2dba985d30b1d8d53ee292860726d953e614591f2a7d304049f454f7829e11fc8fc5337858a4cda918c483029e48c2a7ac073072d480e29285fb26d937962418de505a2480c3b7454b8a96153435a54f38b16348a950c065254153c611f823b217153be2bd856f09d553b62fe932e9ba7134c6e954eb892a15a2a74c6ad0d3e1892a6fc4f509e613bc7c654d18c223e9a5a3c6d9168d52661698b7ca59b350401492cca87717f413a53a78c1e3dc29bcc5fb08794b660dc81fea59703f40e852b98122110c92292f529494996175842f2519495e0a7847f09712bbe1408aeea49f054c92b51df8c0e493a17bc2f72415446623381069c3f07140ff4e1986660df2708c01500b537fe01d915e9bdf0f241ab40cf819e1c626d5c5ad100535b600a915e9a3302440a682e5094a508c3ba93791a3135262fe94a89a331dcc3fa87750f4a1c143648151262a160404884ef078a02cc29f807b0ace33e688d92ba99670b0c92c4b038ace44648da4a4581f60b2c08a46838db2537a0e8c14f08fe469495c84628193032466e8cf8819303240e841cf948a29bca028a6281930324062841905de0bc41138d6d039e387c11b82bf0d56) (ReplayFast.packedGroup 6 0xa9400c8887088a125c4474019803a106c152801909be088417a95070ea2065c18284e704560c6c18e83211046184c7df90251df2409c8148f51006a147c1af88e3084637b2411c4e7045640bc666827d11fd1d46273923505160bd4a83920723e5088615f847b023a0a14362814d05fe1dc43ba874f0e26088467788f1088a35d446689ba854b007415f847b063e0c841528277060a04743a8828f112e1de43ba871323fa33bc495928b136d1de63bc8ec7261e270c4ea86b710451d46182811d04ee0afc23d8751110e0534a5688f1863e0c848fe8cef123e4a2c4cb4751823a0afc23d831f06421d449708873029a0bec3ba871323fa33bc478928b12051d4608e82bf08f61d643a887130eda1de46ba8ced19de226c35f82fc9aeb0afc23d86791046124c44789af19df053407e811299db047446689971376240c97087510eda3b1c4454a6f8c5e1afc33348cd863e0c8494582e0854b007415f84e7063e0c84466822b045a4a2c15289a50bfa265c44380fd0836188499686b729ee266a152c41b054911060308549036d0a96273822d054a0a5418d831f06421104537842321d63c7c7d0901b12ca4342537c31b063a0c7c86f8f1d21923e5c80a896580c2009c280854919da45ca220c31b063a0c7c4b28a6f09fe08fc8398f07200611048324ceda7361dea537c31b063a0c7c7c18f911e8a29bc771496586360c7c190842312ca08fc7c38f991dca3d24537c4fd088335dc220877a92cb0c6c18f832120fa3da4784900720d201842a481b706be456c98b48cd803a0c741908a6f119a106c666823f12c9333618e83212096108c8244a6f893600744d2841b240a23fc18d831d064226a4537811d04f240bc8128ef9204e40a42e98d7706be35d2537c9a9110e11ec16c8207123e214c0a592d492cb409c2119028919b0c741908f5908463d5a44fc0271b55007620d847b003a153ea8688d2803b0afc273801d063e0c844b2886f045608b4a06928b11ae153c223844311ca236c14785fd2659153e44f80fd09460c6c18e8321119a25dc53780591076052c2a781130e161a443778427186b30d4860489f85ca0baca83889e986b0c7419092951f251a463dc84a3084610ac3484a6f81fa483c3c988db023a1b2ca7b497786360c746d14965864225944bb8a6f084630d2537c31d14dd30d694a8f5894df4a547ab497792ca0c74190844706be3d5c8228efd209214042d692171aed259618d831d064240fc211903a92bf4dbc559495182761ad24a4c02b0a0233bc61a49358bfa09ba057c8a7015d24c61b090a491c714046bb48cb847631da415c23b1939093e0b184fb0a7e4c640bc40af815e0d7412780c1049e006402d454f8122153c33ec8d12a0a227a335c209023910c69b18a6e830b4794a5c85e8815f02bc21881848cab0a4408e443186360c7c19084310936107c33e81dd077510c612784e709ae0c6c18f83210862107c2e685e901de54ac41586551196238c3f68f250f064c5c8694655857e093c18f83210cd625ac447805911c6216ca8c89af0296195494982830d76047410489be8cd70afc127831f064219ac43f805911c620dca8c888b02a643c4876845d25d5232e18d831f0642238c79288cb21a5238e8df847091970c7c8768d6f03be43d2335c14f06360c7c19084830d7a539c33590d321e243b494984b70b6a4efc20187cd23124a22415c31b10de327447688db0906434a218c2bf049e139c26b8491092e232c2f480ef086221bc47688d711b61af4a13918b19d910c6273831b063e10c411f8231209e43bc86b822d262e0a54152877b08824082218c4e706360c7c415906b045a4c5c14a82a50ef644ac21848cb8836540c127482ba05608e48464431a0fe46d480440af830a139c26b831b015e426498b877b0f0a1dfc3d4872922f210c441585e92a56106c19090af063e42ac85a8c351e4a40d4462d14708e120ae18f90ab063642643288d6f0afa42da218d0b90636426463b824f047e03bc82e40af830a02bc21882410476093c20d80ef211910c6466849b10de0c6c18e831f064223b416582d1118a541c945889f11ae0bac2a783e511b620ac64e90c30862433a415c6bd26e1153e047809310760f7c4684431863a0c8406884310876234a057c185049e012c18d831f0642153c466886f015e23b416582d1118a04749458ca31e4a4a5486940af86360c7c465857d11ae0eec03c808707ca0f4c1f3883b11b62344471814b08fe024436380ae8a9f0c6c18f882b010e0eec1f4857d0a9e21fa415c185046a08ec127801902ee016c32a882b049e139c18d831f064203bc835902b07ca1fa4116877f251645e479295191ade15f4845482b849e0c7c077907e8cab03bc844418592623d2c49a89491ef60c747ca83211f3e0c7c7cd831b1f12093c4a88ee700c225940c2895f1f463dac20d80e5064e3e9c21d877b047a072c897882b11a63e946a686552575259637d8785064d257e077824e92a324c40e48f4a92930c6c7c4802903923b9a49ac931038e3d2a498c31d1f2a0c847cf831f1f360c6c7c484e70622059c031854912621cd48da8295045a3d6c14b8f7b126a24e606683270ef644bc3d486e107120ce49a8493586363e2401481dd1dcd24c618d8f890f06246e27987e890631af490a454f85a625fa22dc029271a)) (q (ReplayFast.packedGroup 6 0x53c19080190636234c20f84e709ae26942f486c32a36265c07e847f24ae47e41669507023a22c4103885304124aa44cf41858642006418d841f09ce135c0c242a583ba1a0a00cc3b10031074614794ec819f106c311403588a64e2c1934019914e006200ec6bf23b1006601a83e7003a033c2218035092e128c210801904224f44902849b092223e44bf887f12ce0ba406b86bd01fa053c1eb83ef24ae2584188884a819f00d424b801d0842006410880cf12d64f449028491120e223c4d780d701fa026425183d707de261c42d83350296024438b87a3251a081445b40cf87ce00d624b801d00320e1c01a80cf013208842518421042211ec9e892050936124448389c7111e26bc2fa86bb01fa18bc3ef87e10e261ffc0cb91bd022617340a686550c45065e15f82d1032d033e24b8387006a0c6c18e837d07d20f4c1d7804b10b6261c1528497003a223c048814b019e541c91f8ab2819f052c35d80910442128c45b80b50dfa1c0c8c8879d0ee607c49468ab3035e10a408e81e7267e0b64492409985ca0baca8388b6806b125c00e8019042211ec18d831d088600d41be83e907a6012c04c815324461f443eb87030eee02d4048808f03a2126c43d9506806b1b1c22184a308424f44902849b092223e44bf887f12ce0ba42fa92fd029e18bc3e58035019e1f6a1c3c497003a128c00c8211137e111422189cb12e6126c2489205139e224c4d9890b01fa0ba406b814f07d20f4c97e885f13160c468fb87ca854b126c4e342218b02160c4c39505116d074645683d31151033e2c1857f0d2e1a3c251847b063a0c7c07e81d1084e1bbc04483d10936264c45687512a0d026622184450946212c43192050936124441f8867106e215c17485f50c5e00d41e9884e806b1b1c2c08034803b543400e403581321f7a00ec01d057e00d411089a5092e221c24880ce84430884a95899a8443006400e8035044204740aa89a9057e084446988cd132e0a9411993410eea221c3899426854b265c4d49377240a09e447f422191a6084490288ff04260b6448f4035857e11ec24c8493110e266c4cb814f01fa47e436582df0239007600e849b13510076328801d134a221c24b8491006a266a067c99b019e265a00ec887003211ec341811d003a26a424c899b253a0b34469401d8422234c00e920511fd0076168831f0642084c13c891f1d8e4a2c3ba89970e2633ba00cd50d003a221c00e80190936226a00cc01d0032125c110888f0212111444b422188f6223c22288970d064a7408e41098d060474167886e803b125c00e81090032111418e83210936271c110841b11b617448598423214d088622282d311b5042600e950d092e266c24d8491135200d64cb8035019f26a40a791cd0a9d02663e99256806b0b4c469401d892e543423d831f064200d400e899b132e053c9458493123e4b544d4401d806a006418e83210442110c00e88230132033c2118ee30482106c78e40cf9dca090420d8f1e81330c6c190809908463b9494a8f1681330c6c18e8f15252a3b8a00ec44306360c7418f8321003a02640678109252a432c21190be82130c7418f83211f22108c7cc40cf863e0c8406784231f32090420d90ea819f0c7418f8f910482106c86f40998886026420d842306360c740678f832192090444f40cf80c2139c18e8029064e1dec3c28781225e1ca43f8838b097e131c0678ccd1f2e495446582cd20f608ac145811c819f470c16985d48133110c18d831d0642106c04c90e11f2643041209294813301840848443029e128c19084290856026435e82d3019e00a494a83271f421dec8e1912f2785033e030831b06423e1c6de90d1004e195c3fb88030e42131c89793a90719026618d832101323e1c8688241004e13fc2ed87f6813301842518311064200a4193877b0f0244bc3f8838b070e12fc26384c906720f042ea86e11c1a033a00ec443063a0c8400e8061013200a4193877b0f0244bc3d487f107164aec25f84c70a86151415283af21610a960a784a308f6108c21284031b3e032c089870b08361f6c85386bd0ba9026618d831d06420262110c491135d026684b8423212900d6a86801908f6088404c89c31336261c341811d006a0f5c4df814d2a0a22dc17580fd0d920c04348808f07b2216a04cc2212a1a006423d814f09be02644d289832a0a22c494e82d1058626a448f85e30d9a190c8f68681133e157424640998032543411084df08f60a9404c929d059a19f204cc47b0e32238c166851f11a223c404c883a91e30c7418f83d10d5a4cbc13b882491c711ec94e4823863a0c8478784231e211a46250831d06421dd43b681290d22109c8514719811e110c36582e5029e03f4250847b0e320b3441186ef0f96495a411c31b063a0c84213842b18691c669b7948e854b053c23d93d1131e0f7ca828863117a023c152849b13a90a9617292c10549137e08e868327a20f4c4c74221aa1a006423d849b09be1c64a83811d04421a0c4d242218412081c41180910d06053c07e88bd1396548c4ea82eb0b1618bc110842703a1208e34188628ea30b44365814f01fa47e238cd29d0a3f0b4416688ec89bf03f44e189c7032e0534168895e854b1dd45594221894204a438c87df0f7623d20cbc683023900d616688da803b0c7418f83212142108c8544019aa1a) (q (ReplayFast.packedGroup 6 0xadc09b86a705f120fe00b83e500b520ee0b5816d10075124a258e2e8d2309fc34847619dde3b740cd8e348ea305c40b6816f0d3a1a7c13a813d03fd1c660a894868d2f028c2cb82f88a8f1604a10438b802e05ac0b6820b286a0b161f8805a853f0a7c16283eb11690b162a38869053e0e2c452816b02de1b2c16288bf10061b3c2b988a303ce01e4a14847b08fe1a1432088b2858b0e2c45286cb0a8e21a40a6817102de0b4424182c51146100c15b88b30c52366495280790aba1d22162c54707162294434814d058a01e4a14454787162294434814d053e0afc2ba8547117e200c36788a3113a1d8417d87710eea1d3c40387130e3222d424d876102e205b4a1388b30c821a5c33f45478ca2151a38cc3eb053d151e45f886907162274170883f080622ca162c29f071622943a4855d0ae622fc162863125490a7e14f886889ff42ec7be8239206d0a7e1c588a5113a0b340a688b90d921d8417f87730fea1db43ae87710e9e1c6440188a301f619443a892b50542090c123829f0d1e151c27f805f036a44ac3f393c92841200e0b8816f05ba47d23a8c38b114a2274166814d11721b243b082ff0eea1c4c8fe8213114205c40b6847b0e321d442be80db23de09d238cc8b90716229445f8869029a227440187750ee61c4c3fa883f1166100c45182e10e3220ec45a483f871622940a688030eea1c4c16880fd0902044a41dc38b114a0b440a686c901f6043c03c874907aa157498a88aa8ec30e2c14188a48ea31d443b0481990321ddc559483784ee47ca3b0c8bf0b9a0e2c45284e902e213640b6889d0bd20b3c3b088b50dae21a40a688030eda1dbc3ae87ff104622cc201848b114612f46a58213025a50ec4504823890229ba3b0c76110d1200e1c588a5059e05c40b6881304ee09e48f988a08ec30e2c4529299117d1d4645c85e310450e2e0b8816d071653e4450438b913a20dc148880307161d444518213290a082445f88b910d218c435d8d4b0eba20443b08666906f208c10488b8904714d445d4803900622721c5c89d0716200e3a888a3058e21a21c5c869071622fca42838b117e05ac0b682df0fc303bca1a47798c824ff21c5c7790ea2228c31885cd02da352445082910db21d4445180fb0c4217ec457838b11391de645d85d111391d8623d8483194622d23a8c17102de0b648fa82b5056e04ac34d830f117e1d44434889d05a613a40b584d902da03bc34185e91fd63e040cd8eb28ea322742e882911175100e08284028e330b44241814f015e362c61288a3116603d420146978b9a178c65b88bb114220848ef88ae8d2323bc65988708cfb1b148ec466b882a52f2006c6d7001a52e2334c1a303523cda32bcbf3150a12045f344c582ca1464262871e8cab17e429545db96322094582454f8d7e4d2c17e45458d9647622a1c4831049147e0e382bc89cf2104028891889bf21d4491847f1241135e7448e910b723b3a264c86500a225ea25fc86d11b211fc46a449985962c4a246c14f029a052c509440382e205bc32682bc87df1014a5e43c1829a052c4224387890619a2190c36106d23a9218fccaf28450c7627e832a86371c0c3b982fa86230f441fa42218122144a106cebb06c23b120c2c49b083d04760a9922a82130c14a1a40af859647ea04cc2b5056e04ac34d830e803302bca86801906360c8408481852972223c20f83870b9a236c4e382d3013226fc1108f25135e0474389881714de19aa08ec0fd19de044c08e814b041a216a110c10900320614a5c8387138e223c46d82d306420c6c20f85cd09ce0c7c9458925045a481448382131a961d843a7827b196d02660848019030a52e41c389c711b6026444783110946139c18f832104421aec18e928b08e224941168629240a241c2fa9406863b042400c818529720e1c4e386bb0442223c46d82d306420c6c20f85cd01320c442518f25135e03f431791bd102e20443b588f50fb5061618e8109030a0f0429a89be87830f9c9e8431d821206144e141098622006427384d706360c84257844502124f4444b841f11ca17a4a8d89b7063a0afc166811d02b21b4c4bb830e863b509c8c4876f063a0a0c3bc431d8e1e1d5408e81592a0e22f42739207032e243c06d828b04da47548e9419784f64d62084c01909ce135c18d831f0642065c20f8387222e1734437889b02120c74a83811d10d6481c1488d4910e608ac13d817f1fb23efc7e98fd51f9e2524795431d863e0c840aa92ad05061dc49bb874f1116091c945821110ee4814109887282130afc0844197863a0afc0cb8683023a0b341c388ec863b0c44221801906360c8418e8387083e17341c6897f063a0064190831b083e17341c6847f01fa30948c487cd070e053c8d283e7139d0e3623f814f0d7a4a4a1c3c0192a210c761c3831d0d961af4363811d0bc608244e7438780324e5218ec5e30b9a0c4400c831f06420e1c94592e308e20c749d580f50c52120c90288ed125e244c1c5c21301ae17d4150827b250e1d821c3c14f00320c6c18f89bb11ae4484917807925350c762e6831f06424a2c9718471275603d43149205184a1c2c389875d102e199c476892f25e2244a188c01906360c7c1908887083e173446981851336053c18885e31352120c35e82d32526265c945891f27564b54902821311fd0c4644381851336) (ReplayFast.packedGroup 6 0xe947e242238806042449e817102de0ad407a82b70c520a5411184630f821c5408842238b721d1c111473991e60b44438470f8212088439c817f0e1d1ce60b8816f056e18a4286840302d623cc480873910e11c3e0b6816b0e1e09ec3f08fcc8e7305342408d9909d24a92387c86d02da1c3c39c8fe88e930534952473982da05ac7968c9d07563f7a387c17102de0ad409582b70d36100c387847b0906120425e89aa8e1f05ac084840302e205bc15a855d03ce01e407a870f127a1afca4f470f82da05ac084816f1e5a15740f38117034e1c3a08bc079022d1c3e03c8d9902de05c415a813501ea0adc31486a50e1e1c2c3aa87b9263a118c49b83f70879042610381088a1b05c40b6816f056e0ad435291b889b304b41874109841204244e686830a6a2742084c4d90412143408488df05a62242286c4d90e92143439c875102111ce611086bd02d605b40a992a924464bf423d873900f2547c57a47398442023c0b5816f03ce157439c885510e113a62ae807903cd1366104868309b213a42f4817102d621340778f1290bb14d4472485582e205b4a7c483f82d605b40b78fb303363d023a4c749041227341f2853712f51d263a4883f02110b1600b82c48e930824341884d05a61d22426c8e5109714d446f475190720b4c41a474991221a5e29a88948a1b08244de8683053f14d44e04299844205c40b6817f29f22412110c29f0ea2088414c8201128913860ac91d2885309dc17d42f984fe47cc482429985ca0a643a8829f0d2e08844c284a5040621640488151040a26f4364924b0eea1db43b987050f4a138214cc2210ea20a7c15f884b124610a44a282c31119088614f820305320be4286874902d605b4426943f04ee376c4228153053e1a5c499885d129a1b1c3348220909b0a6417c850d0e920a7c34b816b02da012ca378ddb108a24cc0a9822110ba1b1c4a6474982d605b41488693a8de51da286c29f04020be414c86930d964ffc3eb877702e205b48938277050624d42864693853e0afc4258299093e1a5c4228933122a054c04882e710ba253436394a50f961f443ce870309c31fd443942f9853e10a417c829902d605b40aa86cb09761f5c3bb946f224d0be64aa853509c104260b5816d021250fa14cc42905f20a6414f82bf109608149db469182e205b48f9450d84fe2302270c20512990a6614f82f9057e212c42f829f0d2e1d442cd83f505f20a6414f82bf10961a5c15f8d2f0d2215f403c874885331b1c14f82bf10961a5c499891505320ccc1ba8379194a1e9c3ce87070fe64acc98a80790aba1a4a14cc5810d8e0a6422cc53512a90a66173809102a6127c00b816d09c2352442988f3126e035c2fa832f220e012c8ce86fd0dde0a643ed42f9893e1d4414f869702da0be42868153085224cc048885d07ea25343638581109a012c1bc8535233a255437e87031a92214c3ce87d111e624dc937922305d2035c2fa837f08f61bbc3ed845901ea18a423b893c90a70374a50484d85f21434214829f0d2e1d4442e83f5129a05ac0b6943503ba077c1978693853e1a5c49985810d8e02440a9801700361394270910706fa03741998d230a6a11ec4aa83bb0bf64c041cb457f8bc6188a286c2f9108a10a6100829e85f3496c94e877508f61c1442e842905f201e40ee857f106a120c23f886510aa14d4320850d10c115fe0b5816d286602c217cc85d08520a7c34b81550d26022417c86ad0afe51342ae884d012214d44c6948113224a64440484d8e921ab417a88690a6a2184a4082e08d272174214829f0d2e1d441fa925b0ee61fd43ba87a5253a11ec349884d24de151c1bf855d10670cbc1dd4693a4b61dcc3fa87750f4a1c143b686cb02aa0b9424f829f0d2e4a0405a88730d2614d44c646938096496c94e847b0eea0554172829f0d2e006c272816d02de352447d827f10661a4c347857f03fe21dc4298397119e100c431891c906720cca26487782da352447d849f027a52844c080d70252042c4404833853e1a5c0b68d4911f620cc0b8816b02de13bc29781a9034650b4794914f042a233a439c0b502e205ac0b6816f0b02329498a926f24d60c54277852f034650b479492010b6616dc3ed485d840a0a7a214d25b0eea1e94382929d08f61db4365815505ca0bd43a8829f0d2e05b40b783f513122174048919d2566012c03c84290afe07fc097813d01e621dc43d899d088a21cc4e48d49121121ee0b8816d23be528414948778666214c1bf83c290e7127c06b812902162242429c16b02da0dd41dd81df286910a614f869713121e9424f875102da05bc1e383c506660dfc43981ff026e214c352862925da1f6c214899c90a711ec23b885290e70dfc199847b0d5a1a9c976899d085610a4094845901ea11dc4d8486990d20a7a437c079256521ae23f929c90d3100c4258855057e4a7423f883490cf02448ec48638426048241bc88d0586248a348c17102da20dc1618691110120de0b8816d123a1a4695987030ee6449c41b869090bf211442082c31069216e7ed819d1edd214ea1289bc8ea30fb43a8431f82a20c7a3a8c29f04021d42427c15128451d4614f8497109e1d4442984bc90af14e429b89c890a705c40b6816f025a04bc957484f802e0f9402d849702da05bca5c932102b61a7c149923703fd212e0b8816f056a)))) (q (q (ReplayFast.packedGroup 6 0xe2a286c06302e205b423d927d09d3036c13a438ba4b621e214cc27508f649f2056c0ad041202b40b8816f00c647d41c58923111a0a64273c2c711b10a660b6816f05323eca1c5c0ad02e205bc03191f50442081c27389271082160c36391a923221fcca92838a89cf08840b8816d02de1a0c42a884d09ce05fc1098fae89cf2434264c535121110a643882c711810e2e056820702d605bc0f38063003605b41d8839f075a4ff43209431071650b4031865102e205ac0b78e7d1c8e39bc73c8e73228208d49b9438b87624ff435482ed044207a400b805b07a60564a4280e9254102b6056894505f2018c110816b02de082c2b9884503ce01e494883d7126502b6056838b0586105e160886c876b08e469642f985f2018a1c5c16f02d63d040b6819d1f6502b60b8816f00c647d4491817102de018c8fa8387122a08840f4820f02e205bc03191f5044221040478875029e05ac2b981e700f20e2c0f7817f11de0ed43ba8705015a20fc1e0c2cd11850ed60b8816d224e338c13b893512510e2e1108841011e1d0438280ad07ce139a1c3c06304160be62be850c858b18a4317863126fd088e92d948f10b104264888109103221c2084c87111de208c201890080c7088c0848d2f00c603de0b5816d018250d2031c223021208840f4816b02de083c2ba81e700f2018c43c889905f221d2031c223044207a4084820f02d605bc2ba81e700f234bc2cd80f70782018c496886501f6023c1628387015a20fc1da936b223615921c3c6ff2312043a162c22100c621940478223021225741e081e9041e05ac0b7857503ce01e469782c5015a1bfc38191890ee6312418089c50d6e4c82162c22300c608840f48109041e34bc26483f1138a11fc20b40638212088c0b58d2f02da018ca198221108a023c48a80fb078205ac0f4816f041e15d40f38079015a1bfc8c487ff0e720e1a031c1090782088c11081e9041e05ac0b7857503ce01e469780f7156636643ba8705058a210404780ad107e1524031936b223e06da162cab30eea1c4c08483c101f6043a0c1c19d1dbd03de11180f703060e2c162820b11220f9429b887c858b042411081e9058a083a0c1c22303060e2e0848d2e830703dc084887901ee226407b82230716060a1dac16b02da4afa1c5c079044221d404382f998e220d20c1c0f70d7e045c3b987f5044205ac0b781e70aba15d49a18890822f05c40b682fd24b609dc17c40f78446042411081611a5e0ed41c58429024603ec07c80f7122a20bc4918ab309061dc43ba876d0e9e1c4c8c881170d1e18b431581f303e205fc0c18181036e23bc39a87310d221bac3ec8277118605d42e9824a822f05ac0b787490aba045c0f344298212088c69783b5071610a43ba8817156625141c391890f9a4bf2214c109044634bc1da838b0e2610a43ae876d10222acc1c3c16b02de24544a286310d7a36c4274838688531f4c08482231a5e0ed41c5842925fa2512214c7130852248c2418c2488532acc3b787ff1a96088431886bf02d605bc21484830e1e19942ae81e700f2021c63888588e1f10a4241816d11b2084c2e889051a9227021c5c10904460e2c11081e92925143611081e902d605bc232ca0703cd0e2e0848d2f07150b16162816b02da50d2214cab30ede1ffc35f80fb02d605bc99b84e914cd0ed608482231a5e257449683b5253a27141f5810912ba4a744e28221139a0f5492c89910eea1e948e8441782124a744ae43b581f604244ae814d02e205b41da891123be269c20b89c524b61dd43d2822122a24744221899107a625ea20bc10912ba105c1ea8990882f053411080930b160bac0b8816d23a2196c3d380d10eee10a413643b5821225740a6822102da05fc13f8fe305f61db48c8923b13220ed41c789b8876b11fc1ea89c484470424110817102de100c15b82b50a1a18a407a822312ba24444dc889904fe05340bf83b5082e1d1c232441784421ef43e0873f0eee48ec8939423132227141f089cc876b0884111850d122205fc084895d11320a541da84170e1d1d1e11081e908fe271439cc3ed0e2b0fac107470f82d605b40b78fb31e5a3fa48da84fb225653221dac29504461434488816f06fe08840bf810902d605b40f0870f1f663cb477891b523820ed2387c2230212257444c8417859a23a21dac0270e8d088e084870f044621e4167886c874700a49b04223844204240b7870f0a1a1ce40bf8403052a05ac0b682d105a624f42408223082e079c38a83a30ea23c9c7998edb236a1cd41da86f91e5e00a43a3475185a605b43f0875122561c8463b84191de51f8616980270e8e1be43938c5e8ea305b40b78eed236a3bd23a3c22103d205b40b78575041e029c9c6808100c23eda38ac16f05a205ac201893d09020b4c110850d0e7205fc14a816d1f723ce477b805f004e1c54390872722561be422091c71012161c3de873f103a020238ac16b02da3ce477b802718ee1fdc7f6841d1ff1105e0f0829502d605b40b78f3b1f763fdc1d28ff5236a44ac390841918ee3fba111c40302120b4449e848105a605bc0b5855d0cbe079c20b8223010e0f0220bc16b02da05bc7938fb91f7a105c64e8fb4844705ac0b7855d03ce05b411183b11e71088e2a0816b02de15740f38079052a05c40b684fb04463f1c7e584171f8631dc390912b236a) (ReplayFast.packedGroup 6 0x116446044e78b36456222cc16102da05c449a80171f7e05ac79582391fba178c20d887112223f64a5c821b890624120c0c2391fba10746a08fce802f00240ee81df02c205c40b5816d02de005c0c08f2b1f7e3ec47778fdb004e4e3437a86f922561c9c2734181802e09ec13f8839040e232200bc00903be05840b8801702d605b40b780a708b2174c2ee8f271e523cec0c0805b06f60de4a378f2f04363cc22eec1a708b1174e00481dd02c205ac0b681a71db51166053800903ba077c0b08171002e05b40b78fbf1f623bbc7ed818100b611647eb45458ef61e14895872909cf4d74109922088b30de41bd8fd11f9e086e28b83150aa61dec895880b04364d720c0c16d02d650fa0b0c181001205841828459044207a438a445987da06060048161060a139c2a2820b129a05b40c08d4908b115160048161060a139c4a2816d02e206048ef89370442211404781531a92255436184450976068c91544e782c20884273816d02e206048ef82771a92068c2c4808f0a8a19f44e0458980120afc42c886110a21114a0e45698ad20b82273c20b02da05c40c091df1a920a7c1f48217842e25d44b4844512c50a7e00482bf283a0a7c4de4217842e112422189a2842f27042238998830308840bf81810416242429b83e911ed06060048161060a08840bf88f3052609dc0ef82bf03d220f4107815105f61dd43e988f310e21b5499089050d96060497e891083031b542f182f924ae24020b0c1a10d2208840bf850d107a20b4460800903be139c0c08171002e05ac0b0816d02de50fc02d8871033a3dbc79f8f511dba017c03e832f1ec60cb48b4877b042e1b82286c16b02da0304a1f44e783ba002226fc16d02de05ac25fd42d1cba391a218c029064d10a60a181a119b1105e0ce8fb08813067477743c1827225421dbc14f10610e2e1688822870f0bd421842f98c82431a14ec1a91cc104562ff811485371b2c9ff42998c821a3202ac0d900a9095e2fb85dc84471b2ca3d41ed892210220d8c01903d20884904415d829e47e208fc4812525045626e92da821f1af491740ff89461d6a07bc1671b9503461609404810f054437e870323221dcc40e868b0605018e34188e4801308840f4800901a2021c107400980c6057400440d187d60022049c6d11639021e0318b11001305c40b7806323ea00240688087012600240b8816f00c647d44938891058e237a043c087040e00240b8816f00c647d4110816b0532079c03c80f71956210441a82c7107103de043816f001205c403191f508f64ff4343864109be178c25f82c70d2d021e043800910f205c40b7806323ea03da056c27f1049024e049800902e205bc03191f502d608242b9820b03ce217c03c80ad106e08843ea87750e0a239a056c16b02de018c2b981e70412166c0498009015a05c48fa8651044205b44a28879122a0a5c163817f1f923ca42b287e70fde44bc3948c771f860e841db8fc51f8e11fc9b54093801205c40b7806323ea021c049820910f203de48a82c71191034649184e71119024e17c800902e205bc03191f510aa10a4477408782de018c004817123ea021c20b8874810f05bc031800902e247d416183c0801305c40b7806323ea05ac04380d1001223bc438809311e61b2c17c86cf0ae6079c03c942908f611fc34286411201024e031887101fe08841038209107a242436392a90972495c23d87791201002606880ff02e205bc03191f5044205ac0b6800910ea024c07b8915040e08244208927193e05fc0d48f2c81ef08840bf822124b6047c3ba81230e26043a049c17102de018c8fa887501a202b4110816b02da1a2c2c1858b03da249c48e82090ae6082c48a81e7044601e43ba8713103e31247f1838f1241002605680630ca208840b8816b02c205b40d881151f823cb410d82130126160c2c488df0ae63fa427d85670a0a1fbc0048d10812705c40b681151f82084c056829d053608840d880d101fe127c1758387012607cc12b80f70412232212bc7410e7e04a412b86988127018c2be816d044202b4049816b1e5a018c328816f03ce3fa427d85670fce1fbc897872926fa31dc7f183a11fbd0e1e0b8816d022a3f0410d80ad053a0a6c11081b101a2127c17586cb24b61dd43b687130fb617cc14c8fe902da05ac79684fb01a203fc031865102c214140878828853315f4031411fa4b646540f9411582fe088207fc15502a6053c43c8207106903de36388de81a3021c482822102e205bc03191f5124605b40bf8fc104262362043c0f710aa2514446817102da477c4cc84a3029a05bc03191f5124603ec110816b0afa079c03c808710b2023c0688775291e0bec3628277126a2702068c06304420bac0b8816d0e2604a408a80d1053103de42a817102de018c8fa816b01ee03d408f857d03ce01e4043925b0eea1c141c38875106a03fc95988891a8e22021c3c0f502e205bc03191f501f603f442089212566351c48e411f922a03ec43c40f790aa088407b808f023e0e1c422411f844203dc0478855023e0e1c41a411f81ee496c3ba8713023e043e0b5806302de15f40f38079021d03de24f885502e205b4031822105d607a40b5816f01ee083c2b981e700f214341c585d3029e1bbc06882750ccb126c93e45d382e205b48ef8879110a479c2228d4911290e2e385876d16ca)) (q (ReplayFast.packedGroup 6 0x2e5858b0d08fa2c4a000c001001606741d940018766069c09d83b309ea00046c08d97230a1e043f887e11ab208e42d78d330bad04ee22f93b90d5e0004350861f076634cc47286af00021a8430f8413000e34cc09d823f0e9104ee0008145028204cc09d8d83192e361c6c483a10e2a361222fc6af00021a8430f83b31046315c22f8c828767064c1d94749875a331a1d9c3b319ce0eb43a443b3832613cc67e836b0fd2000466d8007191206840008cdb0f021fc40058d0d0c221d4461d83b31a0d208e02588228d1b1a34241847d149d208e00087bd828204cc079406b905a31d41b18dc6800300040be806900d60cbc25584ad0002482c6d146a98f7a36d411a8d788a3f147c170406b81de20a4000882308f61aa435087e30cfe01aa417cc8304723152416c36706be318a414c36506d231d2411c17d001520669da8396902f14b425584ad1b8e36dc1b8926318c51d4e0038752800300040c980ef0e4d20460ff820e901331d46258c6f099b108c266406b894e12a432b806b08fe11f454547e188f64eea3e0c077003d1ef611c82411ab91d2e95d800f0e951de65f6847f15151d6e224844517c91d4e0ee8c888ea316a42d68d7319ed1d260038c888e8f279c4ef847d13c1136626c8a8a8e7f071c0ff472782fa31ac0d18c468e471f4c094842b09750bfe6b584231acd09e66638239192504862fa82790426048417f4715895612a422b89a08e1f1a3459f46f9832e4a343d287588d2f126c2f191ee8853337421444d9a7ce29c2219c5f50865087e36c84d9043d1a467148d268ba702742e945718ae24c5a346ca5109022cca15ec0f50c520af233ec08f0ad9046e240811a823f052c08f466b82a6023c2c187a70e861c1c9534645880a10ea31ed36b225e448a2ffd1b5168917ce0228d1a8bbb08b478945d38142007a2c6c187255d162624d8686823703f4914811b1d8d15e607e814f1abd15b60a9922c867f4e8419f454585560b82286c4c90566041a275c6ad0d3e187a273c5212935006600c94ee89cb00642b644df8032390a264c0190c89116600c94e2884f00642bc441180324a3a201c01928550f8e00c940a87bf006495e438d80324cd2162c01926550a7e00c91c885030064962424d803243ea10dc0190b19060600c863c82c3006489940df8032037a08bc019221d042600c9110803f006400f401b803213aa00bc65d0ac90036004816103be077400b8277060a042412681170b9a0a4c30c85e30302173400482bf05c2100c00d895d127a12041c6821b128a4c7400694bd126d086e1628009057e08843a987570ffe1cfc8de86672476253435e893307c2251200dc5cd00120afc00d84e5029a0bec3b8876f0eaa1ffc98e821b0716269c42994bd0822103491283ba843719ac4ca418180120afc170887910da2264201888926ee18bc446854f08f652e208bc109049a005c00483050526042400b800903ba077c0b0817102d605b408b81811e5203bc0d48e5e8303182c0b5816d02de16bc0c08f271db63cec0778f371c8a008410b8f3908323cbc8b4836d0426470a10bc48919d230ea0c0c16d076a009c01180ef1c61045e00b816102d605b479e80ef035239b2084c009002e0c1413b81df022e0a3c0c0821711e6002415f8871029a0bec3ba871302121b34a8a82f9120a509c480410990e223cc00482bf12220424170865d080633bc480410991e6002415f82e1052a042210bc117002e0a3c0b5816d01de106c73485e3297221c410d8910822f060408b84268303005c004816d03be05ac22c4117822e24340c0822102c2005c13b8009060a2554264876d232248ec4c6816d02e2477c140820b042e0f8c14f428182da05c406d82750d4a1a74140421787c60f7c10b4181802e09dc08b8009060a255426487710e5605840b5816d035a060479b44c980120afc9c482fb1392054410588608303002400b830502c208840f4876d232248ec1b8898d12ea0f7c1f3820e822f002400b8305052606040048017060a08840f4820f02da05c48ef816101b609d434e86a5099214e439c816b02da045c49b8945088a3cda08bc4df00120afc36281170eea1f4c1f38969042e493a26fc5891089132600b800903be05ac0b684270502116607794428503005c14080ef09bd109e00b800903ba03bc41d42818012005c182822103d2083c1f3802709f6002400b8305044207a4107859b03be525c8ac87e70fda44ac3c1935d052a0b8414083a9083a19fa140c16102da45cc0d48e648303082c0048017060a09dc0b082bf0442215c29a896f129a1b1417e876d232248ec1ef8988802f005c0b5816102da06047958281084e1a444604427802e05ac0b0816d03023cac14082870d2224320c0c017001207740ef816102e205b40b7850d084e0a047df8fb11dde3f6c2a281810012077c0b0816d002e143421382811fb613ec0ee8eef24421c8c8bc88e5109605b40b784e71f610a0613d828111c9109e3488017121a109c10484c8884f088441e808f002e24344798289035219f200bc17102da24d400b84590ba6069c21345d3840e174a213c83d084e174e47982831181109e110808f02d605b40b881611e52332c175800904120b6448488c111de21c42c1823301f6052c40e8f3d0e82105409494bd1e6a3cdc21388fc88b3005c0b68171126a) (q (ReplayFast.packedGroup 6 0x500243dc55b0c0121e63268e2c893b1b6424e45778aee15ac300487786324bfa42bcb8116ae215c58c487580020d62439c043031d21c635282a904e9212e339884a90db180400748698d4a0aa4138486390c60dbc71d486582c20652431cf1506d238e2430c265001d15362a686478c8e006a301cdcd0c06006a42fc36b06ca3e0a42ccb8116ae2fcc42bc5ef17e121560998e1c90a30bcc227919a909b4c4c6ec484b8cf2003a422c49b07751806302860100351326264884188b211da41fc1e9044216542c884df243520f62aa800e9077186430d800e90733e241b08f94906f39541b78f889053183c7c746119052184430a90b8906b0dac1b29094906303141b78c5a905f39d41b0836f1ced1f861b0907886430c843f09094905b4e1c78c4829a0c6183c82e4823862a0c5c850481782fa050c0ea826b0802006a404c6cd0d011f8e28c8fe08fc30dbc75347d986de3932078c0f101d201923dec0f101d2001a3d9d1cb27191d4e03980068ea306fc2ad46e38dc6005a3a5c7b7089504ce09988e48e9301cc03781e48e67455c1cb4727854e0ab40f3471583aa08aa388cb3f05a22c32385c5ad01ed1bce23786f18aaa0e5a35ac46d07811abe33185648d53082414946a18a822c0a32dc10d039d189e15981c28c431904083414180c20502309d16f24ba4e0a306c4f70a7e0c5c22b85ad0fb2133c3ca87af0e9504ce09985f38892111c59545d7801e19fc17782e08b8b120c23e8a828a9705fc07f452d8202007a28ec6210bee08aa28dc4431611027617880db000d025604e809507e91406202937a89cf10142489330899b122c980869d097912b60d881fe8087010c01f80068957172c69844a980e2001a253c6310596539a24ec5fb0c4911761bc843e800300042f9444f8002139a200c0010a950ee60008732876700046874341800233c2032c00100c90cf600094b286330004a5842ff80025272140c001234d09e6000900e83cb00048a441e38002189a0eac0010b89074e0008280839b00049584193800247820b0c00123b5051e0008d9c8197000437840698002452a02cc001227500c600081608047000489c400f80021ad2003c14700030004003835d00620c8c25684ab0046498c2968de0800f00040c9800f19f900060008d03081e064c0188059000e108c1af8cf7001f003c018405980d201640ce8cc080b30754011400780b2001c25584ad16410166018835f0046001c25384ab162e2cac02c89f501960f9c596403184f200c46e34145a6ca317a0a0d221004e4d92099cb19088a2c5a018c3b31bae04cc30980311b0104ce1d980070d421abc018934e8197008c0258001012215b2018c0ef0047008c63a81931be9008e0118193188e001c0188279252a318a018c0011a0600c420c8c6280630c8c0e9402386e2008c0c980070002340c20d841900623432035c0fd29ed008e011800726ad014e0fa81e680634a546eb40238d421abc1d9861c801f4a54003c14503ae07940f18133076600046818419063201ac01180071a1a33dc6738c4709fa0094195877b0f0a1e0489687a90de61edc26681cc800f0004681841900d60ecc00380531bae318c6e08031084616b4065844f0f6644ac89687a9099a0d042008d1f0a22003c12e8191044e07a40fa8295036634f2065c145000e182c0cd8c8b1a3d014e280802b0002340c20c806b06561e043db877b225a051400381a918de2024227825d0c1630da011c1e30002340c20c831900d60ccc0f281330766050424e8d7919ae30cc6b5882f1ac60bfc2d68023006234a43bd87850f0244b43d486f30f6e0d0419e840107fa014c227844d0a36147404880c70196054c306865b08ba47a218cc1e306320ee40ce8c668773066c034431983c61c9c4da41e583c633f40d48c7483c703bc00341d386ba0dac40b4145876605140c98d0d1bc6001a0a2c1450326338400380ef035231720a2c1450b5a064c003824104f2339c27e8cfd01de183c62387e31a52341c3c0865f2749073661885ad000212744da87150062113c200833d089a014c30680c7019602440a981d2828b064c0998cf71c1e09046d441338002103c681400782660ecc6cb80071af609040c98cda800f04cc0038cdb03c6325c0e68d35028a07946c8414582660ecc6cb8aed095212ac0a08d592706361c2d6831910161dec6a087e51b01001e09983b31b2e13c457684a9095605046ac93831b0e16b418c80011a06058c0038279192e36041dc83a51b2246146c28a290ef505060a08237046a0ecc0c98d0c828308440a2814084f3000420c8d02828b001c0008d03083608440a281dd04f10ee600083b91a0505160c9875282830ecc354819319c104ce0c983b3050e09ec13b81410d42129c25586af095212b43108133057e175c0a28c01182230545b18a9504e6509c0be870b232248ec1008ae0828b00046818145081e1c440d087148e2308fc0cc8e0f084635a22ebc133057e175c13b8283050e1abc3508621028a012c25384ab095212b453e8bb917622f045e3814f284e110c3888ba50e064e448ce8a1682671abc13b86a10002340c3108145081e0a1c1418141095604cc1879109177209cc0be8715047e08ec6da471599ee108c4da45d784ee1ef222fc4cd2982113a1d9c0010836340a0a2ce23047e33f209dd20d0329) (ReplayFast.packedGroup 6 0x38744e142e38d7226c410289cf041227340be81432366271448682e28d7326c41028e290b36253435c8889038a272a35cc9b1040a38a44a689cf132627340be81432366271435c890d82b6027443946b98412166c4d481c503ae487448685890d7126a6a6f89a913a222ec3f485410efe45e42b286510d7223040e38f3f035239c24e8ce9503523d8a4e7c6d529d246fc13c86f8939b26c41be82051c5123fe47f8e9d06de41aa4e0c5e10bce006a4d8c9b10c464874a1f49b1841227044d891b3138a056c04e88869383082410289b107ce0b8c44389c31c3a0f5c4dc49b18b3650fc0e2942f11fe1de44d884f30fd21dfc8bc915913823a8247fc36b06e23a5238ad3490e291ae609986b912010db61b688ff1d290b8e44382e302660a1c14193cd1385272e8358e9d2116244c804490d921a41524e4cf3f1f62066c7384963a82a258a4e3c5570c9d26e61ab89b8931f18040c49274931b263c4c6494186e23ad2022c04506f91b6e0ac86db061d04fe20e8940826304c409f80f284371a942fb821a938b04bc91b49c391a22e941438b048333066473249c183463f6a4dfc12302b926f6271839b072624724dcd16306a634842928272916f165c4dc4889916e069c44449bb9caa0da47ca49b9814607fa4dbd163027a466c3028272936b003c2278608936700540838042936339c40d18fb0935f0ab4083474b8f02183c3a549a99d42269e0d48f6e934b173c38f49a3a4160df24d0cca5012229524cfd0931ede08e4115902c933b184c20f499b890228aa4cccddd132f451488584390876149c87e436d86da0d7c74b49958bfa36ba4c9c2e3031e38a40c880e12969264674f865d1d41263ea788f7b047a3e9a4c6cf6b20ba090484642b9a662141c15c498b858e0b4c5cc4989a8460c0c9f28c2892c7258c5bd82cb179d260e4c18ba705a629c24c3cba50a6a2e8a4c1c2cf059a2a2a4c0c879038e0ae24bfca8517ce046c5f9497ba67a523458f4977907e07fa4bacadb23b125ce8208f8892df4fa400f496b8b06160451e496984be0a9c003496792ce090411a904292cf3e3c11b8f5492c7505453e49618d3e07fa43dc6ad10f5257e268921890bf427484f865d2135163e2c7852a9073217c41c495d8dae2af24aac5fd0c39254635886a30c3d253649793ee928b2c64a0f8b048cdf19bc32086f1077524f692e916e926f239429c85351635233688b850b0c4520f636988cc8aa3154441e49358a821eca499c27910c924be1b2836b20c924b629c8537179521b6178886c89cb4e9c94a860f20e1095e12b84e492570ab49d182289253181493949278d4a1a6c30e4925a7020ae49d748d58d9a2352491d0d306c2438a490d0d3252a3e8a48fc5370a722a8248ed21f083d246629f88ba81ab12bc06a457988fe15e248bc0db2319245627d93c88d8300a49e246478d82191a324c14f230514063248500843f0a3410f48a78b92229a0b0c17d02c1131627784c49227150448b4911829e3792487c31724010f7e0b883de921b3ffc83085411175086e006821a920701b403881e49203240448182cf05a22942485c241046e3d7235cc6b9059a0b4c9e78bce921309c497480de8e231c445284907a7ba29f2482c8d1148e0a1c53e4903961a0b4c53c4901953e2f241668b3e88234ba420848ff86ce419247ecf6b252a41aa47dcd5124e245b2376c1010dd923e647c88fb161a0b1c5bb48fb99760b3457e48f994f232ec53448f791da2922155c2ab078123b64768a8891e72fcc5428ba1261623ca47aca9d088e2a4a409c6bf2546204a479ca8505462e0242bc85717e523c69f688e48933126457c48ef81a2526235cc6b908924f1c53e46b99502111454444d9a35e136416882c3170d086e10d86b891db299454585ef14b502de5fc8a89016e2e12474cad702fe2d6a473c0710385238e5ce8ac3169e2e6c35e858b01fd237e5248b0505a22c7a46dd2ab173d180e301800e91b3109ca4048d78d9e1a1246ac42710fe19b400748d3808645d2399c73300352346141828911c9233e714943e919b190400748cb834648ea464c6a70d0906963349452833f23240d2819f1e59232672681991cc5230646088c3834e06ac72648c19ec206a474948bf8356068473148ad915a3d840d08f2c915b069c45642fd8d8a0bf245ec3651d4d22ee27c946b0ac522e62658e94916f3dac0d48e9c916b009c0a248b3a79622ca37cc17d032205860a18160866b0cd437c48b3a4fe086a458cd211c524c9c1a9424f862e093a348c69123bd22be75281a31fbd1de67e781a31d29195e32b85c50ef122b60ce8fcc91573df40d48eae915304d403b80de80ff00a403f8430914f0ac411448a58e2a0ada081c1030202193a451ce9f03523db229dc6bd246500ce27980330a7522860bf923a913f00ac76e489389e6224a44ecfcf033a3d8a44dc1a1034e3cba204c4091db9221e88488869133178ca514045808a03741ad489783463eca44ad4451ca5060e0c18ef09127445429d488f8daa187435886d50c3a529c44748919fd2068c758488f8d4a0bfa446c35706a63484993488ba3be0d5c693488983563952443c8e505122bba442c6cf0d01220630092848d73156c00d46478d861ae461540d581aa120c23e8a9681970bbc00780cb0c8d21ee352887a90ff109c30e487d8906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf04003412f8e8a007a087c1df039615f40778031021e4f6c04d9227056a15ec2b784b328264414991825d0e7204bc4bb44b3883e12ac2839383258e349c29084ad0e71126699c849927e62a2a24cc2d3058e2e1a220cba317ee0b44543410f821e00c42be849707ca328c46f4431a78e241a1c3cbf905a62a221a7c241046f06a40ce8e6c839f2d345888237157a068c794410f8062244408741218f021edc229410f806215f407781cb03b6077c0f0855d0af6043c24b8ca311560f941ea839d25fe257c64781150b7616fc1a980090e720a4c27481870242007c02e814590463d047b98edf1ea63ddc7bc8f7502ce00a42a48938824306a47528ea91d022524755410f892e328c1f683e507aa043c58a89f1160a1c6458d410f895e0a4ca1a825d162e2a5477d8029006a03443078b1c81a33dec3078f8081870f6c4d1409b84ce073c1c388ee806300c40ef86830062026c1ae849907b20ebc0f081df03b6072c077857d0406030c2ae827701a20db49ed89010cb6489c0878415297a06942218e69021a0354259896b0ff629d2087c927083e141c15b40d1851e00c2061ce29014e0c84431882f1be2017c679834f09ba0e749c686f50df644ac3c28cd3051e08ac0a280d1046a110481e409b8062077c341809a807f38a40c79459007e0f4204dc09b075e0e7424c83d90406077c00480310af615bc213857d01de072c0ed81e111be50d40be81431c52029c2ae84310b9a186c16b862904ee0a3c97688df01861d9c913810f17422fbc5698dad1509043e1118121174e043c538412182aa204c5ae8b8702422f92218c277124e107c25582b712f610c45828aab16422c6a218cefb162e00a477d8b17010310c43c286fb01024e3454b4499873a077c00481cb07ea083c53388b70d1206246ee92b7003111b646f9434869f0a3c0c8409b87d2026a133c3870932073a04dc03103be1a0c133803103be072c1078009107e07fc04d809f003d0cf6906818e84cf00c407781ed86fa040e147910a8063099c018820707ea0c34176839d075e15bc2be81df0012076c14581ed020624dc2c9895f09ba0024115841f0ba6016427f83d10cae11b422741ed83be0ebc018828b04ce081c1fa8201061a0bb42be80ef0012076c0f0801903224b0c0f6834f0b3216f42dd833d0f92218c70e8e69021a307447a4599a586107c9ed85c70b861f245a78854869f195c73441038b2613745ad80e701da174c00383d1069e040c227433d864220c43e440c391be195c45540318afa1b7c1ce83af0ade15ec13380ef03be00240e581db03c20a4c17886010cc2080c1ec80c301760274018895f067a50d44018e690766237c08693df15e90cf626e809d02c20634081c103003d00c62b7857b03be002400c80310b320cf420f46618c020fd410788b717021a22133c3e904cd196e73494350cb6200a323c6470d7a1b1c61742d78f82003a133c3af01de0df41338201061a0bb42be82d70cc21a9c43b466185da1f24356887685af076c077837d04ce080471481df06ba15f400481cb03c2107c4da85c700320d2490f922708da200ca1a8e6905ea4bec3308b4d05ae2b024dac201061a0bb422787c90b8610dc14586088f9310049ef800e84cf0ebc2be86df04ce4bfc10782f30b7617045b1831884cf083c077837d0396107c13386a7095a171c0ef80090a520062133c20f05e615f436f80ef06fa072c3e486ad0b8610dc4da885104c2099413392ae8f9303bc1be820f05e615f436f844f0802003c0fc857b258e13a212bc1df00121b342f187c904ad2e161608a649703062496f8ddc96cb1a7c2954b63841e07e4274c4e905252d6e062836b01912d3e51482411be12d36a1a8b1115812c862c1925090030c7427e8800963b06a475947c182c21662084c19d1cc901de03b8108879f068c6214347868e0f3c1e487c0962f3dcc8188239213d0ac600382b10459037e06f8274962308d41208b0383523a4257ac32110c637c4514882f19e64d6ca6742b5856e0ad434d812b09792bbe45b820e95db12b410746618cc2043455185351549299e533820e95cb52f48a2829295c3037421e8adb8d3a2b6a188c39d0621229e9c988a695b71a9435686029217054c95444ff921613fa453c19110e6229c0b04ac19cb6068c79e4abd9cb608dc7244911875e52e23b3cb05163229244888b1e85af4a54a238ff128be5174a678661021a1c943b382d6953f2b040bf8b4c952f01848064a69953e0b24534490b92163eac11a9050952b2a5454b82372a012a5e82782351f4d2a5685c903504723dea541c6a50d5a1ac43014a67916e442c3444a2f96d22b945178d4e94ab294c5a182cb15fd26a64d48562945706440b086431455293e26884db09ba08b44404a2b82fa050c0c8818f10e6058400a8620945338541b783692191281e50c848313b5277e04894f2905b150429f900c8fc71af40ae4049822e0122254c60124e901b603684a886db20b41b8836b1c710d8e1b68e9d06c641aa10dc5170fc503862fc821a8143038405049d598b631fc32f8c7a86c70d8c83a40a181424fd24e7d3f72812276a46fc98311bd27360148c68939700a44d8c54118d126a68bd832a85c7169417148a9827a22a2065c52b019524362408c1e8d7300940158e4a85c727344d88205041238a44e786b905c6) (ReplayFast.packedGroup 6 0xd4c26884db11b20b8414a84bf2886200c2a087b3a2d21ecc013943688df082c005803103ce080c14983d91bba196c1a984dd1c15119e233846b08de20ec20f49879bba07fc45b93d8810325ac04088ae912f225c73949498bce0e4c22c89c1031a0d5240cc07308d62062005c0c1001524d6439943e8ad34cc42b448e78c2a4e12005c1570406002c89891b30262036c43988b58fca50fa1dac8b50769234e1b490768bab13c42ea48278522249ca5182e0902713d427884ef1f59152e7478e5904723b621dac813137608e47458369208d002e197800a81ef3b4c0d48fa481ab0bbc0b882a7058a0162005c3ed01ee02fc05d83ab0fca104c20c80ef083a055c10582070406079c57283b501aa234c34382770016209c099828f0a362abc59f8b2b16762ccc57885830d7618bc2a5451b904a146a413d04d1da243d487b8f21216a3e8c2d78021104d0ed69a483b5126a008a06ac7e501ee0eac05f81e70406104c20c80d511a726049c0847308e2155c47340d581ee1f9420e841909fe2a54209820715ca0eac101868701de082c32b88d301a924d603889ae91a70a3c8a28446876b451c1da40f78826106420e83ed01ed22d61b2837113763a1411c8ec881ef0c145728277041603dc1478335116a0b849988447106922d613b892d149e209438d8641076b0e642384335841624e207bc157075602ec0e38203060a2b9405f87e501de09dc10580a7076a261c170829505de4cc4011939f066a002c73488d303220e6428889b5116a3d747a68fa91f3a3eac2d784ef01ed0cd605383350cae252477f802103523d3449a8fa8866b082c06ac3d906e2252419a853701a90cd629b8334930f0c1414983ab131d146e28d8b04866b301c5718b67066a304a1dac3050526182c05f80bb07561f940648023273e263c1709331130e3b4482690f71e423e8c01083b4930f082c32b83d90a6e03544c3498fa3de319249cc939283e24b24c3cc0715c62d9c8e28c12925b24b44c3493994aa263c49c4a558a7214d45f749e79d5a068c7f249bb93760dc41b28e508bab183c2ea492b9256001a45ed4730b2520d64f38a4e8e1f0dc445e400b8e1e195c41a800b01aa110ca5544478cae164c60e8447182e31e46074a4f93ea28be29a898e93eb2fbc60984471851263e29b8bf08e37263c38d49e7983214d429b88251749263e2248445131d1c6e4f3871b08fe4f524f3cbeb088630424ecd3e314f9263e540847f17b9194e2ce8652917738a4734487d90fa4f5a416c82d1175262e1158a9492cf259c58b470b9f1e3e0c7c38f851e86145c385496b9c6e068c77848d39c7e06a477442ab8322234c13282aa862b0c4c18a90be8993132447249499cae3b5c11c8e8c9263127c25184a517f901de0ef8076921b49cc527934492071a745b245df921a2c32272ce3d03523b9a264c9f9088a27d20a2c903003d01de03b857512d5043e7f3819d1ef902660d581a71cad01de00681cb0afa15ec272814502b246b4100856f0aea076c03b94131102257c0c8810f065e003420d83d3008a015c1ce84c9013222b42cc82c9050e519429a80d4813323942ef88ac80ef05140ac830f0af615bc0ed800d00ee3c4c04c8507258e45bc254818d1045026619783af083d01de0068145065e13942ba857d03c2072c4728611075e0e7420f80770c2602642efc53514a913960a2857b0ade08c600686d90317109c312414583b6072c0068145031615ec2b7857d2826257c087832f110204ec04d88ac8317076c2ba8145041e15ec2b7800d065e0d741d7841f03164b1c4c7850683173c4c44088e5110e13944c541458c4615d4107857b0ade15f40ed81e103960d74006841508360cbc2ef84df053e12b48df89d90a52062c882801f056e0e7402e809b028a24c411881a720b6408c82a894920b124c694a81a720a908c67be90370462417a458c8b1126208f411d8faa93b317f49428279030e208c11649b580be018480b450d82de1432495c0711255191e2578646907b0bb441e46f380e61bca426c171003d136617a84d88e47127c39146218c86188219fc315067d205e0b888168a1b01c428642ff84ee213203bc07705fd262e4c688fc8b27164c54e8aa508fa2a624bbc22b1e2501de09a813d00ed25ae19780308b27164c241847f184d24e6614941f179524c67be823f2175244634e8a82921b054c4f748cf919e0df2483c1b9045923d60808057003d23be0a9929e916343fc82f454d8a9a0aea455d0910c1e42223a2cf130e8a026c30888e490c706c41074045808a03ca0e7c1cf28690b0ea0789d914120b0c4f344318862239242ad033215a08e47bb48358d1a2cc2418c187095920be5178c28807f442c344803e9047440c00f4813a1ce3b521aac35505251fee15382e08f930bc468a47c1906a24c484c47679a6213746a1471984c20aa4007466185c20bbc3304307860e1b7a37ac3711d820d8475b4661800e1514007465ba3be22c230dcebf04723a0a020c0410149171e2228b2c8093012400f45bb953a0b4c61642c993162a941648a6c8b3329a41638b948b2724346164521829e12ea259cafb160a0b0c52444079bba45149ba43558c0213a217fd1eb080e0062158c2f106a622c417f8d2106aa137402082b0821f46dc97f4031806244940188497021d0ad612f82610562)) (q (ReplayFast.packedGroup 6 0xbbc452466f8cda19ba464c37f24a5123e320848e915318bc50e48a382b6122c25e489da8c20eea0cfc19f28ad226e4dc8d2690ff1794311486190c21b0c3628ba090c32fc43658ba490af1a6c28f4855a37e53a42ad483588ae18f2413c39b0d1114ee317847d0a7520466ee88b72922261a3e4c483133509be905826e8f6721ec9424233a0aa40c4119909e8f37002c107475383b201e466e83a6802300a4008474580165362398c00d03a6100a28ed1050a391c2e44d889c856b075415a46f7846a4a5237ac02727191bb6a7488d48d2f15048c791588d2305b4348896f04591a460b682690ea6007a33cc87d28f10ee6352869d02c20ee2332c69d04c21c52289c6c308920144289465ba37e53a4499443995b610e231dca231436111450f41c1838212b2313c8a910f609ca30dc03b0179180e3018f5f1606180c7af80ef034e40ba304d15b1a55016e1bd805a8c07076c82984ef03ae40e43f29043038a07647fe8f010052020c3bf8d408107017c39886f722f24d7404182cb2791171e2a0853f2031170e2e18ebf06d63b522e1c36f06e2435a158c603056115d631882cb2461155e1e4837c8a9b002c03b454b839220422a2c1c515d9146e4c386888a1b0f549d7450ba8c645ca278d46928c9139630a93a689af18ec5c342b5856a08aa259c4d51a6111be060825888cf141c9988226886f25ec47991af29fd0fb6222924e87d315040db43bf80520efc59b43c18d3e2322052c03701490ee613281908063169401841bd8aea06f21d9c537185d0e26714865a86db4a34a3f8b4486a325fc19ac65710490ca62fd8c6485af10dc29285c30c110b1634f86a70d0109b6136892925090ace287887e8563113c1ac42ada3be4c9c1ad42078966020604082cd1709080e33c830683fb2fac29a8be880e301c41e085570c4d06f61d5803082e3018495d4157923e2a2429a8a86808f05b4023801e8283004c3cd8388826300242a640998132228a080c1f910c102fe27984ef09e2436a040d3eb14e101fe1568226801702fc00540558b8e2392005c08100120b14060807f02ae46cc098809d0016080c0ed893480170fa40054045808a445a005c07f2366055c04e8131040602040048055003e46040058141243a04020a0c20310e6081c004820b028205c488b862309a21354443835904562534097897b28a105c610381e7037a089c311874482832c043328687265e11ec44389370282445c41a83248283079c0de930c808b1344022413989220e541dd408181820202080c07f00aa063ca1f408180fe055c101808103ae04c407980db126903de52a8bf081c723dc0ae8856810303048d9807f8182081c1f6807f02d60b140ab8d130046080c88b850b09aa134c0e281d703b6002c10580a701c62b94207868701ee0a3c49393ad04560adc04d946127b6020207bc2930dbe1a44693860708164f7c1d940e380fe05ac16281571a26008c10191170a1613540e281d703b6002c05380e3051e040449393ad04560adc04d93db01ee0e6c04040f7a7b6486c48e8467010325ac45780290101038e03f816b058a055c6898023222e076c13b80e307d211ec10588351271038e28584d50016247420f846b07750356006801e80ff0fb4005807f15ca101420a81570406082c01880e725de1f2428780d50526214c2fd800d0772038c0f38071020e007c0df83510035038e105800b00fe2b940ab80e70062080c20a87c901aa0a4c006885325de38a4493850f081e029c0e388270dda0a5400f8351003614f440194430f6612fa06ac69101c6181c0b88727077102ee1b88e4e812f520c404407f87d204e4105800b006203540e380f702020a3c305816f02ae02ec10180e704ee029c1ec81fd003e025c0be819128b2050c26d84dd0bf2008c49581c301ea0acc492883b07820eec35b847b0562050446f832910aa3bec4b38061005201fc0ae8034856309dc70e898b128907f60388075004604fc9cb41399bba082c005803101aa071c07b8101051e080c13b83d906a6069426e822b124a50d41dd813f120211ec0e7851a82031994a4040f781aa071c0b78157001602ec101820b0062039c14982f1013a01c400f80f7012e102c132818d02021b7c005820b07b224940fe813f001e143c286410180160f64492884481ef0a4c0ab82030416002c0188ddd01ee1b7c1ec82b081ef055c149809d00160f64422865b055a4e0206ac00b0176082c01880e702ae079c06a80f700461ac435186b311b103de105800b0062079c06a828f273e04e4237800d0406039c13b80a707b20aac1708545052a2604080801f005a025c0c8945909b61374288883b29ea487c48e847b01ee050416b83298a362c6216bd4df05ae0c4c3f483290ef61e1426b854b1c661bec40580291aa239e216bd4df0c3505061b683b51be204640a086f481ef537c70e80f7128a13944b9832922d239ea155c6972901035605d815705260274005846f001a0a4c178820b0062079c0ab820301ce09dc1ec8949060e0b842a280d51302040400f8097031a099415582d7247a374c48e847b106a0cd230dc70b0352186a4a4c29305ba126c422946100e6107c08393ab129111be105800b0062079c0738157017611bc011809d0d621a8c359829311b35204330446f8416002c01881e708de377405383d92636) (q (ReplayFast.packedGroup 6 0x140c33a856b0cda0ac227ed13d26d112262778cfe890f121403a848718c206a490e8ce4890f112c67281a701de35fa242c41d00e9112e90e8074870b105403a4327883601d2066c5b9019a2dfa18ec36b064d01d603a8553089632fc18e8487070a32b42d68419298a32d465c87a90cba1ff42ea444b875a0c721c2c413063b0c7403a8553090e0e146508dcf1b921f0c1cf8db8870b122418e8553089638940ec8d0100560e141cf8df288971224225848503b233ea242c553090e00ac2428e1a8897112c2434489890e01d42258cb4890b13f42858484870b0e148ae832c863b01d42a9848707620e6c65f8ca9070a1e5c3d794c5298d01d6243831d00ea00a4a61848908963802244c075090e0c74207802909ee45cc3c087c7090a112c70940758912104c03a448980ea1fdc18e8487091237aca6287ad0f8a121420c8df289130e6403ac7f7090e0c746dc8075091236fa247c3c92a1512261cd8cd51b9101d63fb8db9063a154c24384a50946103c6e4865d090a1f1c3f584891a7601d4286848f071e1014601407580ea0e3c3a5407580ea15642a984a10946127c9128c0f184247bc97647f7890e0c742528d4d0f2e1f1c242891b1b921ebca6287f6923710642528d4d0f2e1f1c24287af298a104c7024343894a128c1a1431d8aa60c746e783991bee154c18e8dcf0aa6246c2098e089237121ca6287ad0f2a52fa18ec5530052386c18e84868f1b1e343db84a3093e11323a5c4051261112e251849f0c1e0dac225938b12350c76251849f0639154e0ed8552863b0dac3a5831c8aa707842a984868fef103c6df455383be072c1d7839d075606f44b485531942326c4158c948aa7009c4c48d3b1b72366c2a987f69313535c3bd8c9d225e0904a5f8da492d3321c6728cd119be340427e805f021a004243bc3610675121e43b84871a15154e8a694cc890f38ac2a984871bf60e641e4896907ca532c703893092d3154c2438dfb10ee342c1e489690aba1294250849f17a62f54247839b17b6389c3318988931700f41bc915e890f25a443b8d0b090e375427c94d32975121e43b8d0b0942127c1d683a9198a0e1471387970f8e121c086898983ae36ca4b4c96919020dc4710496986ba11bc2a9cde70aa60d947104951805225022a9c8771a160cec896877b0fca38846ea81d90aa633124a0c4f9065521de0d48c81034e03bc6ca487584024eb2439c79d0f720f1c3478462899b056c06e84cc842b085431592e490cb213c9a38ca490970544a44483b9c3a0dac1b2894088bb037422e91808d571aac00f4475808611d23dec35327564c9a3a9d27d0a5610023a4cf671ed2115c7b642a181f60a82398ccf90ac9102613184088e33069c38c4263834e098a38cc1a11e75098e0d08eda818b03141314401818a1002376c0c50f791ace06287308d23031434846b1818a1bb2078c0c501e11aae0628748856303141584439818a10e232dc0c50cb50ad606282b48d4703144b44101818a040234bc0c50e31051606281448d03031457045d7818a26ca2a8c0c50aa116a6062884a8ac7031443a44b3818a21da23ac0c510c9113e062883a885303144394043818a010a000c0c500010f3e062844e868303141a04065818a019218cc0c506310a06062828083cb03140f241d5818a07520e9c0c503a5064e062819280b3031402c4023818a008a007c0c5001d001e062800680ef01dc0f343a7871e1a22179d301080a11d2178c03d01790bbe241814f25fa462c522406d818a01b40e1416da88233220b0c5fb2601006e281816d0b82504c00d866d0cea0582176c5ef1541093e062869d0d4a1ab415d8340845312cc88b417b89f24e7440641658b464f7a0a1c4e529a23daa097c7e503cd0326004812e818b03240bd81650286031435582ef0d661a8c17886b105da10746c988e5261a077c2eb417b82864d4a0b2c7e50189050e9cb841d0189032620c80c5828603140b2817b0052002c0e381df18a203242cd836b19ba34144c38cce82f705ec4c58753187d05ee214816583ae050e0a18165006210a20b2c1db028705940bd921d028606741e7417b82ca4874077842882cb03140a18165269208a41d3802b02f508a635186ab0d02050c17782f105e607640e28c99192232f46618c8d0cbe0a5c54f417b8ea632646488cbd1986079c12085190b5e06bc127817a82cb05940e293970851059606284f305e20bb44c48165272e25444438d8e82cb00a417982ed02ca34dc6aa865f0016083c2cd85650fda1e0c195835d06c2096469f4165818215040a1851900520c4c0b282ef05e20bcc176820f0b36158c34b88d50fce16a41ae8361225609641144989818a00a44c4898b189a27542a08b5b1b75262e0d181429313050c0d18c7a845308a46d0935f1ac9261e2a088d492ff1b4c18581f5145525ce19783f492df1114a36496781c2187221bc657086d25261dd83d7275d251670f820e92730eec1e993ae926b191c25c4933829a19ea495c0c112530d7412c87c091ef0a5c3504377807a0ddc8af426384c621ca368d4fb04e907ce2c181f28493092c124827725a1100600d818108021a1228dc0a30a3501a63a98068891f1b4424746658d5a199202dc0c100b50c5e16d8d38862b0c5c18a48ef82aa002c47748f3a24e262246cc3991379235627c89a8914b) (ReplayFast.packedGroup 6 0xf7c28645d993e22c7c5248b1916364bf448582011555143628682d302ad14365f982870eb6000a1f4c38711c90f7e06e850d087d0d7e0ac830f0d06002c0048e1103a603d435b91ad09c20d7c308921d04590d7e5fc8bf11512120c0ae4325882a3aaa14bc35f17c648e498b422da2be00ec45641e191de123453c40c18076016a001c003064a4222001c22d0182077482e81c920120784845860d1ed6198c48a87e70fd644ac3f883df00060fa414a829720564eac84685d90826420a1efc60d1ed603040e4900903c2422c48a87ef0e5208b427d81dd0e4a05e2192c419045b03040e4900903c2422c2a081dd20ba183483587970f321e32060c7891d3a03043068f6b22e21d1c102873b02de1e2474e8325007649cc9a284db09ba22041ef822c8e8f1cec3068f6b0f123a748b881c702de00ec0fa820f24e64d1426d815901b60c3c411806c8e7740243068f6b09ea1cec3a38f0b211615043068f6b004e1e2474e91590fce45c4895803b1a56016c0f4906b1c521eb239dc60d1ed613d4785900900be009c3c48e9d0e8e422c0f3859d057e45c40ce85370a5e00ec02d906b11fa0c4c4a083bf0ef61e14895880b0df64d7469582190c6a1bd440e873b05411d1e2a687aa8c1b076c84587891d3a262c0ec81c520ea3c2c804851702ce1834835894d0e8d1eb64a688d48c1b0e641d4907f083a104c844908d0c1a420a3a3c4f9005225043a3877f010645523d5c7ab03b651da3d5c7891d3a00ec3c491608f3325343c4898b1d391e5e014802b1e1607647b5478d91fa36ec4c68663083642223c4c78903521e323c4d06b00961e24444478d8fca3daa3c4c789211613bc0128c3d0efe07640e281d71e164024041905c8f13076c02588888e8f07148044725883a26321d3c3a707e91c5e1cc837c8e13037459342f98d9a0be2377c6c50d7e30ba154c00f05520d02374c1dd0d0d175e32384ba879f0f3c1be41958bae065234cd4d503cd1a563c18cd28cef01a44af4675805200940158e2e84df459c1ad852504dd1276148849c8ce352e4336c40f297919560ce8fbe8ca7068479e461f838e22da2acc82707e9154e1cc83d08a1b002c0069181007a384400f420b841617f41478dae841707640e4839f075a078436a820b0a1e259a105c1d9041207740e485a307ce0e7c1d6820b03c2178c28686550daa003438a85530f82026c89a84de8aa7166c46f8511a69a20b4a2f450d8bc60eb40ec8205041207741f3820b0c16166c30d883b11be20ec0c8851111261e640d48ea48a17187c87c85fd0df11306866880d2021082e1eb83e706ae082c17881d90349082e1f382f10982082c1f383d70bc608241ab81d911be0774a1a420b87ce0f5c1ab83ad0416130412c921d094b129405d44c78b46003a260c3e707ae223a252c36b06e20422251c36b06e23af205dc36b0175128601b83d087b70f6c8e3449f8e4a131c37444878e8e1f24516847f146112161e580a4889b056c04e444ba2f6245221ccbb5279e2ee214fc5c105ba08b2110d113294908560f48221053d0016002821487ff001432943fd800a47a21edc005267d0f660029302870b00143ee4367800a1c5a094c00502510d3600286ee86870014384433b800a1a62165c0051035033600287de80eb00143ed40698cee19c40074043909a2422018c04303290016002844b00d206a467d400580d231cc0188069000a377a034c48700ea1054066403180d200c2066c031000a0334165844b19d601a601e806901a90b2e015836b09e6128c24f833a819b0dac03a834318da112c62293170ef61ea406682cb18a50d0e1b584f30946127c012833ba71e0caa193d1b308ed00161938877225a1dec19d835f000a00c41c281d9262e33d219dc00500ea10547004327890a37141b2878d0675001603a841d064e00146e24327800a128c24f83270f561e243da8343090a3474226803106ba0d9c30d8c60864f00140668075083a106c2858d60859744141ed93aa800b00143bd912d10ed001625084a305960ffc1fe8005098245ca165c7ab0f1221da158c00b13c100c61588439064e121c19180750d2a128c24f841b082a49746b8847108e61a9434d812b026a4c044988a93182e2e341ec83d7027e0b2c5138c130aba5254018916b17690ac621c832700ea129425084a3093e26ac20a8c0f180a143409f8503297a46eca8592c30bd21ab41a682b08a1b128424f8439094a0f4c602443980ea129425084a307aa10e420a867517f5123e34e932088730c9c03a841b082a5474451432780ea1054286866d091e0c9c03a84150a1a19b433a9145094a128424f8b5f180a261499885011712156421c849f094a0c9c03a84150a1a19b433a84a1180a4cc45c48501130a45145af87970692137c4e085528f2f01d420a850d0cda19d43a5c00b07e919d6990869d237519b633684a509460f941ea8bff17a24c8425184a50dae14cc600466d8942128c24f8931071e303a286c66d0a1a0fac1c789308cdb0fac24f84a507ae01d420a8327094230149988b890a0245145af800d0d02156603a84a5093e17942f38553964630242f78c0a8a1b129425084a3093e303c1f08bfa87b701d425284a10946127c20d8415266245146078bfb07b62f72285c0752756441425284a10946127c20a9331228a303c1ea8bfa8563)))) (q (q (ReplayFast.packedGroup 6 0xc043ba87d325fa2a1a491c7fd014e0fd23fec00b14410c462d283d5062117562a680088b6b24c472045298b6216d403a40d181a20eac7bf40d19ef603647268371083a3e0420c8f7d0cba104c7bd832f0aba1a1c7bc85ad01b2393406885d517f21ff4311912d26aa068c7ba8f2d0a52248c6ee49a9935230f40d4877f22f213bc1cd916d1eed26a6014832300f2079ca6a832111aa14fc1cd8ea893370d746f7832092570364495444b88960cb21fecba507fa2fc24c6d2031b5d2626186828b0e290c6e0a8831a930b01e43af4899a63e4bd468b46b1801a2c6c5438bef059a4a7423d848328e22fdc32086cd1132355c0de856b0d6125de1668b1a92e754545fb496f8362251228cca8915022a14222829a87fb146493c8a8884a3023c16583fd0e86094440e48a982960544538436f91522892106c20d06de4312431c15329e52056169806a80ff1064a5c807f07a606ee005897280ff04f420e892712de104c148807f240a1064a5c800b0e8a20541fa88630732028c0dd8471020e01624b7c13d052201fc90284192972002c0e3886392de0fd201cc03922bd01fe09e828f05221064a5c800b10c6016403f897312df0e645334969805226b24b3d44303ae22424a0c2e124c11fee00387fb04e9203e4a8880f1c6924c60d48eea924737e42099378923714a41264915865e195a486c1e7002a2cba484c4190d0d23f61de892491e706c4351417989f605e2453c25d06160c3445348e9a4924bd4911482f816a1bf438191910fa224d441740b7816e2fc23f8c2e101361f0221ec2e10fe11036206843c8d5700ec21d45d9837221e221dc00d0d550e3607794850016457c01d843b071a126c8af803b03be083c0e38c7d09590e36005800d041e071c1c684ac887703ac0058b0122be00ec12c80e501de00348e9849b11d2107420a921d0bc610ec2be927d078249d42959105110e27040018837129a1764040813291d315f434348bf8502384408348bd855e079a43bcab102fe2bca434d21d03cd216e094874103e5210632094e4906f000c82d902320aa415c14b8f6089d70034275482d82a205344f1482788363a7a411c1c91ce1206e8b784e8857b084415e480d8886507a405c37f0666345a16dc31705b606f48e947f7841e0c140f346978d2e1c523f8c09b01b11fbe561941f15a51fae12e88a68beb2d442fa8bb48fbf06e445b459583ee02740184591833a397a2b1d36d2366158a275c59109d6165426f47dd85b21a0a3d7d18b0b8d1a462a682aa8c2b1a7c8f145c7829a11fc6424519974a0b445444517802a061c20844cfa50602d222ec5810d8e4bda18ac05701a908be1369344843303ec31883fc82d70804a5b80ef03ae002410c805702d61aaa10cc15903b207140b587e5045e171c0eb830f0d3a49d434d911709aa08ac30180bf0012015c1ae868306f2117418a85170a32133c10c85b911ca43cc30a90868a33487c20788408433133c2dc821921a23c7c8b4901a899f05a426785190f5e3c8c78e8be31e3d14660b4871f0ef61a444a890128a2f146428b8ff28d2305a438f871d0ef61cdc4a8935f213d08be1178dff1ff603bc3ef422f8fba3eb40ec911709a213540eb90bd01de015c075909305fe188c0d088e51ff608bc12686910c051f7e0d090928fbb069c07790928fb7126c2b5927c83070c140c1425b8356068c12d47c9a2de222a3e3c0f300ae1aaa226d1b3138a11323e2d48311310ece1d98bf88f870fd43dac3ad06f91eb6222931123e225ba3d5c089024645fc0ff47998a6a2d0a36dc6db04e508ee1908df104760d8a3a8c15502a6285a325c3c907750bfe98982ff0005144e0a98512890b192c3a840b9817212123cbc4fb22b1031609a80c48bf317e431245d98c961762377c6c90ddd0be62f182f88d231a4411540458fca01123c6c0ef12191c6e257871a87ff167c1ff478985ea23ca3a3c71910b509b606d826c831730644fa416f90fe062a05dc0bb106d05160b781448e771c5413582a88ca7519c0d386528cff08149a245738d9e15cc33f4729a4864aca392c2d900111b6e97991f28d6f11cc238813525f109c63528869068209c233ac2bf013618360dc81e68bb306fc15b458f820a5382286c5f90b1d100e33a8cf31c9e008477043d1875252e21afc00d0a1a0fd21acc15105f61dd4382919d0f7e2ab2116c6bf29b629ba06cc0ef01b104f620e862281b30dec3f2822c80131b6c8d6800b07ea0564187869f01b203cc00484a122bd00260ac80d901e61b6c8d6800b07ea00241c8801f00760d7c1cc8683079225343e0830f0d3a4bb41c7839b09c2100c22384f1243a04cc11e90d881b346b436d800b07ea002408b839101b2037409e86db235a002c1fa8159061e1a7c1e8835909ba1764341800907c6072c20180dd01b604fc09981c512ed17668d686db00160fd40ac830f0d3e00241cf85d9010a045a2ecc15901e602f4250c03d0941154e1fa839107a1100e0ac855301e608043c991b308521b6c8d6800b0012100c1fa8391010a0f8c0e2943e8aa7056418786830db60d7c34f91ad09c2002c0048e1103a6096409b83f507a20e6c1c78399117a248a286c5d30aa50d7e286868306be1e4c4608201243a21d430888bf11d23f321afc35f0a1b1a0c27083e902b20c3c34e86db235a1a0c270800b0bb2) (ReplayFast.packedGroup 6 0x1dd41f892ed0fa627e4264829a804f3ac4726800b1c6e009c47d948b07ae27ca043c08f010e1efc05a814b148d021e04786fd010e46440f7923b035e2c1c0f383dd04162c1429c88e480e33ac40f481f51ce6468c102800b13f60804058831b161d018e46081bd1d62393427a94351186002c2cd852f0a6a01c4739819700c607a40fc88e503c607c40e8890f02f23aa418983991d4907c60de8eb10b3e167427a8c5900ea18a42278eb3101216ac1ff88eb02f1078e00586fd0eda02c49c4820113dd07462d985b11d0212ac75541798a82058c38f871d0e421cdc894817880c7002c0de807100c61192038c1f50772083c472830b0db20a34214945900e1065e03c81730aba39cc3fb81e9234506360c087e51d49060619193db12a21e043db877b225613bc460921d0c2206040d59063000607142298fff189e244c36089691a56488c0a792a883031844460832327b625443c087b70ef644ac01484ef1d5a3acc0e284531ce6313c4d889690cfa34aa00fc49b003e1694374401f87ce007c30d82f103ba1b3c00685a507820c642f38752803f007c0a0c3ad05c5007e2f381dd041600342d288d70302050410480850526063400f414184161b3c2d283c10632235c321927d07ae0f9c0068753001a082404282931036045c8dd87bc821f0fac104810b174229c408787030fa2065c4308140832f042c97e81d1174d043e0f1899507ae042c0058ba11736078408788610216065c53841e3821629c40058ba107ae2e6c0f0810f051e21840cbc205158605043e59191119505065d2852124ae4f3c9678b9e821f002c505919d07ae2e6a085c3eb021e0a3c13b819705ea002c50f8a8517e22c640a889330ee21dd4382828503c6043c147819705ea21840058a1f07ae2f540f881970016287c087828f05ea21841eb86510215043e17a821f0c16270c0878197001649d40a0817d02a219ec3b6919107d60f5c5ea923b04250a168ce83d717a9087e08781971b5e087a087c197001617f40a0810f043f0fac5f8414187d6287a087c3d705ea17f44e181510cf61dc43628607032e0b941f58bd517be219c0878b19040a05040f1c74f17e634242e881a90495043e3b69191040a043a0cbc19703a2087ca0f882508f6065c2d2800d050a22cc36781e3001e190438d914507ae1f22142c6cb043e507c0cb8651095e002c303863b07ae042a10fc2f504ee26544e14197832e002c36580b3253212bc17a89c307fa2094a0f84450b8a4b3c540419780161b2c059929902aa0a0c52441558daa002c36580b302aa0c0c41285430ee211ec3aa821f07de2a040cb85fd051e18920cbca4914b6119c99d819714ca176451d421f8b8a2092059c0b3144907c617a89c302a20c0c0f88213840a2b4a0f8c76d23221dd43d2928d295e0ccc6938b568217054417a89c306061dd43e980b32a2a07c4085851883e32f645ea83ed17a1042e059815105ea270c181876d23221dd43d282e50122219c425804b00f608140878133059a07c40a08bf115ae2094946810b0e4507c63b691910eea1e943e985a50b362f7c56885c723a248ec398817d12cd050604885a5001a126c459876d23221dd43d286cf088a17b4569858b23a207c4a57807506fe06bc5ab86290ab6355c436410f85ea270c46587ee81670fac5f980b302820cd2059c3d717b60fac5f980b307de043c0a0c283163d043e5f2809102a20b94181882510961dd423d87a51516042c094872301ae345c5ae837f240a184c46240b382a20bd44e18bf906061dd43e987a501660f5c1f58bdb17e64c7c412875b08f6037494b84050c8a1a94405847081a7124438440b385ea270c1f58bf3104a0fac32b40a785fa0bec0a88a2281270a2c882402f963602cc0ac82130166050410080d30126029ca388a87005e0b6c5fb82d30d062fd414385d120be42ec18687eb2362043a109c14101a6029c5f78a87029e024c059802f17d2084c5fb868328062fd2109d1d705b505060698093014e51c454380b3005e2e0c16381410422084c5ac821f17ea0a1c145905e8283024c0539471150e2e0c1638be901fa2fbc39787630e263092069ca870166029c5f782df05b2248c5fb40b3814e2fbc5d18093150e51c458d82cd253900be00580a717de28840a9809317d2126c5fb862f0d7a25b44b883f5264a0ef43e587d10fae2a1c8c887b90e061ddc07e857913fa5064559881f1746080456a82eb011e07bc1a180b3016a07c401780c700f601f42c38140814f25cc8928ba3150e0534a958bf501262fa424082d1045a174458d4093814e13345f0848b0ffa0f545eb8091150e052c142809317ee1ac45d1844105ca1afc55987750eda228c38287a50d364a048ce807900f601f4025832701a60dfc1dd841308e1034e3ae896d12e247441e183c515aa0ce42c28d25170603ec151834d036a034c9644327837a0e741934093850a029c2be8092850b029c4b982bf0ffa2a1c0a580a707aa2f5c24586510d622e8c35f948f0ee21dd43a787050f4a52e45fa919d05c20afc92e8b1b06fe0a142e891d115aa06a46fe85d88d634494053c7fd014e0fd424886b117ee2fbc92f8a87124727f45c146b18d622e8c249c2df0c82124c9fd46b18d6225dc54346b197de507494e847b124624c45fb838f1ae21014358818a92631ff45f781530d96)) (q (ReplayFast.packedGroup 6 0xc2098c5a500320eac2a685030bd216fc05b86df06221d2c25983cd107600c6a3a8030803316943cd80190b4a072c05b854d0c7500660de94e90dae17e418c8018816f006c0de85030ade1202018c54d003606f40ed81df11be20da00dc131016e006c11584dd037a056c01841318a9a006c0de822b0622089c8d984d509ba04c205bc01b0456172411380b70a9a135426e81bd062246cc098c1df039604c205bc5a5016e056c3cd81df03964c1409b8961044900c68ee91b3006102de0af80b68037153400d40b7837a1b748b5401b816e06f44ae8407160215ac24583af025a006c1394407816e06f44ae9413075f06f41d5839d075e0f5444d899c844b0ebc25e40b78afa15ec2b781df0d7a0c442d281bd0c4612a437486df0d62205c00c92c703f2089420383ab107625ec30880b68dd30c443c944a9837a15ec2b784a88d7b16940de85030b8215f40e58c8f237e53a413c8b4700321ac48b1890310221e6a358c1890f3518ee3a5863b116d0c462d281bd03be00243cd846f06211a06458868111c9047608e94a48d03239c455467ba21a048c3af463b873a00fa188c74b0b2e028c1884627860a005a310c0d11ee5184e49e88c48c031f9417145df80fe0df2030c06108fa13f495d434385d6023c1a145d39362105e20b8f3e8b8f07e43cd42b182a20ac22c5c3c10b15171608786a885db3d1c6dd412f94ba2a8c52982ed14d5002e005812e8167002c05940a78016029a188c00b06210dbe005836e8b73002c41745b7801620b22d9c00b117d010600580408b63002c3fb45ab80161d422cfc00b0f85003600687c68093003402442b3801a0aca1afc00b06bd154e005855283c3002c0f0459d801a23d22acc00b0ab10e9e00583a6890f002c2434077801601da2c5c00d0ea5100600684008b0f002c4a2452d801a14b22c2c00d0f65152e005854a8aef002c31d40df801a037a2b8c00d0c4d15160058544814b002c05244c980161322065c00d0195159e00585de82df00340b74521801a1e321aac00d06a91466006868089e700344884347801a0d1a26fc00b140d133e00689c08953003425444cd8016273a161c00b058512ae0068732891b003443d448b801a15da240c00d110111e6006860088cb00342e9445b8016123200cc00d0031116600684de88af003422c4427801a109a1f1c00d07c5110600593f683a700340e94117801a045a21fc00b108d0ffe005884287eb002c4f643f1801627fa1f6c00b13dd0f8600589f087bb002c4f543c5801627e21e1c00b14090d660058a088673002c4f4433580162832193c00b14150c960058a248637002c50a4303801627ca17ec00b13f50b960058a228597002c4eb42c7801628da151c00b14010a5e00589da850b002c4f142818016279212cc00b13b908b60058a028453002c519421f801628d2109c00b141d083e0058a1283e3002c50b41ef801628620f5c00b13ed078e0058a1083a3005c0d480d0832f06ac00b418d83523dc20bcd05520c23ffc22d8f02823f11e423b408781b21f02031cbf3174208b45f3402783ae03bc6ff800b0012009c90e80630c4609643f2859b010e237c4e1861120aa086c44940878c46002c49480718a7210c2031c02701de00240758dff001648740e2820f0c4609648af87e5222e25bc26a86ad0d3e1a9c28b9411013622fc3f88611114602da013c0eb001648740ed838d1c220a043108884802f005c752802707563ac2013c0171d4a05e471b84ef004e3abc1cc8ea90a7e018c759865d0ace1f9c209912f16923aaa031c017083a3a92013c01708323a9200bc1791c6e009c0de8eb1002e393401481c51ce6018c4d84027802e021c726401782e60c8c0bc8e37118250d40de8eb1023e3abc01380711ce60eeca6a81f51d4e266c19181791c6e06f475880711ce600a4279832b0ef61dfc8969179002e23542b28eb309861944019860b12be45d40c8802d04ba23f4402402782e623040de8eb1004e50d40bc8e370016166c0318e7329aa07d4753820f114e3a0411c8eb31d5a0a5c192411f82f238dc0b988c1037a3ac40139435005213cc005818d0b36167c03185371ce60cac0fa877b0f0a1dfc107912f0df645e44538e81073608e4754806126d235446b7811f257506360de89a882f3072473981d91c9a23040138175037a3ac42a0839f1d520ec41d68eaf1d4a4f6c2b88dbb08ae197475584151d6504be0e28aee80c713bc03c85410aba059c0d785370a5e018c085812f1d49018e0bc85af1d6648742ce8c5902f216dc2cf85b305961d0c2dc8eab1c9a067403184131d4905e603c855d035e079c740853709de017c2a0818d0fca08a47528e63005225446dd83bf12d21dec315814b225634ac9ae81eb099e0a82085c31324222542043c1db1d6207640c68e3680e3150475284f30052456446a87e706ba266c190912f1d52356c1ab406389de14dc2ce895112d22074304402780c623040de8e4d033a50d4461800b00e20ee47148027041e0c2c062808716760f94017870f1d59021e558800b13f6023c0a980b50dfa1c0c8c887d1103a1a2c25d843f0e8a0152013d4351c9a230c46081bd00c601c471483b9001608240138aa913d20d641ee83e115562abc387941e804f393410481bd033a13d4461800b010e27bc013820b11ca0a4c29c82fd0216) (q (ReplayFast.packedGroup 6 0x47a092c5e302490d961b883651d8909be137910a8327020c1cd8193073a0f541c783a3071a195a1d1c0831bfe13c21cec0831bfe0e6c04181930e96056c6b68399073a0e7c0e9838d1316478c651813726661a7434f87390e7e2064208841f220a19d441b4193810603ac1cd81b7073e0f5c1b084f101060e041cc839d29be457c0c9859b007635b4195877f22f20e8c357874687470cac3bf91790b361d1c45688d50aca14f4328858f072d0d866ff808284430f5c04182f5036e08841ab8361021e19fa1b0c5a50b360e041b091970fc108860db82f504420e06014889e844308840db436186c241ca110c5a50b361d1c8cb822085eb06dc041898b05ea166c2d283e7073e186c191894d0e8e246411042f5873e0bd4041898b070202f43a584a10d121a7c0ee94dd0f350e06042831501050bd604183e50c3602f401b912505ea4c820dbc08306d206dc7b184f5003241bc1d283a303ce0e041b481b70e150e8e1b48083036e0e8c3858dff07ce0f343cd82d90a410f366ff820103ee07942ce849b05c10e8e7b184f5003241bc1d283a307750e960e481dd200241541cf83b120ce41b4331883511ee1a8431e9069204a0a5422a93670b960e948b1921e874b00ec042884c87471aac3854381807605120dbc1d90106009c466800306d24874838860f11ca0f94782854d20de13bc0eb81c5036e41542c484310592197c1009227185a0b1c57585930cf906de0eb81c520aa40042a0805f22b21f9c89581b726be0a54258902486d3020c003834586f6009a17ac69f0a9507ce48a835d088d016e0f482950a41001e0f9808301820eb420c841d06ee0e64110853f0ca613c432e840901d6039402d8037000e0cc4209950b068a499c17a82410472479465180d90caa0a9c21e434580063da40a18f2b1eca0d9422f42f586f6000c20e86230266030407580e500b600dc00383ad0756090411c80d90caa071c2b8939e84433f4c0ce8f6683e7020c1d580c10e8d020e0418e9502c60eac750416381063a540b183451c95058e0418e95083a3a8c0b18e350aba020c74a841908263a7c4c880031d3616b41108241002e183c0e382171ce1058e00181dd002e058c75186231881058e041841d1d29020e04180191d41020e04181631d3e076472586b903ba005c331844b1045058e27c8313081e3a6c0f98e990a7e0bd40ec841b1c963a8c0b18cd30b5a1dec3bf871f22f20724738852f0f2d0bd60f98e990a7e38d420d8d411d461dfc8bc919305ea005a0f9c3a501070c8c0f9832301050bd619182f4810707147388e351d2a00a427c8d410efe020c00b82f583ae07ce725829d1c6a07cc1b442d59a561a5439a41f38b3605f474a802909f214dc19592950ef61e1489586fb0ed207cc73881f5038e1e6c00b82f504821bdc7518e7f27560a541c0936905aa3a64331839b1d3d0e06086882683e734ac37a83a3011e07cc0a58c3886d338d474a83691c96272c73894d5038e005c1c086af0f0e3a7c20d8ea287033a543f6878306c64c5a1b4ce95005213e40e28e710a82456446a87e7225634ac0f48e2906c50d1620c8e9f000610742098ea31d36183c2d68217038a39c219ec28b04020cf2090c60f024234a219bc48505650c262b185250c490ac63638153255212e2092c54d131d042e092810b092e0c22085c35d065e0ac40928497161a291c1888b0f07da0d142488b0b09362c4c31792cb07ee11ec2c0814b01221b1c691833311d20e0407e8019118e542c584833707f2108c2178e171962370c2b0810a85630ec4092c01905620c240928a4705622c341e6847f16160d1400c830906d22c4c3e288e5065e0c4458783ed06fe0e4c22e8445161247fc13943cd85620c241888b0f161a1b1c1a2801907da02441d7c8e906fe2614419436985620c245868a47068a00641f68311161e120c474837f024b04944194309961a0fb4523814b06222c3c1a2858101222c141848b1309064fe41b4856c85630f941584345960e0f4c158c2b106230fac1888b1307da2c342b38a4707ce2c1497e87d10e060f5c93d8b06862354541888b0d07da09c447283d7160e0244289431187ce2c12092c079161a0fb45238125161e007c1eb8b1326122c1a092c59b024a0ac61588b04824b0eb404280790b36291c092831506f90c26582827111ca14cc5874273899e381a092c2b1160a0ccc5868b0f0d8e0fb42b382b7160e0d14584812511ca09cc58984830cf509ce586801907da025c15f82dd15f203ec926847f04e50ade3948ca4824b11142f68435024a04c2158c537161d09ce17c8b0a84e31b342bf81bd0bc609c42bf84190bc6486c04b8673037a1b340eb81c705660e6c2ad4271a3de187212bc74b07321a2204bc5e304ae025a0dfc279001e22940df842684ab1b0c3d642538fb21882096c6970681038634d825281731694070406f80de02e2062c12d018900162f8800484a71a9c13842258b4a2522110c4fb2442127c93341e187521f042e241df8b4e131a0e5c20b0b89025604a855282bf0bac129825510b504c61108958822b116c47782b103c102de18482a8806307e439d401b8076035200cc54d03b600640de8623003616940ef8f13126d00660ef81bd0baa15f428180b7003217a44af854d0b7e16f41d5813107aa04541a9801b0396077c15b87f10a9a) (ReplayFast.packedGroup 6 0x222420c80990ad215cc0f9406f80de01c445a82e280e3009c037869300de001c04381c700e1021e104806f003a0fac1ce88d113860a1c4438bc722c6110c21c40718b4a009c3a3804b003e166c0db83810ba501be00381d7003a1aa4087806f01de20ec102807080df08140378071803a1aa41eb838904c2001c2d185a7055101be1cc820500de001c2d185a7025901be104801d0d5203bc13b80070b4a13a40e383d7091a14241da80a4800f0f5c003810f00e201bc00e801f0b4a079c1048205010e09dc05280b30c0a181c1308353018a02e423c850901de20ea05cc7db1ba502ce06d81df04ea17241578916814b00741f588e506221b145a083c500a225d2043c00700e247cc102801f00de16942d185a7287e35b405283410e4e0792038c00707ae043c1ab80b900e2032c10480b3107501c604380b900e2173410483eb000e043c00e88e522ce17cc1889285022a17ac1ce8ca6810f007405c88e500e20f5c1ab8007021e0fac00f827704ca077c065820910760c446b68b41010e19bc48040cb883a01c205cc07107ae0d5c003810f0172107441d40b9800e01bc08783d706ae01c40778dff083a08ea038c3d706ae001c087806f00e20ea405c80cb04ba37fc11d40b980de169403883a90a1e0e6c1eb8357000e08240748119027202e411781f50b0904e6188801d11ca001c08783eb04ee2d0438881e0823316942c440e987ae0d5c0388209016602e61d482b5000d02ce003825d003a012c1ce836080e30f5c1ab8007021e168c2d3806f003e169434380b304ba09ac13481df01d201c41dd80b90aa235b497c839681d307542d2801f117a1772059c5a50d0e0f5c1ab8007021e01bc05980cb9e26031607783b481670f5c037801f0b4a01c405983ba8173007c2d2859b080628a41908df102320834371917680e308241f5801d11ca001c087806f06220a240388b41120102ce00f85a5040a24940f340719bfe0742037c06f000e043c3f28027003a4f6c104807080df1694031d21d0b11001e0038063040a007c2d2801d0412221c367806f0b4602cc0f3406f8d9e007c2d286f9031e190c486400787ae0074354801f0b4a0824443806303ce169c2d1820500de001c059c3d7003a1aa4a1e82210e2a2492037c063040a00743548209110e01bca1e8193044101be9a288df1181018e00e86a9004e180200ec2090039001e1ab83eb06c2012c02888c106c60b0c1cc83a9000e4974243401d817201bc07480b3034a129403780e90166032c2f1846d019602e403782e30c32178c2e6801d0b461b5417086e700c502ce2d180cb017201bc171844f0c5209dc2f185cd003a0f5c1f5817d06ae20ec08780b3040a064406294b50272153c4128d088273238c5d040e9a43a032e2d282ab0c46032c36a861d0bee02e403783d7111e20ec13b8955124e169405f801d0c160fac00f859b03ae237c10281c528221be444b83ed12d6086c457896900fa00ca065c6d50c3a02e403783d7111e20ec3118277124e00742d183eb0b4a0acc1558155073612442ad8485035e10da037d5030b4601bc1cd8027009602e436a801f0b4a166c06591bf044209e42fc81470e3206fc13140cb8b461b5418c85e300de009c1eb844f0c320a3c0748491081a498c2f281390cfe032a09cc01f0b4a0b844e381e680df009c00e80b90b460f5c36a801f0b4a0eec09c813d237e1bcc102806e827b09e4227814709e104e605c801f0b4a0eec09e8853004e1b540e1401d81721b5400f85a508f60eec09c8027027a214c00e81c391b20aca00ec1390172007c2d280270daa168c2cd801d237e09e42fc81470e8e10240dfc70b139a14f422c401d8b4602e42d2847b0f8a007209ecd6d0b460f5c4c6920324c6223c22792970de104e62d2847b0f8a02e42d183d70272223c171801d889e007400f85a507761554102813d072a19340e18868827b007c2d2822510d100762d1844f0c52186413b85cd07ae1b541f582bf05c21b9c102801c827302e441d810f003e169423d83bb07d6195c1028139072604f422c84670a1a26049d68940827b08141f580b3021e02e436a85a50b36249c15986f903ae071446f885f1122005c489889681731b541cc81bf027a02e20aac3b91cd104f60df82bf080e04f43f282770b460ea41f583d7073217342f1844f05c218a4102925d003a22ec031836527a5018e15f827707d604542ed80630166055446d8a70803b045433c848707460bec3ba8705003a1efc8ce8ade803b1afc2a7801d10ce25d4241808f147906fe20e86d5124e1f9420381d1012e168c04d8331037d101e077813c800f234c00340b98c3a071c19880b8846f197c11b8ac0877308141dc43f9826e147a1f6ca7109b22a12037c06f0dd90f362939272874b007c201808313a216942cd88d5134d0bd62348568856b20ec087408d811a02d2020d1ef05ba446200fc2b5003e01041f382f1075a009c41c80ef075a01041f380270c36012c17a882b0e15007e15a83e70412007c46f42b580820f9c0e481dd075a0e7c17880270c3616942cd80870a21094e04280d481672e9c5f986cb0165082e445888c8397094c0a0c1a9002d01060a0820904160a4c04280ed07ce08140a083ad03960f5c41d80410712168c2d382b48747195c0288486873b23441884371836e0dc4001411f88ae))))) (q (q (q (ReplayFast.packedGroup 6 0x174032908120163c343a3854912ca016c0da413f86ba012c0db854d02d600ac7b793170ef644bc07280eb082a42140068145083642048058849211d00ae02581b706ba13e40b5802b0fd21dec8978057027e03ac07280d5001a106c20a805d1ece1d2495d413f827e012c0db835d09f21fa43bf9179005605ac02b8d6f08763d9a09fc02b02d6000c09f862309ca239209fc16b00563dc402581b706ba13e43f487810f6e000c2e885cf08a63dc432f8f61009606dc27c87e90efa1b943bd8313098a06b40ee81c70e5a3b7479f87d325fa1b02015c04b036e13e407580e500ae000c2a6835d00564c5c3c087b701aa00340a28065200a4a5446a801f027e188c29a845310660174025847b02f20b4c23d86bb02d61244412806b1b4e2f045c882d900ed05e61408011172504fe07580e500ae0354032854d001a04fa0b5d21d02d501a6305809700d105ae0e2816a828b015c0a2416b83ae03bc0b5406981361a0c034416b83b215341a28057057612c488b84ed119a16241ae83d308760eec1f2837908f6103c12681e501ea05e4308809b047a05aa0bcc8e500d208cc3f4877b0f5205e4100821b11a224145e387e3179d086e001902320ae2f8c82d4179809608bc136821b112605e456e82fe849b03940ec911709a223341a2804b011209340d886db062205ac11e88e500d208cc10d889305fe05e60bc827b04590bfe1f6856d02962a7211ec2ff0c22197c1d3823d0c1e000a15dc0570b3a032415d86a50d361a9c02b84470b3a445c38a84d124ea09340f244478ece26241b044379e4e068420b443586660ada1d9c3250a720eca192c447007254ac5f941d383d20c42056c039224a2fca01cc325015a012c01780390cfa2b6421b84348073111c257801908f6195c23480ad009610dc5ae832500f202c43818773007205643ea8ba68073111c0568039064a012c03c80b10dfe4624545815300ca2c7c0e982a51306505a056c43716ba02b42368447163e11ec2578a8b0cae0fbc22b8be488db02b423d8447095e46cc32b82fd071e49b423b841521f111a603f845f889e0eea22bc0d7088e0c94017827705222e9c8938d190ee22f6c3aa925f27322e1a056c02f086e2d7422386c7151602b43ee8683170e0afc3864437888e12bc9028a8b086e2fb45a38ba708ae237c94e445788f6184c227c38f05f9111e5fc843d8a6a00ba21bc325005e11fc21e8ad9086e10d621a8b5c887b1b1c4859256886f03f423f802f0d8e0c940a9843d086e357a21ec02f0d8e495c3e887f512fa25e434786370c66168421cc4ef0a5e141221bc02f25960fdc8a2837f005e1b1c92b87cb0eba12bc21b868905f910de4088201035e06e44bd84d6886b0804056c0ad174d10be34784890b41109e149812f830e0352019c8d50aca130c2e88032800f001c0974411800e171a206c0070d61101e00385de84af001c12b402f800e00ba005c007001501fe003807e87db001c2dc43eb800e16da1c6c00707190f9e003887687af001c2d843b9800e167a1d9c00707650e9e003879886bf001c1af4095800e02521d2c0070ddd0e8e00385d6873b001c2ac4397800e0e9a0ddc00703750e26003893483fb001c0fe4381800e161a1b2c0070a950d86003854481ef001c07b4157800e055a101c00704050156003805486af001c496418b800e062a183c007060d0d4e00386468683001c3c44331800e24da196c00721d10c86003891e8447001c111431b800e4eca18cc007276d0c5e00393e48623001c3cd42fd800e1d2a17ac0070dbd0bc60038a5285c7001c57942c3800e2bfa15ac00715950ace0038ab0855f001c59242a9800e2eba144c00715350a160038b8e84f3001c5b04275800e0c6a134c00705f908ee0038284846f001c53d4229800e2cb2112c007179508860038b3a843f001c5e2420d800e2de2104c007177d081e0038ae6840b001c11441e1800e087a0efc007169507560038b4283a3001c51f41c3800e2a320dfc0071845064e0038c28831f001c5b54155800e252a0a3c007129d04f600388dc8273001c4704133800e2eda08cc0071541043e0038bcc81d3001c60d40e1800e30aa065c007181903160038b968173001c57440b3800e30ba055c0071669029668c842b10c902664a8877f22f21e1437d877b225613dc627896926ba4d849e480ab25a9021e003874480e30774037c49b00e2006434385e10bce49f41e0806f0392025c076808501aa021c10086d3062e20f43c984011456041c000852a810f001c3cd8831052501c600380190d0e49f41e0806f0392025c0ec84e10f36107420a91b3095a473c9d592852216221c1be883b040e20da037c06f010a0c52037c01922be186c1788037000e162424d85e70bc20f042c586d30a9501a616488e4803f13e48be832c803b08d4301400787ce001a00ac2372885001e1028007002a0824037801d0d52099412e827707ae169c2d185c5014a03bc0eb8e29076a0c6403485e90a1220ea00ac20900de37fc03782051c5246cc0378007003a0fac2d2899300e2221c9d68191031e000c26e8527002a04cc0e3822b010e20ec1d283d703be007c1cd841b200a267a00fc01f0b4a0eec17a86f0810f020c0018413083a10640c683b5013215a43078a8e80e301bc4c991b3000e00741f580db01c20ad43f28413083a) (ReplayFast.packedGroup 6 0x2ae26884db0a46149c118867680af215422c40558b960612027c483015d003602783e50019013e198952b001b0034165800d00aa015c027810b04020ce409c888307e24bf43e5853723220f845a383dd11420f4c181404f80ae02ac02788d11049013e00680570156239494c83f1009e11ec23f810d03d650742648449080a0374322850107c249dc1a484ce8157003402b929907e2006404b82f9057e21ac0f5404f8272015c00682cb009e0fc417783f500ae1f7494c810a809f003416580570032220c04b82f902160afc0f587af18910036006831100aa013c341885c809f02ac027805702a60154363801905be295c95485372446495c056847b1672047c47286d9054a0a440b783931065047e02782df074d02ae006804f156a220c09c40a58936162493e85e70801013e02a885d001a013c02a80571472120c3ee80c7154d013e052808f00aa160c29b804f14921d0440e8d4f0a6a068c0d08a4311ca0a3408240a580ae054c02a8061a5524bf2027c05500ae1f4c38287a524464bf46f4847b0d1a01e4027400d84020032027c019009e20cc524404f86fe0e3c08f400d80aa042c055847b00ae006409c804f25321f14006853700710036055805708fe015494c8b3908f60f4c59483ef16620034052941e801b0f4c13b827f10fe2bdc06d92051a92184c0c48393072a003409584aa809f04e413880ab27c2042c09c80ab08f6295c1f78a4d009e09dc13f8a43240a3524309818907261164311404f80aa02ac02b8153109e20343ba877314921c143d287f507a6292c08f919d2566151c02780608273239429a80548157015402b92230fae1ddc100810b109e234402b80550402042c6a982bf24461f5c3bb80ab0272213c13b82670bfa145c8df852d260904e602b805524461f5c3bb82010216354c42782bf012e2342055c2010272015c0558af70216354c41282bf012e221a055c13900ae290c94c80aa8273015c02a92230fae1ddc10087d50215031e91187cd2312054c057408d809a0232055c2010215015602b8055021602ac16f815f03a902ae02b816111ca0154085826904020acc0478513018e0754270828b05c602aca5782af07a600ba055c05700aa042c134816111ca080406381d509c20a2c1f382e304ee0bc4361815300321cf43a087550fa64c7425c9257045211ec0a880aa818f015c0b088e504d2015408582010566023c289802f05e21b0c0a9813d0272120c97e89fd0ebe1f2c3e887d7058601f403d91910f721c0c05a804d02c6489c05580fd24a650641a180c70dd60f4c39a85ff055d058e15981af168a0f4c157416180aa1a0c085415f85b20b0c4fe82f080ab015c02a81d525320bc202ac15f11ca015c02a87d70eee338a02ac8e50d960a6c02a844901ba00bc8f582f124ae02ac280832f04e5057e02b815f24b61dd43e9816104e207520b0d2fd05e1057e15f809703aa0b4417841518c8249f4179413581221b1c1d7411f85960bc49248a4a80af0f1402b810b02a20884364811f11a204fc18087750e0a06ac29b919d026a2c6209fc2bf012e240202bc11f04ee08841e2813f14a2521459f86bb02be1f7457e82010c6203ec5578057168e2bc209fc3c50296294208fc13f02c6047a09fc221078a05ac085884f0eea1e9409f83c50442042c364816b02da0f14110810b109e1dc43aa811f044214d40d188e5051e214c0b08af082db219c09a416b844214dc58c416384420a4442e4161a63a2caa08fc11f02bf239429a8220823f01fc08f403d8006012c0db8323007a24ba08fc15f02c609c41e282210216213c3b787ff16320c7c5918b3f14a20064001894d237e188c2e683c907162ccc08f81610945047e01e811e82c72c6436c849d02b2000c184892e82c32c641e2805102c5057e01591b302be46fc203810b0db212740ac83cf0002441a0afc02b04420f1442787750f4a101c09fc333194a04d61e98b22820b00ac04140cf880a058409a847280bb0a440678ca280b706f445b83d6804f05ac013404180822f3c0f8822500b62f1c53e92fd0b5601749548acc80bb01045e7822500b62f1c53e92fd0f9a1ffc3e5875d09061b1c0f4849100ba2dec4b18da70eca15d431882ef054234ac2b0816d0ccd01760208bcf00b62f1c53e848303e2089492f925d17620dfc474404194fa0104320805d17724a5c280869d1aae13ca02ec05b178e07c41128acd0cd6023c24a801900ba2ec4a2d924506fe05e202ec22507a60172020c13f020a23c442084950c8200640af8bb9080a4a5c28084710a3249f42f3804082bf04d424a805b178e16ac0f882250842057c6b8861307ee06d48d087cf0fa21ec4381843316a607945d292b917621a2428d8ddd0da2071c0e281ca83cb125402d8bc7003207c41e9883310de2ec20dac49500b62f1c00c844302f32e94038883282bf041409a812b1082125402d8bc703e208941c9838f08d62ec495c8ba524ee00349d585e7084e0d5209fc651044a016c5e386c70b5607c44ab8953053253ac6a3837f176202442c0845d24921e743d1866b0fe62b34530840516f62ee417380fb06ce10b419d86350c7210e498a405d8a6e2e9202dc3e506ad015e2c1808f05d6057c128402b809606dc0b5854d06ba015c07280eb00563dbc98b92950ef644ac09f9093047240b4426800d028a)) (q (ReplayFast.packedGroup 6 0x1b8429d91650fce45b207cc04d021e0014111815f022a004c43e84b70f961ee411b941907ee494c1bf80b113fa08343e8870307a600bc02880b5011e0ad434489990fbd013605880050446057c08a801310fa12dc3e887030f961e7400c804d077a035e0c282fc809b013429b8333000a088c0af8115002621f425b87d10e0602c404688050f1644b43ca877b000a057c009887d0a62035c18887e921a60cbc12b40d780320ea41d8839b0fd2433486a8d4d1b1a3c62026c04d02be04540028223002621f425b80b10f961e7400c8ca50a6e035c87190e507520ec42af839b21863c6c86e810b1b19035e002815f022a02c429b8223002621f425b87cb0f3a329402692a90f72035c5cd8a71158650641fb8999116e1f7c0d794fc81af00140af81150162088c009887d096e1f2c3ce8ca5009a1ee41e98a7328320fdc17b8a7306f206940eb89e701a70b4c006404d81620014111815f022a004c43e84b70f961e740268ca50a6e2ecc1e98038809b00140268a7f0446057c08a801310fa12dc3e887030162023419980d30a6e1454935803900960014009887d02b9034e199895b04462ecc344837f0af218cc31b85310a5e14dc19f40cf802629dc10480b1000a088c5d585370a2a05bc5cf40b184ea02c41e980d681630a5c002822302be0454009887d096e1f2c3dc81e303de506492982750a621f348c48335037616041c187f90a5e0c440f480b1259a370c294890f0eca40440dc83c2816303f4088407b80a202c2009c00502be033c00980f900a2054c111802f09764aa456187cd231200e4538804f16de34940ee807525ae06ea009c07b052e001403d8013046e04c4048812880f7004c0028179021e07bc098809102d9004e0098310809b043c0f78acf12165292009c0050446033c07c802108aa0f4c009823701a629ca009c0050446057c08a80cf01f212ec3e69189009a07a4010835d003201ec0b88155028e043c4fe8483041a06e469282bf2512004c37587850e6a06cc80f901d12a20e6c20c84c082e303e41e9815f022a1154002822302f22ecc2c092f70ff214fc0b88531223905e6067816f800a120c020804b035606a4001828f001a0b4c0ae910b0cd2075c4f3415d86fa04f43f28fa281f30104067800503de0a5c32487cf0eaa06ac0d18003051e0fbc151931d0425034e0a9858125ee1fe427e8170819f001406780d301f2088c28a812987a629ca07cc0cf14e214dc11b40d3852e033e067827501a6035e29b832681a70d7400280cf03de137c13a83ff087e057c22d83d3066a1fe42b0855f0a5e0cbc24880d31da21fa4013877b12421c7c266862b0b9e539a067c00504461454067810f17660f4c29b8324819f057c22d8005044612ec3e88703016a023c28a80cf01ae0f4c56240d78446145424184bb0fa21c0c05a812307a6057415f8d2528f9034e197849121a5033e0af845b0082001411184bb0fa21c0c05a808f01621f3c3c880d3019e14dc1b982b506660e5a067c44f05fa088c22d84bb0f961d745618597072e124496b80cf16de25ec6ee86310f55034e03c815f064601d600c849108bd00160af821f000a14dc5d0400582be01040b7800d07a6034c0af80d700ea2d4413d800480eb035c03a80d302be0f4c5d6845b043e083c02080190bfa03e49429275042205f40d58623233a1bf48c8875d0f3a48ec6a5924915922ddc1bf81890372015a07cc5fd005649d4905840681af01d406982d302be0f4c5d6845b043e083c02080d71a4e459c1998211194a35f40d581a90f42188c3a785cd0489035e21080750082057c1ae860b16a209ec082802b000611443db88530f02442c03f8c3d0ef101d60af821f07a62eb4069820f008209dc14780050bf652f442983f7066632943cf87bb28324a5c5de400596a20ba4107821f0d762eb4048858108b6251c4a18bb50bea035c10c800516ee01d40bc87590eae1d543d281290fea0e1407e80f9262a18b42b08b3c82f3035c12d407581ae0ba41078bad0122087c2c0919d193e1c0437e8ac90eaa0d3403a81b9057a4b820b7c6911791034e0af8a788083034c1ab815f003205bc5e38179179e01045e085ab264a1f4438187cb0f3a11f40f8818507a62ec20c2c135194a4674199804b027905e60b7804101a6057c5e381f106ae00644ec849b07a604d45d8416f8a6a034a0b6c3d3176505ae1e98baa81a7057c10f8225046e003414380d3021e27f430b85d1041a1114955816d0265034e112800d050e0d5c0bc804b02be0c5c10f801900e205ac00191b3088a04cc11b832f0936034c104893900d6473c18c416b80e20d5c0bc804b046e057c1128317043e09d400c8293093620cc1e9837f0e2e0aa41998899088a04cc0b7816a82f308940af821f04ea05e40998445249e1f3c40385ed06ae00640c28277104217340068e03021e01c4197849b0b1220cc07783d323de107c16e87172416206a0bcc357044a05e40c2c105050e00320bcc35702be089418b821f046e0f4c0b782a902d60a4a0b7c0fb01fa08340b6c4e7041105ae13a8091259e349c8a2820906660fdc92b847f10e61f2a0b1c0270c3604e20b0d2d90621057e1f2952b06ad054624b9332827b0ea41be413980a60c42000c00106b504ae3138104823f1c640138e6a8217457410e40dd8c960bf2057c8b705f9) (q (ReplayFast.packedGroup 6 0x220c02e801900fe0194a6f870b01520c9401783bf12d2052c9548c9f25fa2d5a066c6d90076196a055c6d90402075ca1f850b168e02ac0c840c78306102205bc483029e174405b828503be09f412a40b78ba217bc253844504f102ce00c841d1211026e4488027269901c6188809b010e0c1401c80b301de0064197833d00e250d400b8891115e07640e28c3d12d6182444b407181360c440438305001a0064038921d0b1202dc52082d315d502de05b82d30a6a0742038c09b0622021c1828039016603bc197833d003201c405c80b715d502e6a90841b002901c6197801900e2126c249893907ad02de29a80b8816710f456b409b8622056404d80b3268a46cc21440b3801a02cc05b8039062252140ac80c7019a1c9455c8ad90bde2afa066c02b008b50fc07987e503b20714022855707c5031e01c8311290a29045758ad705a600ac095943f03ae513a05bc28704f62aea059c31100321b6434182a500fe46fc0e381d70df210243858747015225443bd912b1a5602c620b81a7086d02a6349807f06d61c2a04dc31100cb036c0ac879304da2adc03292750db61a7416c830e80cb009c0ac8dff079a006c0a280b700ca01da048c31102c204dc982408d8a0e119c20f8915011301fc01c407d840210a200ac0152869013e153804e80f74cc423393810d6d013e36d8226807b0634041403980724494027803d007202246a2807b15ca104c9ed404f807200f40448d450a72056ca8a81d7009e071c572807d082606a405d408986ba00e401e8089009e012c29c815b2a2a071c03e848f07bd01f600283a511a20b84572829307ee023403e86a2811b0d7443c853707660c8408d81be809f0c140274089925601ee29c80392a2a4494218403d86ba01ec0028089011a35b406a88d100790236044835d00f60014188808b102202341d688d106c502361ae807b062202240458811007200140ad88d106c60e641f180f2811707140fa943e811301ec18885390072545407780890116071c0e281b912c6072a045c0ef037a0d740ad9515102220ec20e87e503ce0034170829311e60ed2044c0ef00f614e401c951503b2077421881ca80fb02248ec8537040901ee8928038809f461c4c58150809b0014141800c808303bc00440398a720104002803906ba0dac29b81570326062c4688371104a2b9423f8405037d01061008311008214dc0c98207040a0464028814b011e02d437e870323221f4425c83890d16521440e828b02fe063a020c5370326046423f8483037e124c059403980720c4429b80190326081c102808f00a2054c05a87030fa20e8c25a86d305be11ec3428641037e11fc08c40398a6e064c100800511a2507a009c01901b90016002815f01220bf2002c09100fa013c0268013000a01041de822310fa003403d803907ee52f40458815013501ee43e822317862e7c1048a7705a601444df856c8073054c11184b90fa21fd438187cb0f7201ec01c941914e101ee028807b016a048c046409b94e2110c53a409180fa00140278153009a057c00c86790122082491187cb0fa21e74381818502d502460af804d00fa19e4002804f02a60134111801909721f2c3e8879d0e060244087818502d90246002804f009a088c00c83d30136024411b409b82a612e43e887030f961e740c28a730123034c035408da452118c230842f021d01f6248804107de00140278153009a088c009801900fa08dc53f8a75088629c41e98a730b0204d4006808d06fe49243d087a70f3a1d3c38387f3233a4c5493581a30356198c32c865d048a03fc108920514b10236006823707a629cc2c083ef14ea29fc24882231066497430981d9010a0774531809b062a4814461863125ce296203ec04107de013c0268013000a057c03e83d325ae022c241808d088604cc0638b72811b120c01780c716dd022e5dd8443064901f624883ef02a6006403e810f17762ecc2218091007204d4006808b06fe20cc92e807916fa0adc17380fb08560f62045c10f02a649243d087a70e9e1d5438392b3233a49ac08681a30356090c98e8211240a2d5203ec49107de054c97e87cb0fa21e74381807d13fa04cc154820d0886467492e802f00960dfc1978e191a2d01f697e87d10e061f2c3ce848309220fbc0a992a900fa2ea4562844317360cbc0068da7011a2dc203ec1530032035a027c04d0026001402081ef009e078c03e832701160f4c248832f052e00346d383c30622023632685d925ba119c18a89a31a91022e020804f07de078a03ec44300fa1014109404f852e01340f7862f04ea004c002804125960fdc03e804f064d01f6221807c809f001402681ef02be116c99287cb0f3a18bc111827525960fdc3e9801300820f4c19a8581009e01f6a5e8212809f108c21283c7024e0332009c013009b09c402040138162057c0028013022a01340678bab01f2022c111887d096e08249548ac70fa22f0c298893f127629dc381808d0f9a46240548b9300fa013c0068b7505a606e494486e10dd61dec39a9173036640441d4901c8153048c05480d3076d03e6104811d00a20f4c5cf40cf802601345e183bd019d0136002822302be0454009887d096e1f443818041016202343e687ff0f961ee40268155028e043c11b862f24a650641fb80f905524acc1c1807d297a04cc00683fb05a6) (ReplayFast.packedGroup 6 0x5d402a8057010a07240ee801d006200b41be83d30762028c1008293008e045c04c40a3805a05cc71484bf2886028ca90844a80af015c00e8055017a0f4c018802d06fa4834137405784ee00740b9800d00ae015405381e7012e02bc10081b9000a00b4049837d05820b3c1e9833317160d6443280c4815f021c02b40a782e6071c1eb81e900aa015c006817502ee00741ae802d06fa040c0168173097e028ca2183f31005015e0b9805703ce0154006817502ee00741ae802d012608d41be83d306665354051944310060cac3bd912f014e08040dc8005277a14d418d40a7835e00c40168071124a0db46a68fc503363a1a04fc52d05c10266957809f0559015e182802d003a01541f2829301b605cc0e383d703d203b41be83d300ae07dc0fc840d04ca0bdc2ca8099060e198204cc2dd0b52227202bc02d02e612fc051944305aa200a02ac32f003b016c02a80990522077404b81c9003a237c049401d8622003400e802d00ae20ea04cc05503ba07240188039012603b4053830d040200c404980a7001a007404c8175005a05cc14580af12be0c940c880b8815f00b40b98651145612fc05193f12885029e00688df23ea020202ac05500b700b40d381a90105015602d8055014e025c192817303ce021c10081b9267a024a053c00d00b605cc02a81e7014e08040dc80810125029e188800d013200c4016828b012608d405381a90b21029e188897f12be064200ec093083a007204cc01d0125016e01c80550112016c1008097005a05cc33a93da80b7021c01c405582e6071c1eb805500ae016c0e3817307ae01544088305000a09dc0188293041645148ef86070b2e0fdc20983d50026080c2d4810105c219341a8405b838e05cc1eb80550072015e4088031240a19c488580ae80ab09dc1828173038e0f5c02b802d107601541558005057e00bc9c4876f0ffe1dd43b5870500620b842ec805b07aa1b5c8f18325000a00bc364817308f60e6c04c85cd0cce29bc1b78bd3115249aa04cd21b066d016e1928657073a4a741dd8a8511922f9a02ac305000a0afc13b802d00ae20ec01793890eea1c140e3829300b6015403dc325005e14d41fe405b82e60f5ca8a839d05fa0eec02d8391025d015e0b981c707ae015c1e8825680af0c1400282bf04ee00e4053802f0eea1c1412b805587aa14d454482e5029a49ac5ec4043aa2a215c8f1401d8062090400e403d8d3a1a7c0e080de806300c41d68031083a010c0188173007a01548d680190826188c05984190d0200e410081e700f6245202ac03d00860034029802d00ad014e186825d114e07e438a403d80860c1401e404380621074006802d02e6010c0de80550622014c02bc34f0125015602181bd00620c440e3805504c2097c12e8419036212b463e80ed0ff50156018807f0525010e0068031000a0a0c0d48368806300340218055006200b4100800500ae4664205809701260b34167837d10762a2a049c02d0281015e0218055040200340ba8005037a00c40168173286a510c051834f059e170448384bf0a82007a021c055006200b40b982010032015c88293ab0372079c8d9824f0a2e02140214057801a001401681730506020c46082410319015602a8311114e0034018805701260262051c1a9005a042204cc02d069d015e016817328690156018831102e600b44678008809f06c402c4031805a00c433283050622013c1158507273e0a4c26e91bb00b2466c05181fb025a1b5c1be82fc809f00c413b800d057e0844182800501561dc43a782470b9a0c4412e825f038e199400c81730a1e03b425681b1042a01543fd4031806200f616c820100ca089a018c1c703ba0844002831100624414115850709ba00f40b9802d027650fa01ec00d003205cc01680b5050600f4027841f2216125c1ce404f805a020c6798173009e1d84a2a8099139100c6188802d038e0064060829f082a4514063837d019a061c018840d0186015c17a40cd936e1cfc3569274818f030420a91450b82382c01685cd001a0c4400281c7057e0844408883b005e1b2405e81f703f207340a483010ee21d3c1418246818300b43118311017a07e4018826b01820b7422682f4818345bc17085a9083d02f6016829c816b003401685c3047e23fa02bc62300ae10548a29152809f00b40b988b90996066201dc0eb01aa1acc01d804e816303bc0ee8009039237fc18884eb0959010609b8160806f006c25684970c2900b60778041001a05d401b819d034e012c0db8d6d0036000c8af846f129a3f4418e802d005e1dec29a912d006a201425783bd05f90106077804b034e041201bc00d006e010402580c1064605cc18281b7047e1074329403780820eac1918037009600141bd8dff0622071c0f480b101de06da058c17304ee0a0c131811f234602c2020c0b506f6010205ac0d906ee0eac01b81730622079c0dc807f00720dec12b951512f500de01b81a700960414078831481570bec9c483ea806f03bc0ee8009017a00dc30d831106ca1a7c2cb82fd0762478a054c20100e100a605580a906f61b6405486250bd60d7401381dd057e080406680c7038e02c402f80190e8e1504038804b29be1c2c01483bf12d225444c38dbb0296023c05a877b0b061aec37e912b07b502a601381dd057e080406680c7038e02c402f80710096)))) (q (q (ReplayFast.packedGroup 6 0x41840c090548027007400280070056000c1ae8f611ede004c7b182cf03920e7c35c82ec802b007400380030fca3d84059841d028610c2009c007062200ac001808b00ed000e0068003000e00ac008c2830009000e0eb8002801700740028311050607a47b78f3f1dba3d8c695915b101d000e00681dd038e0c4400e835d000e07a4002828301063dbc79f80031dba34ac39a878f0f0625447b183751eca4d542098f68800f03bc0058007052200e2005c00700260c1403180070522004c0e28007001a000418281d90fca0a2c43a8011001602b423d802f0d7609dc17e846500b203d400a82950a5a028400b803c802b12640714013800e0044009849b06160c1400091ab05b61a1c1e08641083a0bf42328059020e019c06e80948027001c148801100020c140068277015a007c009840f0836265c00a4013805e004c1698156803f007401780ad002e3dec0098a2f02ae15dc23d814f04024904038401787d20b4c2e88259150a2a040a98dd0802700747be8a2f0906055a008d125000d003e20c8042800f0004003800f03b21f940e2921d222e0c44269804f0022004c41d802d007219b44084013800207643f2921d222e134c188804f002206c426a84d1038a03b4031807b051e20fc4939411070201d40ca4011892e107c1dd83d508d653d2007c01d001e022405d400f803a007c0038001001e021c04b81e911be188400b9435004a04e40e48010801f0004006807b001e004c0409434803f00740038001095e545424b94b9007200bc46f8f7b0c42005c01285350069004e188806f0c1900461cf805a801f01bc09c400b80260eec17e83cb07220122003c01d03ae0afc000800d04ee001418881dd0156071c3b887750e561d3c38980e70496090c02781b10b9a05a410885af01ea002c05d800f003e04542c68293000e004423d882502262a12008c01d01760044002401f8622125ca5c80310525003e06a852d00e62114170400b81ce071c188807f082610641498ae5004600c4408841106bd00060778000800f003c1884001801600cc006820100e2445c26a84d1038a48743f281d9061a0c1400080070522007c052837d066611ec1f283d300820d4c023853500a60ac4140405385a6053c92082c6808f011c11d81c3011e218a023c2d3029e07844ef80ca8083010429a85ba808303841698288803f02fc182835d001a09dc095896b12ce225c45781a3004230f448981670a820c4c00f8feb0ef614bc4d2403d92d6026c44b9169115d00ce000841b00160a2c18683050002001c0068201039e08ac38a841909c605941be400b800e0c4401981c5243a002c90d84ac80170074019921d0fca0df40e2800700160c44002800d04ee0a4c01e80e700a500ce1888001000e003413b80330082025ca1a83b10ce9010600e8311000a0afc05587710e9e090c12582110b9a486c493873f026e147c366832910a204f2019c311000a0004003800d04ee0a4c0738033286a106c01ec277001a001c18880472a2a0004002829301ce00cc23d82c5104a23e432180908067007415f81c70c3e02ac3b8874f0486084404c813c801f20fc39f400180660c14185830d007a07643f2837d243a445c10081c50d0e134426984d502ca107c145829104560b5c00780010c9e24741a580c880031ad43848347000100f60198ca306160c1414580e7040200f48d582db0c7e01b403783d6807b0074003952128860d74006803d083a4414a6f94371b1a1dfc8bc91372792225425f8557124900f6734808d039d00ce0198007001a039c02087e5001648740e2837d007a486c1b0403d803a0c440028277052600f4029c099015608443a6404180660c440028007001a50d416782cd007a01a4092807f29721f7c19684410cea0df409f8a9100f210d201ec311008e5454343927d07821734274803d00824eaa023c005278e00fe29a832c807b007413b8005022a0d043b8874f24fa29842748211048a0c6429a93bc806700741888005000e003413b82bf038e02ac3b8874f0496090c2e682110066039c0114033824a486c49383f903fd008e0e38311052613a48f7803c800f001c01187e5222e4834268840f132e441a011c0070762008c18284190d320df2011c007076204e402a831103ee104414980ed013a09940c385a9013d001e00387e506fa246c0ec80ed0046011c03983ba800f00cc0298ca3000e0a34885837d07720e8401f400780a6328c01981dd000d014e019805700a5016e00e8f7f1e8205ec7bb4057851e442c3da4053862200cc149818704a500ce0198139052200cc09c8ca3000f0034029879322160df42098997083a00740688a950d0e13fc0f982b90592166429a8445000e02dc07440338066015603f81ec8067007413b82bf060a001405587710e9e1cac0e3835d001a0a4c06d8265048609240b485af065e004600e85cd0806204c0be81ad00663e942da8f8d1e9e183c090805f10024a6400840338b9a204c02a8313187a1dec3bf9179006614bc29a871f0abe200202ac01d0b9a3e244148f8b042e3d0a00ec019003900f617092af10e20fe2018d51505c2478c021803d030e14b2016c35d01ba20ea00ec05b003a015c0ee803103920cbc0068175012e01e4016837d07ca024c1e983b10666028c1008005099a045416782cd065a26845484031801a) (ReplayFast.packedGroup 4 0xc2005c00f224a00040058d6d001e545401c800d0006270c0e989830046071c01b400f807200040068003001e00244e180050046004e1668156801f071c0ee8001001635b401c802f0096003400180eb01ca0e3400d803b08de0c948f9800f0e4a02a447688590b661a4c0a78483248219142bb400f8032270c1708021036e00944e9801e801700e40008003001a46cc005800f13862184002815701ee0bf4166929d00d6150c23d81fd24d20c92007c00323661e4c0548159005a50fa005d1252a2a00040178003001a46cc00c80050022260c9c4802100461dc427781c703ba1d3c00580170422003a003c0890039000e0de8006800315340018013000200ae0148682802701040098003290a00ac00680a9007a0a1c13d8b6d045a063c52f814b07ca01845b4404180260104001815900890106009800302b246cc3c9807c802715340004003800615340038623243a0134001807f0a9a004c006403f8422005a001c54d000500f60f48064806f00dc038401d803a02ea01ac67500e100ce25680708063007441c402d83d210a2012c01d1db9008e00e8f60804300747b7401f803a3cfa00bc01d0485005678180211e063ffc83090551a5613bc9ce4003809a00140068007000600ac00a801303b2487400b800d0b1200fc21840179e06)) (q (ReplayFast.packedGroup 3 0x75c3418005012e009c001800b01061f949ed80510881003e3f28027010600140e982cf0029002e00381d7004e000c000800d001600e40089485032e0a1c1c3400b8d060042003c003000200340058007001e005ca8a86d702b6257402e91bf2366260c23a851d0a3e067a00bc00b000600ac003800b001a000c0008005002e025c4c182830045005e00780070016003415f8005000200bc00191bf2366045492587710e9e15fc15f80050a3e0a0c01f400f802e002c001802903a6071c0008d6d0016000c00d94e90065001e0078006802f000400c800b0d06058c0e98097000602c401a88ac801f002c000807f08de) (q (ReplayFast.packedGroup 1 0x76c0ec81c50016003c00680090fca00e40138083000a074c0098014801f001c0eb8003001607140ec81db0002025c3418011064a003c0064011800e) (ReplayFast.packedGroup 0 0x4001800703ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33600 : (runProg 6 (evenMask 217) (s33600,get4 s33600 0) p33600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,Z7424,(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4827,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),Z5826,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6655 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4158 u78 78),Z7665,(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1403 20),(R Z5151 u78 78),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,Z6027,Z2358,Z2358⟩,⟨Z3225,Z6807,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),Z4450,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5530 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z6219,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,Z6970,Z3394,Z3394⟩⟩,⟨⟨(R u20 Z923 20),Z4626,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1885,Z5668,Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6456,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7247,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7482 u108 108),(R u1 Z36 1)⟩,⟨Z1257,Z4865,Z1257,Z1257⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z6687 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4318,Z7697,(R u79 Z344 79)⟩,⟨Z1470,(R Z5190 u78 78),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6827,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z7027 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u52 (R u20 Z979 20) 52),Z4685,(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R u102 Z1957 102),Z5713,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6498,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3683,Z7282,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R Z7592 u108 108),(R u65 Z127 65)⟩,⟨Z1306,(R Z5100 u78 78),Z1306,Z1306⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6729,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4370 u90 90),Z7735,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1501,Z5453,Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6096,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z6848,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4536,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R Z5584 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,Z7191,Z3542,Z3542⟩⟩,⟨⟨Z1063,Z4714,Z1063,Z1063⟩,⟨Z1990,Z5745,Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,Z7321,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4042,Z7641,(R u1 Z201 1)⟩,⟨Z1371,(R Z5126 u78 78),Z1371,Z1371⟩,⟨Z2317,Z5991,Z2317,Z2317⟩,⟨Z3196,Z6767,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4411 u90 90),Z7786,(R u79 Z556 79)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5497,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2533 113),Z6192,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z6907,Z3317,Z3317⟩⟩,⟨⟨Z811,Z4560,Z811,Z811⟩,⟨(R u52 Z1821 52),Z5640,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2764,Z6411,Z2764,Z2764⟩,⟨Z3593,Z7227,Z3593,Z3593⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z4764 u78 78),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2064 104),Z5776,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z2997 106),(R Z6584 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3774,Z7344,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7429 u108 108),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4848,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2115 106),Z5833,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,Z6667,Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4170 u78 78),(R Z7678 u108 108),Z300⟩,⟨(R u20 Z1412 20),(R Z5155 u78 78),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6036,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3229,Z6812,Z3229,Z3229⟩⟩,⟨⟨Z679,Z4458,Z679,Z679⟩,⟨(R u88 Z1647 88),(R Z5536 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2575 113),Z6230,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3403,Z6976,Z3403,Z3403⟩⟩,⟨⟨Z961,Z4638,Z961,Z961⟩,⟨(R Z1894 u38 38),Z5683,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6474 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3644,(R Z7252 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3903 u78 78),Z7572,(R u1 Z42 1)⟩,⟨(R Z1283 u90 90),Z4892,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,Z5869,Z2197,Z2197⟩,⟨Z3124,Z6700,Z3124,Z3124⟩⟩,⟨⟨Z354,Z4332,Z7706,Z354⟩,⟨Z1480,(R Z5420 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z6831,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4506,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R Z5565 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7175,Z3496,Z3496⟩⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z4692,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5726,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2912,Z6512,Z2912,Z2912⟩,⟨Z3697,Z7288,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4008,Z7604,Z139⟩,⟨(R Z1313 u10 10),(R (R Z5105 u78 78) u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2259,Z5966,Z2259,Z2259⟩,⟨(R u127 Z3164 127),Z6751,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4378 u90 90),Z7740,(R u1 Z423 1)⟩,⟨Z1507,Z5460,Z1507,Z1507⟩,⟨(R u49 Z2520 49),Z6170,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),Z6855,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,Z4540,Z758,Z758⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6330 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7196,Z3559,Z3559⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4722,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2004 104),Z5749,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6555,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,Z7330,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4130 u78 78),Z7646,(R u65 Z226 65)⟩,⟨Z1381,(R Z5134 u78 78),Z1381,Z1381⟩,⟨Z2338,Z5998,Z2338,Z2338⟩,⟨Z3201,Z6775,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z599 76),(R Z4418 u90 90),Z7793,(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5507,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6198,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z6913,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4574,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u52 Z1828 52),Z5648,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6420,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3604,Z7232,Z3604,Z3604⟩⟩,⟨⟨Z1129,(R Z4799 u90 90),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5780,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z3013 u90 90),Z6600,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3813,Z7351,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7448 u108 108),(R u1 Z15 1)⟩,⟨Z1235,Z4854,Z1235,Z1235⟩,⟨(R u106 Z2170 106),Z5855,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u52 Z3086 52),(R Z6674 u108 108),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4178 u78 78),Z7684,(R u15 Z309 15)⟩,⟨(R u76 Z1439 76),(R Z5171 u78 78),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6050,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3240 63),Z6817,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4466,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1659,(R Z5540 u90 90),Z1659,Z1659⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3455,Z6986,Z3455,Z3455⟩⟩,⟨⟨(R Z965 u84 84),Z4646,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1901 102),Z5700,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6488,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3654,Z7257,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,Z7578,(R u1 Z92 1)⟩,⟨Z1290,Z4900,Z1290,Z1290⟩,⟨Z2204,Z5886,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6715,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4348,Z7721,(R (R Z376 u24 24) u40 40)⟩,⟨Z1492,(R Z5428 u90 90),Z1492,Z1492⟩,⟨Z2466,(R Z6081 u108 108),Z2466,Z2466⟩,⟨(R u127 Z3259 127),Z6837,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4516,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5576 u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 (R u20 Z2660 20) 52),Z6298,(R u52 (R u20 Z2660 20) 52),(R u52 (R u20 Z2660 20) 52)⟩,⟨Z3521,Z7179,Z3521,Z3521⟩⟩,⟨⟨Z1038,Z4698,Z1038,Z1038⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5730,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2926 49),Z6528,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3719,Z7295,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4026,Z7629,(R u20 Z160 20)⟩,⟨Z1349,(R (R Z5111 u78 78) u90 90),Z1349,Z1349⟩,⟨(R Z2267 u12 12),Z5978,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3177,Z6755,Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4392 u90 90),Z7758,Z512⟩,⟨Z1516,Z5467,Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6175,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z6874 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4544,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1811,Z5604,Z1811,Z1811⟩,⟨(R u113 Z2738 113),Z6342,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,Z7215,Z3572,Z3572⟩⟩,⟨⟨(R u86 Z1110 86),Z4730,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,Z5762,Z2029,Z2029⟩,⟨Z2978,Z6564,Z2978,Z2978⟩,⟨Z3761,Z7334,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4138 u78 78),Z7651,(R u65 Z237 65)⟩,⟨Z1390,(R Z5138 u78 78),Z1390,Z1390⟩,⟨Z2342,(R Z6010 u108 108),Z2342,Z2342⟩,⟨Z3210,Z6781,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z608 76),Z4424,(R Z7833 u108 108),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5517 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6204,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4579,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 Z1838 52),Z5655,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u102 Z2793 102),Z6434,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3616,Z7237,Z3616,Z3616⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4816 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2073 104),Z5784,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3031 63),(R Z6612 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3823,Z7361,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7467,(R u65 Z27 65)⟩,⟨Z1242,Z4858,Z1242,Z1242⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5860,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3101,(R Z6682 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z335 79),(R Z4186 u78 78),(R Z7692 u108 108),(R u79 Z335 79)⟩,⟨Z1457,(R Z5185 u78 78),Z1457,Z1457⟩,⟨(R u106 Z2386 106),Z6058,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3247 63),Z6821,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4474,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5547 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6250,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3462,(R Z6996 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z972 20),Z4678,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5707,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,Z6494,Z2855,Z2855⟩,⟨Z3668,Z7266,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u90 90),Z7587,(R u65 Z116 65)⟩,⟨Z1297,(R (R Z5088 u78 78) u90 90),Z1297,Z1297⟩,⟨(R Z2236 u108 108),Z5915,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3139 63),Z6721,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4358,(R Z7726 u108 108),(R u104 Z386 104)⟩,⟨Z1496,Z5433,Z1496,Z1496⟩,⟨(R Z2478 u40 40),Z6087,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z6843 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4532,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5580 u90 90),Z1783,Z1783⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6310,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3536,Z7184,Z3536,Z3536⟩⟩,⟨⟨(R u86 Z1051 86),Z4706,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z1970 102),Z5741,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7303,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4034,Z7635,(R u76 Z185 76)⟩,⟨Z1364,(R Z5116 u78 78),Z1364,Z1364⟩,⟨Z2303,Z5985,Z2303,Z2303⟩,⟨Z3185,Z6762,Z3185,Z3185⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4406 u90 90),Z7765,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),Z5472,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),Z6186,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z6883,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4548,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1815,Z5614,Z1815,Z1815⟩,⟨(R u113 Z2745 113),Z6404,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7221,Z3578,Z3578⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R Z4756 u78 78),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5766,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2990 u42 42),Z6572,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3765,Z7339,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z247,(R Z4146 u78 78),Z7658,Z247⟩,⟨Z1395,(R Z5144 u78 78),Z1395,Z1395⟩,⟨Z2347,Z6016,Z2347,Z2347⟩,⟨Z3219,Z6785,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z620 15),Z4432,(R Z7848 u108 108),(R u15 Z620 15)⟩,⟨Z1619,(R Z5521 u90 90),Z1619,Z1619⟩,⟨(R u49 Z2547 49),(R Z6214 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z6959,Z3378,Z3378⟩⟩,⟨⟨(R Z889 u22 22),Z4585,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1851 104),Z5660,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u86 Z2797 86),Z6448,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3620,Z7242,Z3620,Z3620⟩⟩,⟨⟨(R u88 Z1162 88),(R Z4822 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,Z5788,Z2095,Z2095⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3831,Z7394,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,Z7425,(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4836,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),Z5827,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6656 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4160 u78 78),(R Z7673 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R u20 Z1405 20),(R Z5152 u78 78),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2364,Z6028,Z2364,Z2364⟩,⟨Z3226,Z6808,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5531 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),Z6220,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z6971,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z924 20),Z4628,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1886,Z5669,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6460,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7248,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,Z7567,(R u1 Z38 1)⟩,⟨Z1260,Z4866,Z1260,Z1260⟩,⟨Z2191,Z5866,Z2191,Z2191⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6688 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4322,Z7699,(R u79 Z346 79)⟩,⟨Z1471,(R Z5191 u78 78),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6064,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6828,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4498,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5562 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7030 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z4686,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u102 Z1958 102),Z5714,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6500,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3684,(R Z7283 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,Z7596,(R u65 Z128 65)⟩,⟨(R Z1309 u10 10),(R (R Z5102 u78 78) u90 90),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2247,Z5962,Z2247,Z2247⟩,⟨(R u127 Z3154 127),Z6730,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4374 u90 90),(R Z7736 u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1503,Z5454,Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6098,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z6851 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4537,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z5585 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2712 49),Z6318,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3543,Z7192,Z3543,Z3543⟩⟩,⟨⟨Z1075,Z4716,Z1075,Z1075⟩,⟨(R Z1999 u40 40),Z5746,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6549 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3742,Z7322,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,Z7642,(R u1 Z213 1)⟩,⟨Z1375,(R Z5127 u78 78),Z1375,Z1375⟩,⟨Z2318,Z5992,Z2318,Z2318⟩,⟨Z3197,Z6768,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R Z4412 u90 90),(R Z7787 u108 108),(R u79 Z557 79)⟩,⟨Z1553,Z5503,Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6194,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z6908,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4566,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,Z5641,Z1822,Z1822⟩,⟨(R (R Z2776 u22 22) u38 38),Z6412,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3595,Z7228,Z3595,Z3595⟩⟩,⟨⟨(R u86 Z1119 86),(R Z4765 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2065 104),Z5777,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3003 106),Z6588,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3793,Z7345,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3864,Z7432,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4849,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2135 u73 73),Z5834,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3071,Z6668,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),(R Z4172 u78 78),(R Z7680 u108 108),(R u15 Z302 15)⟩,⟨(R u76 Z1426 76),(R Z5156 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2375 106),Z6040,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3234 63),(R Z6813 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z680,Z4460,Z680,Z680⟩,⟨(R u88 Z1649 88),(R Z5537 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2576 113),Z6231,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,(R Z6977 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z962,Z4640,Z962,Z962⟩,⟨(R Z1896 u38 38),Z5686,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6476 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7253,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3918 u90 90),(R Z7573 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z1285 u73 73) u90 90),Z4894,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2198,Z5870,Z2198,Z2198⟩,⟨(R u63 Z3125 63),Z6711,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z364,Z4338,(R Z7707 u108 108),Z364⟩,⟨Z1483,(R Z5421 u90 90),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6833,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4508,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5573 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2645 u116 116),Z6288,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3510,Z7176,Z3510,Z3510⟩⟩,⟨⟨(R u52 (R u20 Z990 20) 52),Z4694,(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5727,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6514 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3699,Z7289,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4012,Z7622,Z141⟩,⟨(R Z1314 u10 10),(R (R Z5107 u78 78) u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2263 u42 42),Z5968,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3165 127),Z6752,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4380 u90 90),Z7742,(R u1 Z424 1)⟩,⟨Z1510,Z5461,Z1510,Z1510⟩,⟨(R u49 Z2521 49),Z6171,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3274 63),(R Z6858 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4541,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,Z5595,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z6332 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3563,(R Z7197 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4724,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2007 104),Z5750,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z6556,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,Z7331,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4132 u78 78),(R Z7647 u108 108),(R u65 Z227 65)⟩,⟨Z1382,(R Z5135 u78 78),Z1382,Z1382⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨Z3203,Z6777,Z3203,Z3203⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4419 u90 90),Z7807,(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5508,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6199,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z6915,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4576,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 Z1832 52),Z5650,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u102 Z2787 102),Z6428,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,(R Z7233 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1141,(R Z4813 u90 90),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5781,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3018,Z6607,Z3018,Z3018⟩,⟨Z3814,Z7352,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7452,(R u1 Z18 1)⟩,⟨Z1236,Z4855,Z1236,Z1236⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5857,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3087,(R Z6675 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R Z4180 u78 78),Z7687,(R u15 Z320 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5179 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u106 Z2380 106),Z6052,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3241 63),Z6818,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4468,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6244,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3456,Z6991,Z3456,Z3456⟩⟩,⟨⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1905 102),Z5701,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z6490,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,Z7259,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,Z7580,(R u1 Z103 1)⟩,⟨Z1292,Z4901,Z1292,Z1292⟩,⟨Z2212,Z5902,Z2212,Z2212⟩,⟨(R u63 Z3136 63),Z6718,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4350,Z7722,(R (R Z377 u24 24) u40 40)⟩,⟨Z1493,(R Z5429 u90 90),Z1493,Z1493⟩,⟨Z2467,(R Z6082 u108 108),Z2467,Z2467⟩,⟨(R u127 Z3261 127),Z6838,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4522,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5577 u90 90),Z1765,Z1765⟩,⟨(R u52 Z2664 52),Z6300,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3522,Z7180,Z3522,Z3522⟩⟩,⟨⟨(R Z1044 u22 22),Z4700,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5731,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2927 49),Z6531,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3725,Z7296,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4028,Z7632,(R Z163 u12 12)⟩,⟨Z1350,(R (R Z5112 u78 78) u90 90),Z1350,Z1350⟩,⟨(R (R Z2268 u12 12) u42 42),Z5979,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3182,Z6756,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z525 15),(R Z4400 u90 90),(R Z7759 u108 108),(R u15 Z525 15)⟩,⟨Z1519,Z5469,Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6176,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z6876 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4545,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,Z5606,Z1812,Z1812⟩,⟨(R u113 Z2739 113),Z6344,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,Z7216,Z3574,Z3574⟩⟩,⟨⟨(R u86 Z1111 86),Z4731,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5763,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2983,Z6566,Z2983,Z2983⟩,⟨Z3762,Z7335,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4140 u78 78),Z7652,(R u65 Z238 65)⟩,⟨Z1392,(R Z5140 u78 78),Z1392,Z1392⟩,⟨Z2343,(R Z6011 u108 108),Z2343,Z2343⟩,⟨Z3213,Z6782,Z3213,Z3213⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4426,(R Z7836 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6210,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3359,Z6922,Z3359,Z3359⟩⟩,⟨⟨Z864,Z4580,Z864,Z864⟩,⟨(R Z1840 u40 40),Z5657,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u86 Z2794 86),Z6436,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3617,Z7238,Z3617,Z3617⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4818 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2076 104),Z5785,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3036 63),Z6615,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3826,Z7369,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,Z7478,(R u65 Z29 65)⟩,⟨Z1248,Z4862,Z1248,Z1248⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5861,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3110,(R Z6683 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),(R Z4188 u78 78),Z7693,(R u79 Z340 79)⟩,⟨Z1464,(R Z5187 u78 78),Z1464,Z1464⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6059,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3248 127),Z6823,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4476,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5548 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2606 49),Z6252,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3464,(R Z7004 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z973 20),Z4680,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5709,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,Z6495,Z2859,Z2859⟩,⟨Z3670,(R Z7267 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u90 90),Z7588,(R u65 Z117 65)⟩,⟨Z1299,(R Z5092 u78 78),Z1299,Z1299⟩,⟨(R Z2237 u108 108),(R Z5934 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z6722,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4362,Z7729,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1497,Z5441,Z1497,Z1497⟩,⟨(R Z2479 u40 40),Z6088,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),Z6844,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4533,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,(R Z5581 u90 90),Z1786,Z1786⟩,⟨(R u52 Z2668 52),Z6311,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3538,Z7186,Z3538,Z3538⟩⟩,⟨⟨(R u86 Z1052 86),Z4708,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z1975 102),Z5742,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,Z7305,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4036,Z7637,(R (R Z190 u66 66) u84 84)⟩,⟨Z1366,(R Z5117 u78 78),Z1366,Z1366⟩,⟨Z2304,Z5986,Z2304,Z2304⟩,⟨Z3189,Z6763,Z3189,Z3189⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4408 u90 90),Z7768,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1530,Z5484,Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6188,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z6901,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4549,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,Z5615,Z1817,Z1817⟩,⟨Z2750,Z6406,Z2750,Z2750⟩,⟨Z3579,(R Z7222 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R Z4757 u78 78),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2061 104),Z5767,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2991 u42 42),Z6580,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3769,Z7341,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z249,(R Z4148 u78 78),Z7659,Z249⟩,⟨(R u20 Z1396 20),(R Z5145 u78 78),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,Z6022,Z2348,Z2348⟩,⟨Z3220,(R Z6788 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4438,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R Z5522 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6215 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,Z6960,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4586,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u104 Z1857 104),Z5661,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6452,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3632,(R Z7243 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u88 Z1165 88),(R Z4823 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2096,Z5823,Z2096,Z2096⟩,⟨(R u127 Z3050 127),Z6627,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3832,Z7397,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7426,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4838,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2110 106),Z5828,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4166 u78 78),Z7676,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1407,(R Z5153 u78 78),Z1407,Z1407⟩,⟨(R (R Z2369 u38 38) u42 42),Z6034,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3227,Z6809,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1643 88),(R Z5532 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2573 113),Z6226,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z6972,Z3397,Z3397⟩⟩,⟨⟨Z936,Z4634,Z936,Z936⟩,⟨(R Z1892 u38 38),Z5670,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),Z6464,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3641,Z7249,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7568,(R u1 Z39 1)⟩,⟨Z1274,Z4867,Z1274,Z1274⟩,⟨Z2192,Z5867,Z2192,Z2192⟩,⟨(R (R Z3122 u108 108) u116 116),Z6695,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z349,Z4326,(R Z7700 u108 108),Z349⟩,⟨Z1478,(R Z5192 u78 78),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4500,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5563 u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7033,Z3493,Z3493⟩⟩,⟨⟨(R u20 Z984 20),Z4688,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1959 102),Z5715,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6503,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3686,(R Z7285 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,Z7599,(R u65 Z129 65)⟩,⟨Z1310,(R (R Z5103 u78 78) u90 90),Z1310,Z1310⟩,⟨Z2248,Z5963,Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6748,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4376 u90 90),Z7737,(R u1 Z420 1)⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6099,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z6852,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4538,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1796,(R Z5586 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2717 49),Z6320,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7193,Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4718,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2001 u40 40),Z5747,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6551 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3745,Z7324,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,Z7643,(R u65 Z221 65)⟩,⟨Z1376,(R Z5128 u78 78),Z1376,Z1376⟩,⟨Z2319,Z5994,Z2319,Z2319⟩,⟨Z3199,Z6769,Z3199,Z3199⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4414 u90 90),(R Z7789 u108 108),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5504,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6195,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z6911,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4568,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u52 Z1826 52),Z5645,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6414,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3596,Z7229,Z3596,Z3596⟩⟩,⟨⟨(R u86 Z1120 86),(R Z4766 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5778,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u106 Z3005 106),Z6596,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3794,(R Z7348 u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7436,(R u1 Z9 1)⟩,⟨(R u88 Z1228 88),Z4851,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2168 106),Z5836,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3083,Z6669,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z305 15),(R Z4174 u78 78),(R Z7681 u108 108),(R u15 Z305 15)⟩,⟨Z1427,(R Z5169 u78 78),Z1427,Z1427⟩,⟨(R u102 Z2376 102),Z6042,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3237 63),Z6814,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨(R u88 Z1650 88),(R Z5538 u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2577 113),Z6232,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,Z6980,Z3452,Z3452⟩⟩,⟨⟨Z963,Z4642,Z963,Z963⟩,⟨Z1897,Z5694,Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6480,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,Z7255,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3923,Z7576,Z88⟩,⟨(R (R Z1286 u73 73) u90 90),Z4897,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2199,Z5871,Z2199,Z2199⟩,⟨(R u63 Z3126 63),Z6712,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4340,Z7711,(R Z374 u24 24)⟩,⟨Z1490,(R Z5423 u90 90),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6079,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6834 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5574 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u52 Z2652 52),Z6290,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3514,Z7177,Z3514,Z3514⟩⟩,⟨⟨(R (R u20 Z991 20) u24 24),Z4695,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5728,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2920 49),Z6520,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,Z7292,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4018,(R Z7623 u108 108),(R u20 Z147 20)⟩,⟨Z1341,(R (R Z5109 u78 78) u90 90),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u42 42),Z5970,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),Z6753,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4384 u90 90),(R Z7743 u108 108),(R u1 Z426 1)⟩,⟨Z1512,Z5462,Z1512,Z1512⟩,⟨(R u49 Z2522 49),Z6172,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),(R Z6869 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4542,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,Z5597,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6334,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3564,Z7198,Z3564,Z3564⟩⟩,⟨⟨(R u86 Z1107 86),Z4726,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z2009 104),Z5751,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6562,Z2965,Z2965⟩,⟨Z3759,Z7332,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4134 u78 78) u90 90),Z7648,(R u65 Z232 65)⟩,⟨Z1388,(R Z5136 u78 78),Z1388,Z1388⟩,⟨Z2340,Z6007,Z2340,Z2340⟩,⟨Z3208,Z6778,Z3208,Z3208⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4420 u90 90),(R Z7808 u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5509 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6200,Z2541,Z2541⟩,⟨Z3326,Z6917,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4577,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R u86 Z2788 86),(R Z6430 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3614,Z7234,Z3614,Z3614⟩⟩,⟨⟨Z1142,(R Z4814 u90 90),Z1142,Z1142⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5782,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3816,Z7358,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7460,(R u65 Z24 65)⟩,⟨Z1239,Z4856,Z1239,Z1239⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5858,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u52 Z3091 52),(R Z6676 u108 108),(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4182 u78 78),Z7688,(R u79 Z328 79)⟩,⟨Z1447,(R Z5181 u78 78),Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z6055,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3244 63),Z6819,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z4470,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6246,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3458,Z6992,Z3458,Z3458⟩⟩,⟨⟨(R Z967 u84 84),Z4674,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1906 102),Z5704,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),Z6491,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7260 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u78 78),(R Z7583 u108 108),(R u1 Z104 1)⟩,⟨Z1293,Z4902,Z1293,Z1293⟩,⟨Z2214,Z5910,Z2214,Z2214⟩,⟨(R u63 Z3137 63),Z6719,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4354,(R Z7723 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1494,(R Z5430 u90 90),Z1494,Z1494⟩,⟨(R Z2476 u40 40),(R Z6083 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),Z6839,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4524,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R Z5578 u90 90),Z1770,Z1770⟩,⟨(R u52 (R u20 Z2665 20) 52),Z6304,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3524,Z7182,Z3524,Z3524⟩⟩,⟨⟨(R Z1046 u22 22),Z4701,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1967 102),Z5739,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2929 49),Z6532,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3726,Z7297,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4030,Z7633,(R u76 Z172 76)⟩,⟨Z1351,(R (R Z5113 u78 78) u90 90),Z1351,Z1351⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3183,(R Z6759 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z530 15),(R Z4402 u90 90),(R Z7761 u108 108),(R u15 Z530 15)⟩,⟨(R Z1524 u22 22),Z5470,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2527 113),Z6182,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6877 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4546,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1813,Z5607,Z1813,Z1813⟩,⟨(R u113 Z2743 113),Z6346,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z7217,Z3575,Z3575⟩⟩,⟨⟨(R u86 Z1112 86),Z4732,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5764,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2986 u42 42),Z6567,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3763,Z7337,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4142 u78 78),(R Z7655 u108 108),(R u65 Z239 65)⟩,⟨Z1393,(R Z5142 u78 78),Z1393,Z1393⟩,⟨Z2344,(R Z6012 u108 108),Z2344,Z2344⟩,⟨Z3214,Z6783,Z3214,Z3214⟩⟩,⟨⟨Z618,Z4428,(R Z7844 u108 108),Z618⟩,⟨Z1606,(R Z5519 u90 90),Z1606,Z1606⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6211,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z878 20),Z4582,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 Z1845 104),Z5658,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6442,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3618,Z7239,Z3618,Z3618⟩⟩,⟨⟨(R u88 Z1156 88),(R Z4820 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2081 104),Z5786,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3037 63),Z6616,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3829,Z7375,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7479 u108 108),(R u65 Z30 65)⟩,⟨Z1254,Z4863,Z1254,Z1254⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5862,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6684 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4314 u90 90),Z7695,(R u79 Z341 79)⟩,⟨Z1465,(R Z5188 u78 78),Z1465,Z1465⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6824 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5549 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),Z6255,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,Z7008,Z3465,Z3465⟩⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z4682,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5711,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u52 Z2860 52),Z6496,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3680,Z7268,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,Z7589,(R u65 Z118 65)⟩,⟨Z1301,(R Z5094 u78 78),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z5950,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6726 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4364,Z7732,(R u104 Z392 104)⟩,⟨Z1499,Z5443,Z1499,Z1499⟩,⟨(R Z2503 u108 108),Z6094,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3267 63),Z6846,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4534,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R Z5582 u90 90),Z1787,Z1787⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3539,Z7187,Z3539,Z3539⟩⟩,⟨⟨(R u86 Z1057 86),Z4710,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6545,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3738,Z7306,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4038,(R Z7638 u108 108),Z194⟩,⟨Z1369,(R Z5124 u78 78),Z1369,Z1369⟩,⟨Z2312,Z5988,Z2312,Z2312⟩,⟨Z3194,Z6764,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4409 u90 90),(R Z7771 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1535 86),Z5486,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6190,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z6905,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4550,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨Z2753,Z6408,Z2753,Z2753⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z4758 u78 78),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2062 104),Z5774,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2992,(R Z6582 u108 108),Z2992,Z2992⟩,⟨Z3771,Z7342,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z258,(R Z4150 u78 78),Z7661,Z258⟩,⟨Z1398,(R Z5146 u78 78),Z1398,Z1398⟩,⟨Z2351,Z6024,Z2351,Z2351⟩,⟨Z3221,Z6791,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z622 15),Z4446,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R Z5528 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6216 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩,⟨⟨Z917,Z4587,Z917,Z917⟩,⟨(R (R Z1868 u108 108) u116 116),Z5662,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6454,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3633,Z7244,Z3633,Z3633⟩⟩,⟨⟨Z1168,(R Z4824 u90 90),Z1168,Z1168⟩,⟨(R Z2104 u42 42),Z5824,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),Z6628,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3842,Z7422,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7428,(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4839,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2112 106),Z5832,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4168 u78 78),Z7677,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u20 Z1409 20),(R Z5154 u78 78),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6035,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3228,Z6810,Z3228,Z3228⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4456,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1645,(R Z5534 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2574 113),Z6228,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3399,Z6973,Z3399,Z3399⟩⟩,⟨⟨Z960,Z4636,Z960,Z960⟩,⟨(R Z1893 u38 38),Z5671,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2821 63),Z6472,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3642,Z7251,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7569,(R u1 Z41 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4890,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2193,Z5868,Z2193,Z2193⟩,⟨(R (R Z3123 u108 108) u116 116),Z6699,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z353,Z4328,Z7704,Z353⟩,⟨Z1479,(R Z5419 u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6830,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4502,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5564 u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R Z6276 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7173,Z3495,Z3495⟩⟩,⟨⟨(R u52 (R u20 Z985 20) 52),Z4690,(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨(R u102 Z1960 102),Z5716,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6504,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3688,(R Z7286 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R Z7600 u108 108),(R u65 Z130 65)⟩,⟨(R Z1311 u10 10),(R (R Z5104 u78 78) u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2250,Z5964,Z2250,Z2250⟩,⟨(R u127 Z3163 127),Z6749,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4377 u90 90),Z7739,(R u1 Z421 1)⟩,⟨Z1506,Z5459,Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6854,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4539,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,Z5587,Z1798,Z1798⟩,⟨(R u49 Z2718 49),Z6328,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3557,Z7194,Z3557,Z3557⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4720,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2002 u40 40),Z5748,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6552 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3746,Z7328,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,Z7644,(R u65 Z225 65)⟩,⟨Z1377,(R Z5133 u78 78),Z1377,Z1377⟩,⟨Z2330,Z5996,Z2330,Z2330⟩,⟨Z3200,(R Z6774 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4416 u90 90),(R Z7790 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5506,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6196,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R Z6912 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4572,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1827,Z5647,Z1827,Z1827⟩,⟨(R (R Z2778 u22 22) u38 38),Z6416,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3602,Z7230,Z3602,Z3602⟩⟩,⟨⟨(R u86 Z1127 86),(R Z4767 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5779,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u106 Z3008 106),Z6599,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3810,Z7349,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7444,(R u1 Z12 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4853,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5853,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u52 Z3085 52),Z6672,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4176 u78 78),Z7683,(R u15 Z308 15)⟩,⟨(R u76 Z1430 76),(R Z5170 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,Z6044,Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6816,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4464,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1655,(R Z5539 u90 90),Z1655,Z1655⟩,⟨(R Z2593 u116 116),Z6236,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3454,Z6983,Z3454,Z3454⟩⟩,⟨⟨(R Z964 u84 84),Z4644,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1899 102),Z5695,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),Z6486,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,Z7256,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3927,Z7577,(R u1 Z91 1)⟩,⟨Z1289,Z4899,Z1289,Z1289⟩,⟨Z2203,Z5872,Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z6714,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4346,(R Z7718 u108 108),(R Z375 u40 40)⟩,⟨Z1491,(R Z5427 u90 90),Z1491,Z1491⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z6835,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5575 u90 90),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6292,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3517,Z7178,Z3517,Z3517⟩⟩,⟨⟨Z1023,Z4696,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5729,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2921 49),Z6526,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,Z7294,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4020,(R Z7626 u108 108),(R u20 Z153 20)⟩,⟨Z1343,(R (R Z5110 u78 78) u90 90),Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u42 42),Z5972,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3175,Z6754,Z3175,Z3175⟩⟩,⟨⟨(R Z429 u10 10),(R Z4390 u90 90),(R Z7754 u108 108),(R Z429 u10 10)⟩,⟨Z1513,Z5463,Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6174,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z6873,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4543,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,Z5598,Z1810,Z1810⟩,⟨(R u113 Z2733 113),Z6336,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3566,Z7200,Z3566,Z3566⟩⟩,⟨⟨(R u86 Z1108 86),Z4728,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 Z2010 104),Z5752,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,Z6563,Z2972,Z2972⟩,⟨Z3760,Z7333,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4136 u78 78) u90 90),Z7650,(R u65 Z233 65)⟩,⟨Z1389,(R Z5137 u78 78),Z1389,Z1389⟩,⟨Z2341,Z6008,Z2341,Z2341⟩,⟨Z3209,Z6780,Z3209,Z3209⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4422,(R Z7811 u108 108),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6202,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4578,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u52 Z1834 52),Z5653,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6432 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3615,Z7236,Z3615,Z3615⟩⟩,⟨⟨(R Z1150 u24 24),(R Z4815 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5783,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6610 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3817,Z7360,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,Z7464,(R u65 Z26 65)⟩,⟨Z1241,Z4857,Z1241,Z1241⟩,⟨(R u106 Z2179 106),Z5859,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3094,(R Z6681 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u78 78),Z7691,(R u79 Z331 79)⟩,⟨Z1452,(R Z5184 u78 78),Z1452,Z1452⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6056,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3245 63),Z6820,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4472,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5545 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6248,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩,⟨⟨Z969,Z4676,Z969,Z969⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6492,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,Z7264,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u78 78),Z7584,(R u65 Z115 65)⟩,⟨Z1295,Z4903,Z1295,Z1295⟩,⟨Z2229,Z5914,Z2229,Z2229⟩,⟨(R u63 Z3138 63),Z6720,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4356,(R Z7725 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1495,Z5431,Z1495,Z1495⟩,⟨Z2477,(R Z6084 u108 108),Z2477,Z2477⟩,⟨Z3264,Z6840,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5579 u90 90),Z1782,Z1782⟩,⟨(R u52 (R u20 Z2666 20) 52),Z6306,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3525,(R Z7183 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z1048 u22 22),Z4704,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z1968 102),Z5740,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2930 49),Z6536,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3729,Z7299,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4032,Z7634,(R u76 Z176 76)⟩,⟨Z1357,(R (R Z5114 u78 78) u90 90),Z1357,Z1357⟩,⟨Z2300,Z5984,Z2300,Z2300⟩,⟨Z3184,Z6760,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z531 15),(R Z4404 u90 90),(R Z7762 u108 108),(R u15 Z531 15)⟩,⟨(R Z1526 u22 22),Z5471,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2528 113),Z6184,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),Z6880,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4547,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1814,Z5613,Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z6348,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,Z7218,Z3577,Z3577⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4754 u78 78) u90 90),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5765,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2989 u42 42),Z6568,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3764,(R Z7338 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z244,(R Z4144 u78 78),Z7656,Z244⟩,⟨Z1394,(R Z5143 u78 78),Z1394,Z1394⟩,⟨Z2345,Z6014,Z2345,Z2345⟩,⟨Z3216,Z6784,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z619 15),Z4430,(R Z7845 u108 108),(R u15 Z619 15)⟩,⟨Z1618,(R Z5520 u90 90),Z1618,Z1618⟩,⟨(R u49 Z2546 49),Z6212,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z6928,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z879 20),Z4584,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1848,Z5659,Z1848,Z1848⟩,⟨(R u102 Z2796 102),Z6444,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,Z7240,Z3619,Z3619⟩⟩,⟨⟨(R u88 Z1161 88),(R Z4821 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z5787,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3830,Z7393,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3882,(R Z7481 u108 108),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1256,Z4864,Z1256,Z1256⟩,⟨(R (R u106 Z2183 106) u108 108),Z5864,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3119 u116 116),(R Z6686 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4316 u90 90),Z7696,(R u79 Z343 79)⟩,⟨Z1468,(R Z5189 u78 78),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z6825,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5550 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6256,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7026,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z978 20),Z4684,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5712,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u52 Z2870 52),Z6497,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3682,(R Z7278 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,Z7591,(R u65 Z126 65)⟩,⟨Z1303,(R Z5099 u78 78),Z1303,Z1303⟩,⟨(R Z2240 u108 108),Z5954,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z6727,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4366,Z7733,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1500,Z5444,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6095,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z6847,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4535,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R Z5583 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩,⟨⟨(R u86 Z1058 86),Z4712,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1989,Z5744,Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,Z7639,(R u1 Z200 1)⟩,⟨Z1370,(R Z5125 u78 78),Z1370,Z1370⟩,⟨Z2313,Z5990,Z2313,Z2313⟩,⟨Z3195,Z6766,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4410 u90 90),Z7775,(R u79 Z555 79)⟩,⟨(R u86 Z1541 86),Z5487,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z6191,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,Z6906,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z794 79),Z4552,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1820,Z5628,Z1820,Z1820⟩,⟨Z2755,Z6410,Z2755,Z2755⟩,⟨Z3591,Z7226,Z3591,Z3591⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z4763 u78 78),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2063 104),Z5775,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z2994 106),(R Z6583 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3773,Z7343,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4152 u78 78),(R Z7662 u108 108),(R Z269 u38 38)⟩,⟨(R u20 Z1399 20),(R Z5147 u78 78),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2352,Z6026,Z2352,Z2352⟩,⟨Z3224,Z6806,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),Z4448,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z5529 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z6218,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,Z6967,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z922 20),Z4588,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z5664,Z1871,Z1871⟩,⟨Z2806,Z6455,Z2806,Z2806⟩,⟨Z3635,Z7246,Z3635,Z3635⟩⟩,⟨⟨Z1181,(R Z4825 u90 90),Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z5825,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6654 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3847,Z7423,Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33600 ok33600)
