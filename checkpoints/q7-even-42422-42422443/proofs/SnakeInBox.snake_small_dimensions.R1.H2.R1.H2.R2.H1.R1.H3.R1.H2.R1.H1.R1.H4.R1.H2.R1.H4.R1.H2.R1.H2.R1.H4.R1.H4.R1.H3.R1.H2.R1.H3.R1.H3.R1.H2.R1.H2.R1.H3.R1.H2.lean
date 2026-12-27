import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s26911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939334672) (lf 8117540273311982485564) (lf 57349)) (node (lf 6863008549520194945170) (lf 9298275991627431346204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 105012756004876) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 990907373118521426) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 136347495694380) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 990873288258060308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 837755296490422288) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559293) (lf 9298023806540972556346) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 122610311200806) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 909808495569223700) (lf 3162411) (lf 3162411))) (node (node (lf 10773348923200854310916) (lf 1135020364117164048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 7896134317226884448332) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 6980100152) (lf 16175194343) (lf 16175194343)) (node (lf 3211609) (lf 8117369126630537445418) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 9002983993249698086980) (lf 4630683653)) (node (lf 33538930286629) (lf 864791188308672556) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1004411577950584844) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 120959097700444) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931262867980292) (lf 107215269396544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 819754093060210740) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 14965735460) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034753) (lf 846758097832935444) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730829) (lf 131948911886352) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115943859833552900) (lf 105559559307328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 909820589593149482) (lf 6778560549) (lf 6778560549)) (node (lf 3178809) (lf 990885382684229668) (lf 3178809) (lf 3178809))) (node (node (lf 90068884532267569981440010) (lf 819740897712635932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 8043744299713359953998) (lf 14832738445) (lf 14832738445)) (node (lf 7718199347) (lf 1004423675799896124) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 9003001993354556440618) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624369291) (lf 102259078152236) (lf 13624369291) (lf 13624369291)) (node (lf 134152566751380) (lf 105559559241772) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415315) (lf 1098955282677751820) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619420) (lf 801717702841630732) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1499287) (lf 927853686511222860) (lf 1499287) (lf 1499287)) (node (lf 95509714816837451367415836) (lf 927840484922605620) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105181121531399715324264476) (lf 122610042732580) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3318163) (lf 9002776801278559600660) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 864793387331960848) (lf 1319067) (lf 1319067)) (node (lf 4899528773) (lf 981896874993221704) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 1004406082942500914) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 882808885621522468) (lf 3506497) (lf 3506497))) (node (node (lf 1433647) (lf 837755299040804892) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 131948912312404) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582389300) (lf 972885278027612228) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3252619) (lf 990895278289027128) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13691363466) (lf 95668450951214) (lf 13691363466) (lf 13691363466)) (node (lf 66524816023607) (lf 963883575726948396) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 1004406080929234964) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980353213) (lf 9002776796880513089548) (lf 16980353213) (lf 16980353213))) (node (node (lf 3959644171) (lf 13087014996) (lf 3959644171) (lf 3959644171)) (node (lf 1135012671898681500) (lf 864791190456238134) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1827031) (lf 122608163455014) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 7305757411287486660628) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 6443040784) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 136347495596104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980467917) (lf 1099000916571226162) (lf 16980467917) (lf 16980467917)) (node (lf 3244363) (lf 120953259130916) (lf 3244363) (lf 3244363))) (node (node (lf 30240126951443) (lf 927827290783072284) (lf 30240126951443) (lf 30240126951443)) (node (lf 7584096273) (lf 105013293342740) (lf 7584096273) (lf 7584096273)) (node (lf 8121147447) (lf 122608834904134) (lf 8121147447) (lf 8121147447)) (node (lf 3383707) (lf 990907372917112888) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 113262784528400) (lf 1098981670956892220) (lf 90119)) (node (lf 8929061901273685835922) (lf 864786790262095916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 765688908842614796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 122609640210514) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 8043591159733843034158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 122605479460884) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 882782499758440460) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 85767544340496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1135009369000837178) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 134153237332006) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 945837292588253204) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 131948912214032) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947789) (lf 112156629172300) (lf 5167947789) (lf 5167947789)) (node (lf 16040911055) (lf 134155384815672) (lf 16040911055) (lf 16040911055)) (node (lf 3342681) (lf 1098971775351849002) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4765048839) (lf 918823944650850332) (lf 1098987168515031110) (lf 4765048839)) (node (lf 64325255864357) (lf 1116992771199516716) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 945832893937762316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599019) (lf 1098999263142862940) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 113260637044808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977645) (lf 837768492375031860) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 107758515421220) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050873) (lf 945837291111481364) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 864790088797028368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 927847081992372288) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 972882534281707562) (lf 1892455) (lf 1892455)) (node (lf 3326265) (lf 846774590507466788) (lf 3326265) (lf 3326265))) (node (node (lf 129205167022219) (lf 85768349777948) (lf 129205167022219) (lf 129205167022219)) (node (lf 7449731147) (lf 981897974907617358) (lf 7449731147) (lf 7449731147)) (node (lf 16443662515) (lf 1098983325056270396) (lf 16443662515) (lf 16443662515)) (node (lf 3260777) (lf 1098976173398360114) (lf 3260777) (lf 3260777)))) (node (node (node (lf 24740152582149) (lf 112161125400620) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339772796951) (lf 113254932742188) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 122605478903828) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 972854491231846412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429905047) (lf 1080976071694614604) (lf 14429905047) (lf 14429905047)) (node (lf 103916399665309) (lf 98962489638964) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053652125) (lf 12818645028) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293453) (lf 7305712375291212873748) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 1080966172666970128) (lf 1826977) (lf 1826977)) (node (lf 57730333745223) (lf 1135019264605519944) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 909832140035276850) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 1098981670956531748) (lf 3195205) (lf 3195205))) (node (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096335) (lf 981902372954128470) (lf 7584096335) (lf 7584096335)) (node (lf 136905641320629) (lf 1004423676336767044) (lf 136905641320629) (lf 136905641320629)) (node (lf 3449251) (lf 909834881834975288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 3154255887) (lf 864790095440904244) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058732695604) (lf 117653516222508) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 66526963769429) (lf 891817739512496148) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056863) (lf 846753699786588172) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 119857706958938) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 100062001168438) (lf 516151) (lf 516151)) (node (lf 876645) (lf 108864469516326) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8117414150532183326740) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 927853678659469328) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 1080981565829988424) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980418765) (lf 107758515421240) (lf 16980418765) (lf 16980418765)) (node (lf 3211601) (lf 93462246801446) (lf 3211601) (lf 3211601))) (node (node (lf 92487031319406406334308386) (lf 981870486714220572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 105015977697340) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 972888576562495562) (lf 16712130775) (lf 16712130775)) (node (lf 113260637044803) (lf 1098997064119550008) (lf 113260637044803) (lf 113260637044803))))) (node (node (node (node (lf 1204363) (lf 10939531280) (lf 7969903274725300846660) (lf 1204363)) (node (lf 31339638579221) (lf 864790088797028396) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 122604942196748) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284696) (lf 990910678095855704) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 1116994973108994106) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 819750796135940142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 12818104356) (lf 120410684874907) (lf 120410684874907)) (node (lf 1827007) (lf 7969939272735994298380) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186389) (lf 1134992876326060048) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 102261024522298) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 105014769418282) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 9003001981259928535060) (lf 3162419) (lf 3162419))) (node (node (lf 32438747504683) (lf 117654187327504) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 981896875395989580) (lf 13758980293) (lf 13758980293)) (node (lf 8657969257) (lf 909830485197799484) (lf 8657969257) (lf 8657969257)) (node (lf 3277149) (lf 8117414162626811232298) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033517067) (lf 89620667432988) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 64325524299797) (lf 102260219002924) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 1004421473555382284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 134155384815720) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 117660831105096) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311917) (lf 864790090944610356) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018049) (lf 81367618863124) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 98962489376784) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 1135012667535818816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1004423674591936554) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 97863514603556) (lf 3506491) (lf 3506491))) (node (node (lf 1053944578863022218) (lf 6715425576528734748700) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 1135020364117311566) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1004411581708681284) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 9002893911361545863218) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217805837) (lf 117658683621420) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 131948912115756) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 765693306889125908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598973) (lf 846753699786440716) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319061) (lf 113260637192270) (lf 1319061) (lf 1319061)) (node (lf 139101174472885) (lf 1116991671688233012) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135028616763637916) (lf 134148203995172) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3457297) (lf 882786895388934164) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 105558753935376) (lf 1826971) (lf 1826971)) (node (lf 7047159881) (lf 113256140750920) (lf 7047159881) (lf 7047159881)) (node (lf 1925291) (lf 1004418177570586674) (lf 1925291) (lf 1925291)) (node (lf 3342661) (lf 107759119400996) (lf 3342661) (lf 3342661))) (node (node (lf 131403384971407) (lf 85767544700956) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583932489) (lf 1080983764853325914) (lf 7583932489) (lf 7583932489)) (node (lf 1135043461982863588) (lf 1098986074036666436) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3219847) (lf 107759119401016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11745222795) (lf 98966986031156) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 138546787287084) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900407449987498056) (lf 909808494965243924) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 974943) (lf 990868890009927692) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 131954482479200) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 100062001266742) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 122609103093798) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 112156629106704) (lf 303139) (lf 303139)) (node (lf 8043708269824413548682) (lf 1135026961187029064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 138554573144268) (lf 115455096930360) (lf 138554573144268) (lf 138554573144268)) (node (lf 3195219) (lf 118753161838630) (lf 3195219) (lf 3195219))) (node (node (lf 100617462112403) (lf 1134992876326518812) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 120959097626716) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 111057654505546) (lf 16577781975) (lf 16577781975)) (node (lf 10939105296) (lf 7305793462074738245692) (lf 10939105296) (lf 10939105296))))) (node (node (node (node (lf 1409392645) (lf 138549404860432) (lf 945863680867319876) (lf 1409392645)) (node (lf 64325524299827) (lf 981883680853491756) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995624981) (lf 882782499154460684) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477912) (lf 122610042863704) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1080959575597318190) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 122606955348004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 9002983962463372509196) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 4832198672) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904130) (lf 1135009369001033786) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 882810541734133802) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 93462246801444) (lf 3359031) (lf 3359031))) (node (node (lf 58827831894059) (lf 136347495694352) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980237) (lf 981897974504915022) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 1004418178241675324) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 882798992432857130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624254603) (lf 98960543219756) (lf 1098999263142936668) (lf 13624254603)) (node (lf 134702322573461) (lf 1135009369000722476) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 105012756545548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298289549712696230074) (lf 7231790286609372577804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 131952334995528) (lf 5838659603) (lf 5838659603)) (node (lf 68723570810909) (lf 98962489540660) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995575837) (lf 115455096930340) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 1098959680723795988) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 100060390408208) (lf 778263) (lf 778263)) (node (lf 117661570228418) (lf 1135012667535917120) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642313) (lf 1099000916034355242) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 118753161838628) (lf 3375425) (lf 3375425))) (node (node (lf 33538124898317) (lf 9297969746852769595420) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998018190) (lf 119853210615892) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 945863686705791044) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178869) (lf 9003001997752602951730) (lf 3178869) (lf 3178869)))) (node (node (node (lf 81000834017453136196747268) (lf 131952334995500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974220161174) (lf 963882476215304236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 105013293023252) (lf 1777753) (lf 1777753)) (node (lf 17249050813) (lf 7231889365801174908940) (lf 17249050813) (lf 17249050813))) (node (node (lf 118757994446996) (lf 1135020368882270286) (lf 118757994446996) (lf 118757994446996)) (node (lf 1135012671898730676) (lf 9150422830154240180278) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778331) (lf 122607492284454) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 990873288056438804) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 112155286896656) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 117653516222536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 105015306682418) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 111057654333476) (lf 3260743) (lf 3260743))) (node (node (lf 1974465) (lf 1134992876326420508) (lf 1974465) (lf 1974465)) (node (lf 7583932433) (lf 1117024657037197408) (lf 7583932433) (lf 7583932433)) (node (lf 1135041812513980596) (lf 1004413780866187334) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3441021) (lf 972888576092618808) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2214731789) (lf 864791194952532022) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550600218) (lf 1080983764853276716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1004418175557320724) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 7969840193544191967244) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 138551552344160) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 981884780768084022) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 118760074313766) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 882786897804951572) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 981897974504865808) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1117024657037197384) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 122610042732600) (lf 7449960495) (lf 7449960495)) (node (lf 3342675) (lf 1098986069003108390) (lf 3342675) (lf 3342675))) (node (node (lf 133602810945683) (lf 9298140883638609985564) (lf 133602810945683) (lf 133602810945683)) (node (lf 102158438020455122562727954) (lf 1004384090159480844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929)) (node (lf 100066497314832) (lf 9002893916859104002108) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 90117) (lf 13086818320) (lf 972880880585080892) (lf 90117)) (node (lf 8929061901273753084066) (lf 810743593928343596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 76972189597708) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 1004423677276291154) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422740499) (lf 864793393975787578) (lf 3422740499) (lf 3422740499)) (node (lf 138001394393243) (lf 138546787385388) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 1004423673115541524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 7748515293456293724172) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 864776894657298448) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 102260219117626) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 12818645030) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9002920916466635718676) (lf 3244331) (lf 3244331))) (node (node (lf 10773348927598900822020) (lf 117653516222480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 927853679867445324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 14966128696) (lf 16175194319) (lf 16175194319)) (node (lf 3227993) (lf 9002812842170206535722) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 9003002007648207601732) (lf 4630814725)) (node (lf 33538930286613) (lf 100060390408236) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672078421) (lf 909832137485139980) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332411) (lf 120953259155548) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182981046450943836164) (lf 1080971125838446656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064438813) (lf 819754093865517108) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 105015977410596) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 882786895388770324) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 138546786959376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13691822274) (lf 1080969471201968192) (lf 13691822274) (lf 13691822274)) (node (lf 2007269) (lf 945860936517435434) (lf 2007269) (lf 2007269)) (node (lf 3211577) (lf 93465468026916) (lf 3211577) (lf 3211577))) (node (node (lf 102816082649227) (lf 864776894657429532) (lf 102816082649227) (lf 102816082649227)) (node (lf 990904631520952460) (lf 963883576398102606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 105015977771068) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 846774590507515954) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624500363) (lf 105564055535660) (lf 13624500363) (lf 13624500363)) (node (lf 134153036538004) (lf 1116998268757737516) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441748119) (lf 1099000914021089292) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619388) (lf 76969572335628) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1761431) (lf 112155823800355) (lf 1761431) (lf 1761431)) (node (lf 106115557187765) (lf 7896134304032744914996) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766861) (lf 120959097602084) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326211) (lf 801722101290909716) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 102259413696528) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 112156629106760) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 882810542271004722) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 972880879511109668) (lf 3522881) (lf 3522881))) (node (node (lf 25841409253391) (lf 9297996768450533867548) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510207049) (lf 136347495694420) (lf 6510207049) (lf 6510207049)) (node (lf 112434528969722038816768052) (lf 1004421477313478724) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3375481) (lf 103361072824376) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112160656171146) (lf 95668451147822) (lf 112160656171146) (lf 112160656171146)) (node (lf 66524816023605) (lf 981897974504865836) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 882810540257738772) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445872513900345000124) (lf 801717703244398604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107389979) (lf 138549404860500) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 918834384642572342) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 107764957872166) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 7453331363877431509012) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 131948912115728) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 138546787287112) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517093) (lf 105015977410616) (lf 16980517093) (lf 16980517093)) (node (lf 3260747) (lf 1098999263142838308) (lf 3260747) (lf 3260747))) (node (node (lf 32439284424723) (lf 7896134290838605381660) (lf 32439284424723) (lf 32439284424723)) (node (lf 12396716473472877428808) (lf 105014769737770) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7986667575) (lf 945866978798223434) (lf 7986667575) (lf 7986667575)) (node (lf 3506559) (lf 1098993765584617528) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155655) (lf 10939432976) (lf 7969885260326791331908) (lf 155655)) (node (lf 1482805) (lf 95663954444332) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 860285394758287372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 1098993770618060882) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 102265520816186) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 810743596881182766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 1098983322371915796) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 9002893890470824935436) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 981870486713761808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 927843783457488954) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 134155384815654) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 9002956945263654748180) (lf 3359023) (lf 3359023))) (node (node (lf 10847144912193109418018) (lf 136347495596048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6241755149) (lf 1135019264605585484) (lf 6241755149) (lf 6241755149)) (node (lf 16040911023) (lf 882810542942093372) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 7231970447087142141994) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 927831143905607708) (lf 8117540281008563880010) (lf 1138699)) (node (lf 64325255864341) (lf 864793387331960876) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1004418175020449804) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599003) (lf 1099000919389798492) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645553156100) (lf 113262784528456) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738221977629) (lf 9297996781644673400884) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 122608700391460) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 990873288056274964) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 98960878764048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 927847082797678656) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 972870984376451114) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 882803388063301668) (lf 3359035) (lf 3359035))) (node (node (lf 837765199679471754) (lf 1116978477548273692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 9298140911126400680014) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 1099000917242314812) (lf 16577880275) (lf 16577880275)) (node (lf 3309929) (lf 7969840214434912895026) (lf 3309929) (lf 3309929)))) (node (node (node (lf 24740957921293) (lf 113260637044780) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772698647) (lf 5637734444) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 105013292875796) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824769596) (lf 990868890009763852) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1237141) (lf 1135019267223158860) (lf 1237141) (lf 1237141)) (node (lf 139100906021045) (lf 963869282746941492) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944780) (lf 6980100132) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326221) (lf 801722104512135188) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 1135009369000722448) (lf 1269911) (lf 1269911)) (node (lf 5973286981) (lf 113255335444552) (lf 5973286981) (lf 5973286981)) (node (lf 1958123) (lf 909824987639660594) (lf 1958123) (lf 1958123)) (node (lf 3227973) (lf 891820483057057828) (lf 3227973) (lf 3227973))) (node (node (lf 11745452175) (lf 9298023790048298139676) (lf 11745452175) (lf 11745452175)) (node (lf 6510206993) (lf 1080981565830070358) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028069) (lf 107764958167108) (lf 139104933028069) (lf 139104933028069)) (node (lf 3473785) (lf 945863679390810168) (lf 3473785) (lf 3473785)))) (node (node (node (lf 5301739535) (lf 918833290969448500) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 119852807913516) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 891794096455729172) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007735) (lf 882782497342423052) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 119859854442586) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1080963973643829302) (lf 516143) (lf 516143)) (node (lf 942181) (lf 108858027065382) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 846758100785922068) (lf 3490079) (lf 3490079))) (node (node (lf 12953329821) (lf 112155823800336) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 1117010363385823304) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063198040268) (lf 122608700391480) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3244369) (lf 846770192460890150) (lf 3244369) (lf 3244369))) (node (node (lf 92487031301390908245950482) (lf 85768350105628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 107764958093380) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 1004421477716131914) (lf 16712130743) (lf 16712130743)) (node (lf 119857706909763) (lf 120953259130936) (lf 119857706909763) (lf 119857706909763))))) (node (node (node (node (lf 1335435) (lf 13087014928) (lf 909834883848290372) (lf 1335435)) (node (lf 64325255864371) (lf 98960878764076) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 860290892316508172) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754200477940) (lf 990910671653404760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 837765193840148526) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 14965588004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 9002956940865608237068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 98959536521232) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1116994970223018042) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 122606955462698) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 1098959680724336660) (lf 3195187) (lf 3195187))) (node (node (lf 58827026571307) (lf 119853210615824) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657395039200723048) (lf 1004413780195098684) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3318163) (lf 846770195413827626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 1080953531236483100) (lf 1098993765584797778) (lf 9597722763)) (node (lf 64324987297813) (lf 963872580610506796) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 990896930777956364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 666609713080860684) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147990677) (lf 119857706909768) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311901) (lf 9298023803242437673012) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 111057050353700) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 846758097832951828) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 1080962874132037648) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 963875879816708160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 105014769811498) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 1098976173398310948) (lf 3522875) (lf 3522875))) (node (node (lf 8633913991695749628042) (lf 6862999529118679597084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 981902372551442516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 909834889686761540) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 9002902918560800620594) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 119857706909740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104730989123407855638) (lf 136347495497772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1004396185324437524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050869) (lf 6567806579146423091212) (lf 17249050869) (lf 17249050869))) (node (node (lf 14563942549) (lf 113262784675918) (lf 14563942549) (lf 14563942549)) (node (lf 139101174472861) (lf 1135006070466150452) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297830044) (lf 134155384815652) (lf 138553297830044) (lf 138553297830044)) (node (lf 3490065) (lf 909808493555810324) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 105559559241744) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1080977167783411784) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 972882534818578482) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1098986069003108388) (lf 3162439) (lf 3162439))) (node (node (lf 1071961176664260750) (lf 981870486714122268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167980561) (lf 1117012562409160794) (lf 5167980561) (lf 5167980561)) (node (lf 9298276040563618513076) (lf 1098986069003329604) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3375485) (lf 1098986069003108408) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13892706443) (lf 1080962877555081268) (lf 13892706443) (lf 13892706443)) (node (lf 94902964506261946789871642) (lf 117654187327532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12691900407449987481672) (lf 1004413777510744084) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 909407) (lf 76972793724940) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 136350381572192) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1116992771199762486) (lf 1564847) (lf 1564847)) (node (lf 942147) (lf 115461539381286) (lf 942147) (lf 942147)) (node (lf 3227941) (lf 7748515297854340235284) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 1080976068271767568) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 131948912312392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 138554170441932) (lf 122609640030264) (lf 138554170441932) (lf 138554170441932)) (node (lf 3227987) (lf 972880879511109670) (lf 3227987) (lf 3227987))) (node (node (lf 133602945179827) (lf 963856088607408156) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222141603906) (lf 12818645087) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 122609103339594) (lf 16577781943) (lf 16577781943)) (node (lf 13086588944) (lf 7748515319844572790844) (lf 13086588944) (lf 13086588944))))) (node (node (node (node (lf 2483134469) (lf 138551552344080) (lf 9002956971651933814852) (lf 2483134469)) (node (lf 29140480991253) (lf 98962489376812) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 1004410478438940684) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200461528) (lf 1098997069152944216) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7748434236364146507923) (lf 105564055699520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 981880382318870574) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 105015306240036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 1098955282677825548) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 113254932512784) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 918839882200711232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 882798991828877354) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 846770192460890148) (lf 3424567) (lf 3424567))) (node (node (lf 90067113590792198824411146) (lf 138546787385360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738501) (lf 113256140800078) (lf 14832738501) (lf 14832738501)) (node (lf 7852679251) (lf 972882535489667132) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 891806191687614506) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476787339) (lf 100066497314860) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 105557948629036) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 76972794044428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 7748299120674179547148) (lf 2072701) (lf 2072701))) (node (node (lf 5838659591) (lf 131954482479176) (lf 5838659591) (lf 5838659591)) (node (lf 68723570745373) (lf 1080962874132201524) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556701) (lf 122609640030244) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 765693304271880212) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 100061195714576) (lf 516111) (lf 516111)) (node (lf 126457663250626) (lf 9298276011418640646208) (lf 126457663250626) (lf 126457663250626)) (node (lf 13282196226605860044900) (lf 122607492333618) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 120952453529636) (lf 3408193) (lf 3408193))) (node (node (lf 33538124849165) (lf 819740899725983772) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 1080983764853276756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 945863680263340100) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277173) (lf 1098976173398753330) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112710479093899) (lf 136350381572140) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682399894) (lf 981896874993221676) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332287348821) (lf 122605479067668) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549853) (lf 7969759128750899150860) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269787) (lf 117660831105108) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697948) (lf 9297996782744185028662) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 778327) (lf 12818251814) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 81370840236052) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 113254932742160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 119852807913544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 97863514972210) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 990907372917112868) (lf 3342663) (lf 3342663))) (node (node (lf 16107700398) (lf 918820091528314908) (lf 16107700398) (lf 16107700398)) (node (lf 7584096329) (lf 1135039055815114848) (lf 7584096329) (lf 7584096329)) (node (lf 1135043461982748852) (lf 990900776048754758) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3506557) (lf 990902974870536248) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1224996691971784716) (lf 100066497462326) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399648939) (lf 1117012562409111596) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278219) (lf 972882532805312532) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 8117414146134136815628) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477261) (lf 1117024659922944112) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 1116992771199860790) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 118753631862822) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 113256140750864) (lf 1466531) (lf 1466531)) (node (lf 5167996997) (lf 1135039055815114824) (lf 5167996997) (lf 5167996997)) (node (lf 7449927727) (lf 120959097602104) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 1098993765584617510) (lf 3424599) (lf 3424599))) (node (node (lf 102816619585683) (lf 1080949679992864796) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222074355730) (lf 105012755988492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 972892981051457618) (lf 66528440393833) (lf 66528440393833)) (node (lf 102265520603152) (lf 891816087292264508) (lf 102265520603152) (lf 102265520603152)))))) (node (node (node (node (node (lf 155653) (lf 112161125400592) (lf 9002983988851651575868) (lf 155653)) (node (lf 8929043885775664726162) (lf 819750793317302316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 122604942049292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 115461539561554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422773267) (lf 102265520717882) (lf 3422773267) (lf 3422773267)) (node (lf 138001260109979) (lf 1135043453861691436) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 105013293416468) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 7969876222341210996748) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 85766739034128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 102261024423994) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 6980100134) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 7969939277134040809492) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 119852807913488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458688525) (lf 963882476215369804) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 134153237332024) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 846770192461004842) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 1098986069003403332) (lf 2617434119)) (node (lf 64325524332597) (lf 918834384642424876) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076821) (lf 909804096918732812) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 122610311299164) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645553156114) (lf 1116998271643877440) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 68723570860077) (lf 819754094670823476) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 122608163455012) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969217) (lf 891794094777729044) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 95662343831568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302435010) (lf 1116998268757803072) (lf 15302435010) (lf 15302435010)) (node (lf 1876165) (lf 945849386612178986) (lf 1876165) (lf 1876165)) (node (lf 3227961) (lf 1098971775351734308) (lf 3227961) (lf 3227961))) (node (node (lf 129205167055019) (lf 85766739165212) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 103361073111100) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 972875381952938034) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1155085) (lf 10939334700) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1135012667535654956) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 105013292859412) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 846753699786424332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 112161125564492) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 927840485727911988) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733389981) (lf 120952655151140) (lf 121510733389981) (lf 121510733389981)) (node (lf 3350935) (lf 6936777493816350752788) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 102260219002896) (lf 1319055) (lf 1319055)) (node (lf 5973286983) (lf 1080976068271767624) (lf 5973286983) (lf 5973286983)) (node (lf 7449960491) (lf 882803389875388466) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 990895278289027108) (lf 3547567) (lf 3547567))) (node (node (lf 61026049810471) (lf 864776895194464284) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948873) (lf 138546787385428) (lf 7583948873) (lf 7583948873)) (node (lf 112434676543674628493180980) (lf 990899682979577924) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3408249) (lf 1098981670956531768) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13691486349) (lf 819754099167117364) (lf 13691486349) (lf 13691486349)) (node (lf 1405158271937331252) (lf 113256140750892) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426882121) (lf 882786897200971796) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 6936777489418304241676) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 117658683703382) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 927841584031531062) (lf 532543) (lf 532543)) (node (lf 6510321753) (lf 107758515421222) (lf 6510321753) (lf 6510321753)) (node (lf 3522845) (lf 7748479269057321205780) (lf 3522845) (lf 3522845))) (node (node (lf 6509830161) (lf 136347495497744) (lf 6509830161) (lf 6509830161)) (node (lf 129206509478091) (lf 981902372551442504) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175112397) (lf 122608163455032) (lf 16175112397) (lf 16175112397)) (node (lf 3342667) (lf 134148204068900) (lf 3342667) (lf 3342667))) (node (node (lf 63225878470707) (lf 8043708243428550230044) (lf 63225878470707) (lf 63225878470707)) (node (lf 12396644405983100600336) (lf 105015306608690) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16712130803) (lf 1004418179181199434) (lf 16712130803) (lf 16712130803)) (node (lf 3539327) (lf 990910671452045368) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 119857706909712) (lf 891820485338775620) (lf 155659)) (node (lf 33538930286643) (lf 819754091852234796) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 801717705861644300) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554777) (lf 1098993765584724050) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013707411) (lf 102265520914490) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 819750795330633774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1098959680724262932) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 891789699013197836) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 85768349646864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 927843784262795322) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 860285396771553322) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 8117540251321749930004) (lf 3408175) (lf 3408175))) (node (node (lf 10847144907794593103878) (lf 138546787287056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458639373) (lf 8043744298613848326220) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 882808887433527356) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 7453331375972059414570) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885787659) (lf 89620667334684) (lf 8117540285406610391122) (lf 2885787659)) (node (lf 33538661720085) (lf 102259413696556) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 972882532268441612) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 134153237332072) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 10939433032) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311925) (lf 864790089333997620) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 108858027065380) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 81370840072212) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 927840484519739408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 105559559405632) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 990896932791222314) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 891810587452260388) (lf 3391803) (lf 3391803))) (node (node (lf 1053944579064422562) (lf 1134992876326191132) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 1080977167783559246) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 891820491177246788) (lf 16577880243) (lf 16577880243)) (node (lf 3342697) (lf 9002857882564526833714) (lf 3342697) (lf 3342697)))) (node (node (node (lf 42333143965709) (lf 113262784528428) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 119852807815212) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 122605478920212) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599029) (lf 76972793561100) (lf 16980599029) (lf 16980599029))) (node (node (lf 14563860629) (lf 113260637093966) (lf 14563860629) (lf 14563860629)) (node (lf 139100906021021) (lf 981883681256456244) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510666272924) (lf 14966128676) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 105557948629008) (lf 1269903) (lf 1269903)) (node (lf 7047028805) (lf 963883575726948424) (lf 7047028805) (lf 7047028805)) (node (lf 2056427) (lf 1004413779524010034) (lf 2056427) (lf 2056427)) (node (lf 3260741) (lf 945863679390810148) (lf 3260741) (lf 3260741))) (node (node (lf 16040452267) (lf 918820090991411228) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 1117010363385905238) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 107759119622212) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539321) (lf 972885277557686328) (lf 3539321) (lf 3539321)))) (node (node (node (lf 3154239495) (lf 927840490224205876) (lf 3154239495) (lf 3154239495)) (node (lf 33539064487979) (lf 6443139116) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769417) (lf 1004411578487455764) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007727) (lf 909804095509299212) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1135026963804553306) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1116992771199664182) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 122608834625574) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 9002857866071852417044) (lf 3522847) (lf 3522847))) (node (node (lf 1581217) (lf 963882476215304208) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 119853210615880) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573144292) (lf 108858027065400) (lf 138554573144292) (lf 138554573144292)) (node (lf 3293521) (lf 1098976173398310950) (lf 3293521) (lf 3293521))) (node (node (lf 92487031319405306755432466) (lf 1080949679992766492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834460741651) (lf 111063492976714) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880279) (lf 990902975072010314) (lf 16577880279) (lf 16577880279)) (node (lf 89620666875920) (lf 1098999263142838328) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1335443) (lf 131952334995472) (lf 7969939303522319876164) (lf 1335443)) (node (lf 33538661834789) (lf 918833285130780716) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 846753702135431180) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284696) (lf 118760074444888) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013756563) (lf 105564055601216) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 95663149350958) (lf 35738222026805) (lf 35738222026805)) (node (lf 8191345281055680184474) (lf 105014769303588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 8117540246923703418892) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 102258474057744) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 963872581281824826) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 860290894329774122) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 107756703236132) (lf 3227955) (lf 3227955))) (node (node (lf 58827831877675) (lf 1135026961187029008) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 1080976068271931468) (lf 14832738507) (lf 14832738507)) (node (lf 1974511) (lf 945860937725395004) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 9002857878166480322602) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10403029131) (lf 1134996726765027356) (lf 990910672257384536) (lf 10403029131)) (node (lf 103915996995733) (lf 102261024309292) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 990868890211549196) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 666609714423037964) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516703378) (lf 10939531336) (lf 98966516703378) (lf 98966516703378)) (node (lf 33538661785629) (lf 927840484519903284) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057741) (lf 122609103093796) (lf 68725987057741) (lf 68725987057741)) (node (lf 1157563659344281792) (lf 882786895388786708) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221199) (lf 1116991671687872528) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 981890278326222912) (lf 127008023109831) (lf 127008023109831)) (node (lf 135255904018630) (lf 93465468461098) (lf 135255904018630) (lf 135255904018630)) (node (lf 3277117) (lf 103358120001572) (lf 3277117) (lf 3277117))) (node (node (lf 33538124898341) (lf 7084360458003596869660) (lf 33538124898341) (lf 33538124898341)) (node (lf 999912930287337614) (lf 117654187327572) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 909834883244310596) (lf 2007157) (lf 2007157)) (node (lf 3506545) (lf 9002920932959310135346) (lf 3506545) (lf 3506545)))) (node (node (node (lf 81000833945388945089052676) (lf 10939531308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104465887019158) (lf 138546787188780) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061472918) (lf 860285395295158292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719069) (lf 765688906225369100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1777813) (lf 1080977171206242382) (lf 1777813) (lf 1777813)) (node (lf 139100905971869) (lf 7084387493895012302902) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 105014769303590) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 945837291111645204) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 1116998268757737488) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 1117005965339246664) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 990896933328093234) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 108858631045156) (lf 3211591) (lf 3211591))) (node (node (lf 1581231) (lf 85768350007324) (lf 1581231) (lf 1581231)) (node (lf 7584096333) (lf 1135026961187078234) (lf 7584096333) (lf 7584096333)) (node (lf 1135043461982863540) (lf 1099000917779185732) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3391869) (lf 972886377069330488) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13892968591) (lf 1135006073083625524) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665770) (lf 1117010363385823276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 945860935041040404) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 1098955282677432332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 136352529055840) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1135007169977679926) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 115455096930342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 7969876226739257507860) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 1135019264605519888) (lf 352291) (lf 352291)) (node (lf 8634058123378647646346) (lf 136347495694408) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138554573095116) (lf 118760074313784) (lf 138554573095116) (lf 138554573095116)) (node (lf 3277139) (lf 945863679390810150) (lf 3277139) (lf 3277139))) (node (node (lf 102816485367955) (lf 981870487116922908) (lf 102816485367955) (lf 102816485367955)) (node (lf 102157552558725185994768402) (lf 860268902083624972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 1098989372571549770) (lf 16577650871) (lf 16577650871)) (node (lf 95668450738192) (lf 7969876248729490063420) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 4630618117) (lf 89620667007004) (lf 8117540277710028996676) (lf 4630618117)) (node (lf 64324987412517) (lf 1135006070465789996) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 891817738975625228) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1098997064119607384) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 981890282822516800) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 6863008549512073887796) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 122607492284452) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 801722100888141844) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 5637505040) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 927847081589669952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 882798990016725028) (lf 3506487) (lf 3506487))) (node (node (lf 90068884478223274941366282) (lf 1135039055815114768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 1117005965339295822) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 990896933999181884) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 8117540263416377835562) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624270987) (lf 100060054863916) (lf 13624270987) (lf 13624270987)) (node (lf 103366241173652) (lf 918839882200645676) (lf 103366241173652) (lf 103366241173652)) (node (lf 103367511432038939215052822) (lf 122604942589964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889558077) (lf 9002677717688710758412) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838921751) (lf 138549404860488) (lf 5838921751) (lf 5838921751)) (node (lf 95507501207548606221221916) (lf 1116991671688036404) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105181121531399715726983244) (lf 118760074313764) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 100062001020944) (lf 778255) (lf 778255)) (node (lf 126458200121538) (lf 927853678659469384) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282160193960349040712) (lf 860290894866645042) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 6979780644) (lf 3440961) (lf 3440961))) (node (node (lf 1351112876580225060) (lf 7084387479601361141788) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5302231113) (lf 1117012562409111636) (lf 5302231113) (lf 5302231113)) (node (lf 68727329169461) (lf 1004418178778546244) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309941) (lf 882808885621522488) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10470137994) (lf 136352529055788) (lf 10470137994) (lf 10470137994)) (node (lf 35737953558581) (lf 1117004865827602476) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 860290892853379092) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549821) (lf 8117333081340843999244) (lf 16980549821) (lf 16980549821))) (node (node (lf 3959660571) (lf 119857706909780) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 864791188845625398) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 14965735462) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 1098959680723943444) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 5637734416) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 6443139144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980517099) (lf 122607492726834) (lf 16980517099) (lf 16980517099)) (node (lf 3162443) (lf 1098993765584617508) (lf 3162443) (lf 3162443))) (node (node (lf 1466419) (lf 8043699236229295472668) (lf 1466419) (lf 1466419)) (node (lf 6510157841) (lf 105012756471820) (lf 6510157841) (lf 6510157841)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543)) (node (lf 3539325) (lf 1098989367538040888) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1204243) (lf 1080963977066709046) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1135026961187029036) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978123) (lf 1004421474092253204) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 846753702739410956) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1135043456478969976) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 864793387868880954) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 122610042732582) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 891794097059708948) (lf 3211559) (lf 3211559))) (node (node (lf 10773132750418740527108) (lf 1080977167783411728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6241755211) (lf 1135043453861691464) (lf 6241755211) (lf 6241755211)) (node (lf 7449731119) (lf 122610311200824) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 801734195918815274) (lf 3490135) (lf 3490135))) (node (node (lf 133602945163411) (lf 1134992876326617116) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 76972189581324) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 972892974609006674) (lf 70926621122665) (lf 70926621122665)) (node (lf 105564055535632) (lf 7969939299124273365052) (lf 105564055535632) (lf 105564055535632)))))) (node (node (node (node (node (lf 286725) (lf 113260637044752) (lf 9003002003250161090620) (lf 286725)) (node (lf 8929061900174174208146) (lf 837765192095219756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 860280996711710732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 115455701016658) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570453523) (lf 918836589504331834) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 810743596075876398) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 81370840555540) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 8117450174931155845132) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 918820090991050768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1080966172667084858) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 14966128678) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 8117513229723985657876) (lf 3391789) (lf 3391789))) (node (node (lf 30239724199943) (lf 6443139088) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755205) (lf 981896874993287244) (lf 6241755205) (lf 6241755205)) (node (lf 16040943791) (lf 134148203995192) (lf 16040943791) (lf 16040943791)) (node (lf 3293529) (lf 972870983906426922) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764917767) (lf 89620667236380) (lf 972886378143219782) (lf 4764917767)) (node (lf 31339638464533) (lf 100061195714604) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 945860934504169484) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599027) (lf 1098999268176199772) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981059645083369476) (lf 1135012670153392192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860061) (lf 837768491569725492) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294605) (lf 107764957872164) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657838145) (lf 909808493555646484) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939732) (lf 819754091852234768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358017388738) (lf 1135012667535720512) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547845) (lf 1004418177033715754) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 97860293378084) (lf 3277113) (lf 3277113))) (node (node (lf 129204361715851) (lf 918820090991181852) (lf 129204361715851) (lf 129204361715851)) (node (lf 5302214727) (lf 9298122896727891165262) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 122608163815484) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 990889780730855474) (lf 3211625) (lf 3211625)))) (node (node (node (lf 24740152582155) (lf 13086818348) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339772796967) (lf 112155286896684) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 81370236092436) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227422780) (lf 882782497342259212) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642899) (lf 112163273048140) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 981883680853753908) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 122610311200804) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 7231925398996240449556) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 102261024309264) (lf 1564833) (lf 1564833)) (node (lf 7047028807) (lf 1117004865827602504) (lf 7047028807) (lf 7047028807)) (node (lf 8255266859) (lf 1004410480989077554) (lf 8255266859) (lf 8255266859)) (node (lf 3178821) (lf 103361072824356) (lf 3178821) (lf 3178821))) (node (node (lf 11142328850567594852366) (lf 864776896805077020) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302198289) (lf 1117024657037197396) (lf 5302198289) (lf 5302198289)) (node (lf 139104933028083) (lf 990899676537126980) (lf 139104933028083) (lf 139104933028083)) (node (lf 3424633) (lf 891820483057057848) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 1405189058262908980) (lf 1135020364117164076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332287332425) (lf 1004410478975811604) (lf 53332287332425) (lf 53332287332425)) (node (lf 1056879) (lf 9002812825677532119052) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 117660831187030) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 100061195862070) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 122608700391462) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359007) (lf 7969840197942238478356) (lf 3359007) (lf 3359007))) (node (node (lf 6510092321) (lf 138546787188752) (lf 6510092321) (lf 6510092321)) (node (lf 113813212455051) (lf 117654187327560) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517069) (lf 107764957872184) (lf 16980517069) (lf 16980517069)) (node (lf 3178833) (lf 801734195516096550) (lf 3178833) (lf 3178833))) (node (node (lf 92484965266054652776169490) (lf 927827291588378652) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396716473472877395984) (lf 12818571320) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16712130791) (lf 972888583004946506) (lf 16712130791) (lf 16712130791)) (node (lf 89620667195420) (lf 118754235842616) (lf 89620667195420) (lf 89620667195420))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119859854393360) (lf 9002902928456405270596) (lf 77978150488493595035746308)) (node (lf 31339638579237) (lf 837768490630152236) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 105012756152332) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283609) (lf 1099000918718709842) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 1080966176089964602) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 8043600166933097791534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 7969903243938975268876) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1080949679992307728) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 981886979388637242) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1004400584847409194) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 9002983966861419020308) (lf 3506479) (lf 3506479))) (node (node (lf 10847144912192639614982) (lf 981902372551442448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 963882476886474828) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 1004410481660166204) (lf 1974385) (lf 1974385)) (node (lf 3244381) (lf 7969840210036866383914) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5033271307) (lf 981874339434151964) (lf 9002984000946279481426) (lf 5033271307)) (node (lf 64325524299813) (lf 918836583665713196) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995510293) (lf 972854491702034444) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 134148204068959) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 13086916680) (lf 12147925139) (lf 12147925139)) (node (lf 35738221912093) (lf 864790090139303988) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555767885) (lf 122608834625572) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249018097) (lf 1098959680723779604) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 98961684070416) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 1116998268757901376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 990885382885965866) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 990889780730806308) (lf 3440955) (lf 3440955))) (node (node (lf 1053937981793255562) (lf 6715398554930970476572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 1117005965339394126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 891820484734795844) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 882803390479368242) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 10939433004) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 6443040812) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 860280997248581652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599005) (lf 765688905285812236) (lf 16980599005) (lf 16980599005))) (node (node (lf 1777815) (lf 981897979403911246) (lf 1777815) (lf 1777815)) (node (lf 106115557138589) (lf 1080962874132398132) (lf 106115557138589) (lf 106115557138589)) (node (lf 138553297944732) (lf 134153237332004) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408145) (lf 846758097833099284) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 927847081589604368) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 981897974504865864) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925323) (lf 945860937054306354) (lf 1925323) (lf 1925323)) (node (lf 3293509) (lf 990899676335603748) (lf 3293509) (lf 3293509))) (node (node (lf 16040452239) (lf 927827290380369948) (lf 16040452239) (lf 16040452239)) (node (lf 6510190665) (lf 1135024762163822678) (lf 6510190665) (lf 6510190665)) (node (lf 136905641205941) (lf 122608700686404) (lf 136905641205941) (lf 136905641205941)) (node (lf 3187075) (lf 990899676335603768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5301985295) (lf 981883685752750132) (lf 5301985295) (lf 5301985295)) (node (lf 32439015923739) (lf 136347495596076) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584173128) (lf 909832138022010900) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1007711) (lf 972854491232010252) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 131952334995552) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 981884780365381686) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 111063492804646) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 981896874993221648) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456770) (lf 1080983764853276744) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131957100675276) (lf 122609103093816) (lf 131957100675276) (lf 131957100675276)) (node (lf 3162451) (lf 103358120001574) (lf 3162451) (lf 3162451))) (node (node (lf 102816619602099) (lf 1116978477548601372) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026216531) (lf 118760074371160) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 1004423676739420234) (lf 16577880247) (lf 16577880247)) (node (lf 107212852920336) (lf 134148204068920) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 106663500726410) (lf 131954482479120) (lf 8117513256112264724548) (lf 106663500726410)) (node (lf 33538661834773) (lf 98961684070444) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045651) (lf 882810539720867852) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905708437720) (lf 118754235899992) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 95663954657326) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 93464864047140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 972854492306014220) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 105557411594256) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 981886979791339578) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1004406082405629994) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 801734195516096548) (lf 3277107) (lf 3277107))) (node (node (lf 32438747488267) (lf 131948912312336) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849485) (lf 963883575726997582) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 945859282216828988) (lf 2105585) (lf 2105585)) (node (lf 3408225) (lf 7305793452179133595690) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476770955) (lf 98966985670700) (lf 9003002018643323879512) (lf 11476770955)) (node (lf 134702859460787) (lf 1116994970222805036) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 1004423672578670604) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 6936642381429482881036) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 13087014984) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 98961684234292) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057693) (lf 115461539381284) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 945837291111497748) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 864791188308672528) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 1116998268757999680) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642341) (lf 1098983323848310826) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 107756703383588) (lf 3350935) (lf 3350935))) (node (node (lf 24741897609229) (lf 810733699665920028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 1117010363385823316) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 1004413780731969604) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539313) (lf 9002983983354093436978) (lf 3539313) (lf 3539313)))) (node (node (node (lf 81000834017446539126980612) (lf 13087014956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682399922) (lf 112155823800364) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076798001593970114710) (lf 1004400583371014164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050845) (lf 6936741460621285212172) (lf 17249050845) (lf 17249050845))) (node (node (lf 1777825) (lf 1135020366734786638) (lf 1777825) (lf 1777825)) (node (lf 864795044787683484) (lf 837769591886659638) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 794719) (lf 105015306240038) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 972858889278521364) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 1135012667535654928) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 1135020364117164104) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 1004423675128807474) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 1098987168514752548) (lf 3227975) (lf 3227975))) (node (node (lf 1974447) (lf 1080949679992668188) (lf 1974447) (lf 1974447)) (node (lf 6510190609) (lf 9298239996915272777818) (lf 6510190609) (lf 6510190609)) (node (lf 1117027414004498612) (lf 909835982755938374) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3416479) (lf 108858631045176) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113261375774858) (lf 837769597188259894) (lf 113261375774858) (lf 113261375774858)) (node (lf 94905178124558541550665754) (lf 119853210615852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16644776150) (lf 945837291984273428) (lf 16644776150) (lf 16644776150)) (node (lf 2105595) (lf 7231970430594467725324) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 138549404860512) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 963870382258569270) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 122609640030246) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8117450179329202356244) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 963883575726948368) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 138546787385416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 118753631862840) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 107759119400998) (lf 3293523) (lf 3293523))) (node (node (lf 133603213615283) (lf 8855419025868775440412) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438002440724053245970) (lf 666609717040283660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 1098989367538212938) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 98966985670672) (lf 882808888037507132) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 2483200005) (lf 810737553593761820) (lf 972885278631592004) (lf 2483200005)) (node (lf 64324987412501) (lf 837769590141796396) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 891789698409218060) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 1099000919121363032) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 105564055797824) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 7084369478396991160372) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 12818251812) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 81367618846740) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 6442811408) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 105558754000960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 891806191083634730) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 972870983906312228) (lf 3522871) (lf 3522871))) (node (node (lf 90068884532266470469812234) (lf 810733698323677212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758931085) (lf 1135020364117213262) (lf 13758931085) (lf 13758931085)) (node (lf 7986896947) (lf 990895278490615868) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 9002983978956046925866) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476885643) (lf 102265520603180) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 105558753935404) (lf 134153036538034) (lf 134153036538034)) (node (lf 119311441748167) (lf 1098983321835044876) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 765688905285795852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237139) (lf 927853684363739212) (lf 1237139) (lf 1237139)) (node (lf 95509714830349899919687724) (lf 1135006070465953844) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 105180088500219139439820828) (lf 118753631862820) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293443) (lf 765693307493105684) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1116992771199516688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 112155823800392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004680) (lf 846774592856358962) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473729) (lf 134148203675684) (lf 3473729) (lf 3473729))) (node (node (lf 1351112876580225036) (lf 837755297430192156) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6510207053) (lf 1135026961187029076) (lf 6510207053) (lf 6510207053)) (node (lf 112434676557187077582389332) (lf 972885284470063172) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342709) (lf 972880879511109688) (lf 3342709) (lf 3342709)))) (node (node (node (lf 112160656171146) (lf 138549404860460) (lf 112160656171146) (lf 112160656171146)) (node (lf 66524279136309) (lf 113255335444524) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 846758100181942292) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664395965) (lf 765688909446594572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 10939531348) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 864791189650931766) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827035) (lf 105015977410598) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 7231970434992514236436) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 119852807815184) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 131948912214088) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175161549) (lf 1098983324385181746) (lf 16175161549) (lf 16175161549)) (node (lf 3195211) (lf 1098997064119549988) (lf 3195211) (lf 3195211))) (node (node (lf 32439284441139) (lf 918820092333621276) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583899665) (lf 122605479125012) (lf 7583899665) (lf 7583899665)) (node (lf 8121147479) (lf 108858631249990) (lf 8121147479) (lf 8121147479)) (node (lf 3359103) (lf 972892974139195448) (lf 3359103) (lf 3359103)))) (node (node (node (lf 3422724115) (lf 1116992774085738550) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 131948912312364) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398212635) (lf 990896931314827284) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105535) (lf 9002857861673805905932) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 85764859985936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559201) (lf 864793389479493690) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 120959097602086) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9002902902068126203924) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927599370608674) (lf 1117005965339246608) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5167996941) (lf 927853679062138956) (lf 5167996941) (lf 5167996941)) (node (lf 16175194347) (lf 12818645048) (lf 16175194347) (lf 16175194347)) (node (lf 3178841) (lf 6936777505910978658346) (lf 3178841) (lf 3178841))) (node (node (lf 133603213598867) (lf 9298239962830412316700) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 122604942032908) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 1004421478253002834) (lf 66528306077785) (lf 66528306077785)) (node (lf 107215269134352) (lf 9002956967253887303740) (lf 107215269134352) (lf 107215269134352)))))))
set_option maxRecDepth 524288 in
private def p26911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43f636d87bc8f4f14943d350fb8aba158c28950f981e641d287bc071002d0c7e182831e9eeb0bc42f580c104b13c1626b86a709cd3ade75b84110856109c7794eb79d6e107c20d8ef49d6f3c142199014880f0c4c2034eb59d6a3adc2198f749d6b107c20d8eb4a1eb0abc879c4b321bd43c606e8106a1df107c80b50198866107c80c46e58e8a1b9286fc16721bd43b6316828a834b069414550eb89c211da2bfc5810afe144a874c2f101820952873c7990f8f1f243e350e589ae058425984e6a1c73bec8108413203542de7889023083a40c27bdc3050042029c85b831e880f16cc2034f799d723dec20e8f78a1c3323c707841d1ba9101e04c8406a1bf135c35384e7214a415286ec3110ab6144a146c2ef0519436e0b4814b024d2cbe04784089627137c270840283d705dc0f54a7b93de2c4c14c8b2e94eb29d41f58a7aa1b30c4c0478406a1af18b4146509b8d56426a86ac6ad0605434e1898406a1a30bb40b682d10605072603481c8851f0bbc14750cf85de18b414750cd8ab6010c0d8458b8a3214fa0cdc175005a066a2c3c58b0b0e144a18dc3050635432e0ba802d033d43264ac89cd0096291a863c6810cee1862862c6970c89430e0618452a1830bbc2d285a9052142fe0ba8031033d1d3e3c9874ea17b020400f8233083e41f485dd077014d1b6e3c986daa173148c32e85d2a16f1d4436ec7370db942d628085030c7142ce27c84fb0c7142c623484e6a15f15dc1758069038d0bee34c82e502ce0ac417d50a38d360be2388c40b0da90cfe18784e309c20cfa0cec0310339102e3e7871085d30264205425385d2094a82ec2e5214507f600b905d03fa09621b8c03906e115d62708575002e03940ad50ad8e721c2e3f0870aa1571e5c370c7d70dc1189e31486270a2542a601c8372876f138c03a83b6a14f00e41ba50a58e821e763cf879ca147059c17e50a18c4a038c13b509b8afe1a4a844c4df05de18dc34950858b660264102412d8b46144c2f385d6825704ac0a0812c9fbf087c219807f01513f5628d81828ebb023408d80b4886b10d47f346c182e21bbc3a387a503060c7c2dd853e8c3718b434946178c3619e430b44f3823a018a21ad0a5086a13cc7ec80391cde0e2436047018ea61d1a279c37b09e51ae6090806489e710d42918fe90e02166c7ef84f309e200ac008851509fa13ec84590850e8e1ae43ae835f08f21022380c4350a4a3f3485087011f0e00dc0218fd48e0342841bc8f3902e214947e6909b086a00ac00885231fd2145427f84fb21463efc0da909f0dde1ae438090a71cde00e47ec8065070215247f2819f023a09ac13682432111429e850852507123f32851d0a3071239ba851c37900723f64032838102423f92850c5251f9a0c1479c8171086a148c7f48515211642143a386b90f461b047378039006e3f647c385492145423e33082dc8d8314542918fe9086a14947e6908b210a1d3c36086f71e7205c484d801109fe13ec8508f87208e060c0dd820b043a3efc8478fa4a1431d3c36086f71e7214940c08fcca10b0c1418e801d1cde00d484244358a463fa479c90a1086a42962928fcca14713d42968f70a14313fc27e8233043a3b5c7d2808d002d10d685086f70d821d3c79c8023060a148c7f4851509fe13f400b84351dae10cc1a6831e9fab39bc1c18fd8886b01f437b86c10e9e1bbc35c876f060a148c7f48515011a023c7d28fdf0b3a106c1fb831f086a3f52850cf39004605c428a8182a13f05c411781b503093f5627e84f706860cf47ea509d82d2036284dc5251e72008c7e6509982d205b416b50978236017284ac74f0d82424e37b9046a12317d40648258a11f09ec103508d8eba1f3c3a3508b869a3f9a844c2071f49421e3ae87cf0ddd060600e8175036e14840c05085860a420476b8d751af20c7400e8e6f0066420e06880cb02b5420628e802108660c82193c39d064d41fe20f8081015141f628f8233030941ee185859b01020fe283cc0a920ef1bd436cc7af0db141d63158496a0e700dc02e506d8622156c02183728df7170c277853e811718d41454089811602240ad40078a5a001c29f906d0df50ede2c683b686470c34191505182f608e482846ff89c60eda362c6c50dfd41c63e7875ca0df0c3419347538d721d4a003c007000214b40c6506d8f9e1e92832c30d20c941ae3e787008eeb030c0ad47298d8a1ca235ec6bd0ee941a629583308f4f0e6c19346bb8d761e9a38bc6bd0e2d1d5635d8754a0cf1d843e08772864b0c3419246fd8fa21bf2832c527064d418e04680b48e2b1f3c37d47038e2a1f043815061811e02d282fc79b0da31ecc3684575818e005a2b8c57509f215c282ec0c5002d416e05f8016a0b318ac0758496a0af137c1b183b6827704ec09a862104f2191c39587e10fa5415617282faa0a700ec0e581b28bb7012c03d45d58bb613ec2ea5051811a16a41024fdba0a23f3c1c18fdaa0a30e141c68fc8a09f05140a68128a09b3fb41178f3aa09310b420a8fe2a08f05c40c05045a08e41148248f49041e3eb2823d047044a08341108f32a09719fc33b80e90519412610982291e5141168229047a08e08641178f26a08f3cfc10a8fa8a08b3cd47d1821d1f89410e5a183e112b141061ed83c5170540fe5b983d712c540f61e783d3077a25ea81dc16705f1) (q (ReplayFast.packedGroup 6 0x25c049815aa32b03a41648122a3270bbc074815aa32303a41474b9d973a0f2c4c5518f8b1a01d41dc5165817a459288ac297032244528c6c3b700ea163486681d2a317082c8b99044a313461c82a509f82ce064414b862501c6427c13c91878e5a1cea8c2c03722fd460e0ed918182d60b4c86a5155a2aa0c728bfc551035d42b685681c6a27b0b3489e512382ce427a5aac21d1f111c2626191228e0b064414b81bf0e0a1c24385873f038e199c82a497f92fe26645d783c716e925fe5aa897f078625925aac3dd07962d528bec3bf07ae0f3c4ad517b81d2435a49fc25d127d45663129158a2ef45dc0778200a2ef42148bb8202a2f3187c32351778b62125a8bac1df214145ce0468200a2e3032422a516f818611528b6c4e70fc6191209dc191027545ae1898311092945660c890af22b209e28b4c5a92171459e0748126a2cb178c129436986d203cc24c516386c6458633b867b22bf12648aec14d0dfd456e3728108a2b31cb4386511781ba188488b8108a2af053424c51558a7e454e35d8748a2a31f8c273514f855e451a8a6c533067944163159104a297030406c514982d2049a8a3d05502121b8c3a05145a23a0c7a8a1c5ad0bed450607280e7002d44fe2d390d8a27b03a4867513b8bda1a4a89cc5ad0d2544de2be81c6a26b14fc899c6bb0de144c6377912f8b3a13d2884c2b3221144b606e862104f144ae2a881ac95a3149c192477589c21dd249ac93515a12af634d9128926b24d41ee8abca253415432391278f5e1cea892c19104f1448e315912181d6441288fc183223b1be43a8511b8c6e126a88cc32b087b178c05e843c83ff18c407681ff05211ba637086e8a22f191c372c6e50fb94456071862504f142c6385872b2162071a889c0ad002d4446033807aa21f07ec12a510d8182096a38ec6e30e39442e1b18494a15742ac82a51098d364152883c0eb0931120e06f84ad0c3e120a882c363093104ee310864702761f4c38581c6a2070d8c87fc0f50c6e1262871c68908a942f63529054a16319b413c50ab8da61d02851c1670d4e41543eb873aa13f1a9c82a509ba156042283ec0df021141a606e8108a07700e40314fdf8cca41523dbc7430f6d3f5635e874c8fcb139c32387e38f5e1e5a3f0c03b00861bfa3efc13f0dd91f5e38381bc8d83147436041fd85e207f23eaceb721c51f4634f90b08bb705742ed41a585e60692314c6292135072617581c88f9f0b9485147c982e242f20cec54903391f0618390688f77007c83e47b38a3e427a3cfc1711fa91e4e1d086b88f1b00847ef41e782ee079a0bec17102f90bf617282fc838f0bac0e3419f82ea067a0d0c17503410d861848360865f0c1c1974333860e0cca0c7c173031d062e0b9818a831b05cc0c6435d86120d7213ac2e704e9060e0b8818282ff05c40bf418582e206120f6c17703d907a60bb81e88e8b0b9481d42f985ca0be217bc2e505ed0c76182831c86330c1418c4321860a0c821fbc30b07ed0cc6183833087e70c2c1f943fb86160fea1fac30b07e9120e26c84828dcf1d1437347438e8a1d0a399c7450e651c7e3a2871e827f1e7c09f46e38f3e1b8a39bc79f0f191b4e3cf86d2801f1cdc00746f98e6e1be2365c7370d951afe3c986be8f0f1e4c3c3476d8f261db2364c7930d911dde3c987768f631ecc3d847098f661c223bdc7c90ef51ebe3eb87d48f171f5c3c5472d8fae1cb2383c7d70e0d1bae3f086ea8d871f84361472b8fc21caa38cc7e10e311e8e3d787ba8f231ebc3c847858f5e1e1239ac7af0e691c9e3d787268f1f1f043c7476b8f821daa3b0c7c10ec11b1e3e086c68f031f443c047698fa21da2391c7d10e4513d63e784f48d6f1f3c35b476f8f9e1dba33ac7e50ce91bb63f186748dd71f7c33a44f58f4613d209fc6eb027d1b9e376813e8d871b9c09f400f8d86003a35fc6bf001d1ade35b800e84e70b9c139427785ce09da13cc2e704f1120626c84808873136c21c443b89b610ea21ec4db087941061e8904086b70c241ad435f86120d7a1acc30906b10fe618583f889cf135c27347a782f243fa186c30d0f4d43e626f90f89e0b059c78250ed85de43b283ac4df20e9435617690d4864f0c3419350c389c2430a86ec17921b9435e17790d6965f0c4c597505d8d4e417285fc549217d0dc6188837085d316cc17450a78622429a840c3052101428617390a0a1530c44854408b85de022a82cc4c720b1074e17981d28777138c1dd41ab82f206aa0d7c179035d06b60bc81ac8927137c249437786220dda1b7c31106dd0ed627183b48767138c1d943b989c60ee212bc2f104ad096e178825a88070c4c201429185de0a42145c2ef05150a261778288836305e40d8505382f2414a100c17b040108160bd8204880b0c4c202433d861e0cf222bc4e108ad1156270845488a71384229425585e2095212cc2f104b108260bd8208840705ec101420782f6081a0d9c17903650cee187833a866f0c3c19b4339861e0ce21b9c31106e50dd6188837488130c4c204444f89c2113a228c4e108a10c0e1768302a203160c82b449b89be126a24bc4df092d125626f84948933137c24c4b1386262c4a866c179219942160bd9084a1230bc4848471183d61c4405446e98dd204fa7bcc71d0efb1e7c3be471b8f921c6a75aceb51ef143fe0e5803b035d) (ReplayFast.packedGroup 6 0x45cc11a820b241e14242cc8687029e060c37b874f0642170c1bc8da914f6125c71390a7070237d253dc11d05de19fc34682ed23a229ea6d9cdb31c16103c06a8e1a9b67109c20d80d51bf5064e17782f11b66008c0c9905122e6082c3cf86f10d763004296834d0b16035466d4a93883618042e141939b66008c8ee82ef05e2064c63a8a930836322c2d482030416484a549c023180214b41a6831f0e921aec549419580461e7c37b874f0329064e6d981930046484e3cf86f10d763004296834d152748dc29e4195869a0c7a0c9cdb300460c14600852d23ba05cc17782f105e6082c1198201040601f400885990a1216a40d98c3f1a6e382c20e9213208e0d3418f874709ea064c0ca8a92a4270c1460081730dde1bdc3b784f50e9e0fe42a4832108f237d41bc8c909b67077417782f11b66082c8b991f10466318a6d9d1dd1b720c2c60b8c010a5a07740b982ef05e20bcc909820122e6080c8f8807d0022318c2cc8509003e107c0d9879f1a321bbc3b784f507f2152423c8db324730e646485213982e48e43cf817f003e318c8dc8235242548e660b86f70de21b6c35d91dd1b72300429682ef05e248dc29e853b06a236fc6b386011ba203542d48c630412007c04080a1002203dc02e52378b1e46f291ac34d063948ce105879ea463305c0db8d18a45f181429f522d980e44d4611522b8a5614f2914c183244f447418e522581020bbc17891dd041216a4705522380fe020464d91dd196d4886016802f1a3244d46d9521f8452060a90ec5010ae5486e90d851b0a32329a90dcdcb0a42332290cc11f05b9485e2c7856ea42b163c2b852139a3206d46c552118a461744284856aa41f0bbc178920d811a0822905c63f0b8948262a790a8a40f196c2e892058a1215ca901c41d086610bc65b8ccf1986169c900c5230cb617428ffc0f709a547d601191f5030547f628485d2a3f719748e251f98cba1762899d1330a7547d637886bb238145168a28182a3e30bbc1788dd1236a350a8f3c2371b15478601b81b2a3ab00b402b517d8df2411a89ac2ef05e6156c02181b29c2b44cc29e4d098a920d72681c6b719ff1bbc0c14ce98a2e087c6744cf98a3644d43cf4cf38a3e08740c14ce98b3a4782671c6bf0ded337e8be903d16a20f044b04cdb99b6337c70d86011c29337e30286031c59336e6ba8d7f0bfe361266ac11b0cc532462a790a6989713ec1924c019802338c29291e71803300467f83871922008c2908c0119fe33546258cdb041647c42108415085a33e46798d090476337c8ea81850dee1d3c18e8ce91a0547c664880230a42336c105911fa23e0c82677c6f9030530066488cdb041647c48fd8ce30a42008c0c286f70e9e47d48fd8ce323f23354625838906f63004677903b823a40ea8fdc32323f347e41868ce2a3f30de48f88c9119b6082c2908023030a1bdc3a791f5863a0d3468151eb805e47a637b86c900b10cbe295832e99d33354625834319d246ec28191e899ab47ac66a8d090866338c29291f4a3ef121485351f5a3d63354684843323cf0c946714cd5a3d6479c2918cd4a3d30d0c6748cd7887e0cf266accd723d21bc435d86ef20e247ac04e8c9119b60bbc179832519c6148420e8cf30b4e477411e865f0ba2340c2fc91c119d210fc20190d308f212140088cef067a140429481b30a7e335418b91f3806215241af4cd799ae336c1058c91003e47a437b86db014247ac33f868d19f210a42098ce319e60c9c29385a7180203f466f865f0c3217428f8cc9105de0bb48ea91d319be33540db8c0123df19848f6c12105b947ae66b8c91003e336c10590bb23d3324400f91e91922146c68151e99922336c1058182a3cf33fc2178ad119c5479609082ef05da478e32f82dca3c317fc21585c2864f149c1934cd7810201fc67991dd19ad477e00f80a6a3bb0bbc17891db813216cc10451d98a9e15aa8ebc39f20dd1c0e0018005033e1c0c0f651d5992206d48ea51b985de0bcc8dc51d599aa474e17782f32255474606a8614a39f046c16b51b58b52080a66dccdb192146be016805899b746d466b91af041e336a379c6c70de5473608e80b4a397169c32d85d8a393048c07e91c7936a26cc14d89b8a38b0bbc17682d8a37300dc0d551af99b646bc67191b9126a340c3008ad11a11470e00f91b2a37f41dc0c151b98cfe1a345688612a35f05543478159028e148401181830dee1bc436d86bb2372312c06c91af014e10cc217841d1a1233fc67985a7237e17e423a84031a0612148e08ce90dfe0ce28e0c3430a56162a8dfd1b91896008c29081830dee1b6c8d780a7086634242178cff0cb617528dec2f305da076a8dcc0d5237146ee21f90d8a37333e466d91b7126a181468151b78cfe1a3430c51b585de0bc41018201210a45cc2d4807d19e6312c684841f0466007c28f91b3a176060a8d8c1850b861e8c37a51af85de0bc403e807f0402335a8d6c5a7165d46ae15687ce92b746ac4ad8b51079a25824adc3e10792256a8d5c96316a60f2c5b951a98802115a89cc5b12271469e310864683f307e404d85a70481469600f817ca347052c24d51a1869e162a8cfc0f50c6e125a8b6c69922d9467606e862104ed466e292856ca25b0aec0c8912ca3331c6c39751978a420c7a88bc2a7222d426e25684ab1789025e84d84e68127))) (q (q (ReplayFast.packedGroup 6 0x313e17782ed05ba19746274cb182be451a627c2ed05de0b743308e2695b346e417782ed189e10bc2198d2d1a6e2a7e09091e2951b46e45468c4f237232dc6864a8d953e2a346ac8c551abe08cc0ca4a9f951a2b6454f8c6f8a42008c6584ad9953e06546424ad7832e2b5a0cac52103292a7e10e821b19152a3654f8ad918aa3004546824718b12b66290802318020bbc1768ad9043601fc54682470cba0b7407b8121015235ec36c83810e9a0c8256bc52100460c140b981871a052a3617782f105e62b5c5468191144d2b66290802305de0bb432e82d905ba082c0908d550702447a54fca9f1a9231bc10d807f0a42008c17782ed0cba2b6265bc5210046086c658c18300fe42ea56cc2dd01ee46fc0544a9f8cba2c3a1fcc08707f126c684a832085b7197c16d43f98b420fe20f2c35f032626c46c58c130046148469e8c5d0436060c37783052372345411e81e5083a10bc2198d951b3a2b646d441e5980205cc17782f105e62a8c5548a8703ca36ca4d8c35f0326051c0a78a9f1816048c10a823d180226c464dc247181d311617782ed141e284414c899e955f06d48e98c06953f0d7c0c98aaf047a2a7c0da8c44953f064c6a1821505de46e454f8d189923091c1334c45a3723462557c23d155d2c3e291839915ab153c2b94ac78dee1d3c1904aaf85de2b1c5578c55042a2aa41368ad4955f0bbc176822d15522abc14b8a16958f2b1c62a84331abe10746a785a7085e3554579c65b15b7148c2ec4ac7958e2b5420e8433085e2b6a56fc29b14212b6e8dc8d371a4634b456cc52323952b568dc8c4e958f085417781b5153f09b45074a9b8e861f321afc193194e0d7c64f4a7b8bf214fa388c39723ed13ce23d8ac686bf2fec279835e8d2308ec16d44f38d2213cc17782ed0e2231142178a9a8e230bbc176811b05b91a462798c9b1802091c17782f105da328c8dc8c9504da2b5456d82b1143d13ce2798c9b1802091c3488ca30e220834600824705de0bc41768a9d153e0a5c50647119946326c17782f1047e173456c826d23723252348c63b0e22082c53d823b0b9a1a4253dc20b09e6326c6008247199e14742ce85c10f7e1ca4133471194f632dc17782ed0e22330c09082d68e2310bc3888c4494f7106c20a8ccf0cbe330a4ddc5090ba126c617782f105da2a7454f829913611c4608d90608d23326c600824705de0bc4622841d086610bc65b8ccf1986169c348865f194608f454e85d704da13e46fa8c948d230bbc17685d523da08f2279c5f909e6480c62244f385de0bb42798ccf083610b465b8cc3023a4184847823e89e7148c2798cb7082a330c1d0920689e7148c2d385d10cb6330c21080d519790d7e64d8c01048e2fec1af84eb0a3a333c27982110d223112279d1b9192a0bbc17684f304da328c32e82d905ba08ec07b8c4500fe008438844f385de0bc456b435f99362fec1af8c4509e61a4617782ed041608348e78ca289e7311460082470cfe0bc434684f301aa333c30a8cbd0c062bca279c2ef05e20bb45518adf15ae08ec0598ca3053226ea1afcc9b1802091c03f80210422029c7bd86d90e9a0c8417883d31275064e17782f123ba064c53d8ca717f632dc348820b06be333c11c85a9046e31141049225083a004402e8523188a00840a3814f01ee049c054865b07421b643a683210ae6153c1bd8cb086bf064c6538a7b17f61a441af920f188a008417782f1041201f48ee8cb70836082c279837921021d443dcc6dd014d13ce0c991dd196e166c53d8bfb0d22082c653841b06be483c62282ef05e2082403e801100421ee491c847907f21de436e84f28f7332dc20d8cb10f721d341bd90808f73008436c84f3815203dc031435fa3ba32dc20d859b04160c142848df5192a13cc1af8c910b8a1ee43b783f908f2429c6588549161d32468ee8cb70b36106c2848df5192a0d7c6484dcb8d6e1b521afc37907420e646618cb10062152423d83f920ce0d7a279d1dd196e106c2cd820b000a488c6228235194613cc3a687a30b8a18ec31f8cc307424742279c509196e106c2cd820b060a0c841bc84f30b8a324631d91d089e71ee46fa8c950d0e053c5878549196200e464884f3092d2c3e600817309ea14b46644a9ba3da330a348d1dd05de0bc417982ed040245cc10180110a1216a40d98c951b960b6465b8ca7188a1074177869105e60bb416b812120b2330c91c8cb108f62c3c54d819114d5372e6678cb7194e311420e80210b32051c0a78ca30462372c8e883a11986049c31f81011371372e343867f0c76198c2e283a10f7a018c36d80f720fd36162968dca94f7064c65385191991064e90d921314f6064c8ee8c851c0a361401192049b0b4774702841d0102008c6c291b2a46f00440304d8585de0bc41058227040616a46c2522580fa4892902c2332409484e0c98dcaa40b060c20f80812175478611991f094f7064c53d8dca9b6706240cc84f494f70bc417791730416008c53d8cef0f7d29ee01182f105de45cc105920f09f614242cc905123ba29ec6138c3f0836171431d81830dee1d3c19083790ae529ee17882ef22e608d4907850920a247746d98a7b1bea38b48f08d110c06035469451e19b46166410585c50c76008c3d986f70e9e0c841bc91d189f648126fac2ef05e6478253dd1dd05e241446d9802305de) (ReplayFast.packedGroup 6 0x373c20d8e191be6333428f801b20f247be1c18320a0f3006c28f90bb1c12166c26f87510e9a1be43d181850b8a06ec31d90791b4d47961148ccca3c738c48308c89003201140a4815109be478c70491e50db21d348408dcf073647b62668dbf0245479604091cb0032137c0518d0301ee369c33084cea3c7472c27084df06260ba42028d5d00fa087c18680a71b9e1b643a69080a39710cc1868dcea37f020411580a6a0c338641bf8df29a0f341c00e911d1b9d341e7189061223a46fc68351c18a0608128dfce191be638c46e7842d093a011434283a3199d44762928324a0c3322407f8431199a147c11991bf01551c0e190911d0e05386627084df1c323824271906106ee004420250619c3238242848b129c33137c83092391879129e06a84e109c6386419b84a693e3137c4f88bbf094a2f128a3c4df09c642b6021855b06ed41868308c89077e0354856506181020064713839106f20e546e78e25083a03fc05186d90e9a0c6c1a09060a26f197c26750ad9c3210dc830cac31bc1341e85d8e08974f137c271836f09f241ba5d2d1270c852e0627084df21252b0e27084e3067126c601189b094c30e341904983a1fa17124bbc5a90bb1129e21b8de080df01bc89b43bf89c2137c4bb83bf1c4a29845e484a7171e260c85d8e0908f610546f983911b9d260e6448431085e260a530ce2509c2137c271849f17420f2c4c749839b9e2b4471843bf92ee0efc1cd8dcf1b5a32241bc84e109be138c5d2856707420e542678c3d1be6260c5c08a61174e047c0598da7056e2b0a5c0c02f003a03dc1e183cb00aa1b2c3a8831d0a4233324c1cd8302ae138434584df11ce341c12d8af7048e35741748e09083a106c64490511c6125de270897717691e063c0874892ef13842718b970796260a4b6c06f0afa42b21dfc4e109c62e044c8896d077e25da5c0c4e109c641841e583d71701418627084e317460f045c74dad8866107471890e71c112e9627084e3174a2e8c5e583c516cd2e9627084e3174a0f241ed8b4c974b13842718ba507862da2610cc3d228e30c48e091471862472c6158c21187930ae20790bb1855308661085191b5a1eac3a79061063d472e61e914717f200846108519186210a418f87490d7636b461891c18c0a30428a3cc3d1842146406a8bf90042447c18f87490d7636b4894c5f921d542ee27084df2175447e219841d188630ac873c5a7162542ee0478404a1270c4c174507f8cc241e608f84cea0c3008c5ff4e2789be138c6fac54f06dd36fe26f86610995308627084e3068630826d6c4e109c64704610c339184136a64f889e9894627a26cec63701ea0a3a6aac69b0c3e44a26a7c4d7096216dc3e890e70c15352635786188c371aac30d4d37a2a614f2696c26b0361313e0dd8c4e87ef1b24849433387ee002c1994c7f8aa231fa667c3e9093a333a691c22f03760612686c5ff08dd340e11880fd20fd333e249847b070a2e1a661c1b70f9132de2a88572993715442b74c7fa42e14f263ac5f10a2531be28d9046989f08b407e9079030930ce2a78372984f08cc3cf4c1d8ab60dd2603c6af0d252abe26584d3155303ac24d4aa38d421f7a268c0f709a11ee63dc8778950f030c228470380460612279c087042a07b46278184801b13cc275817f0dde41ac205800c89e707a438187170dea05f216dcc0b05b6083c60744ef989e060a16dc4ef18260b6c619823b0a42008c60084f3245a2abc61385a7150e108461691bb181e3074123852f0052060c0c786fd0de12a1e17782f115462aa40f18a86955f10540438a8689e730cc343814f06a612648d68c27082a13ca16dc23b05de0bb408f82da89df2abc0118521030a1bbc835840b18de301c89a871518021a1c33f814f0d1a303c1238c7503d613bc2cc85a1031e309c0148b2f183a12648dd8619240131d6600800b031e14b461c4c6f980209b464d800c98d31214597400d83d2079c278800d033d3166290802303052a3617782ed23dd065e1af8193032e350c60b8c63003e086c03f8a8d1b7e308c62c86ef2436060a62ccc0102b20bcc1768715081607ac27785990b42063c6dc80291b5a10fc0ed840321a60ce4880923698ab147c2ce818303d6313e20586ee9847064c5facd4318022b661238d66951b11640f2c155028e03620cbc1e506be064c6008155028e008c2908a8d18162fd410d807f032e301c607824703061bbc38a840b03d613bc2cc85a1031e309c0148c1d01b20bbc179843f067a434c28080110365065e10d819718dd2b5e8848a9f8d861ce2543cc0105de0bc41798aa315522b5c543419780fe086c2908023083a10bc2148433184e30cc6168c3f0b4e303c600824703061bbc38a840b20e207ac0f384f109de062c0c781970052307421f833908060e9423c848506c2308a546c2ef05da2a3456c8c55085e10cc6aa8a9f1abd2b665468ad9189e31642178c8498b32a3456c8c4f190a388421991e51c59313e65b8c6918fe048462c8c010a5a14840118247041e060c37787150816063c00581eb0b3a313a634cc010a5a1484011815905e20bcc176842d082a10846458c7518f6169c62c8247041e060c37787150816062c0c7800b0052079c6348191087e0ce40ed8a230806440418b8a24996f1484011821b00fe10bc21981830dee1b6c62780f70141)) (q (ReplayFast.packedGroup 6 0x2b0c6574027865a009c186843906aa006c2fe435589be41fc3be83ef217632ec02a830d0bf632940dc8c990a860d54669874d0836166c3d18a590b860adc2df4a598c0232822a1c5510d0a054432d85230a8615b414681d703590fbe3be8055061a17ec26f81b703760fbc32d85230de6133c1bc811f246a345c3a4834d0aa21aec2b68ce10b1e14b429e43ef83761df402a830d0bf642ec26f835507de41fc6d543ef8e9a1e8c02a830d0bf642ec52c8d9907de359252cc4df20fd1df618684df195606ec83f8d8e8bf7146c3be4439804e0cb41868055087217f42fd877d8a3232aa2fec01d195517ee013832d087217f43a880550d961df418690bb0bf5278e2a881b08efb137c32d86f3099e0de407b8059005e32d2379c4df0ef917f618690bb09be17f41bc86f306aa1df632d84ca8de70dfc6db45fd88720c3402a9235195510e621c830d2176015426f851b003617f432d84cb099e0de407b811f0efa1d4491a8db71a8e363c017821500b21bcc6d3477d80361bb628d917c8bfb006c02a851b061a17f43768dd48bfb006c02a851b061a17f4376d09506a917f602a8439061a36f46a380870b4208746d386ef081607ac67382471ad50d562fe83551bca106c6fc435580aa19f4345861306a917f61c483208873150c5c0830d00aa10e42fdc4e31956334c65d8cb50a32007420d802f070647bc52f8a6d0ea21b2c1e580568873150c18684388a8716a411c8af28873015428d801b208e1bd43d186f70e9e2e0433e868b0c2610e41aa8de51ade37e41f7c59b04522a4a1aac3ef21d60d5221cc51b09c2137c6ea8dbd1ad6166c114860114ea170a1f7c383069e0c7217ec1670d4e0bf48528f0486ab370c6f58e1f1bfe106c8f7432d804e01546398b93065a319c28c801d07060d0c18e87470ea60e9c4c18c4c866305240a884df23d90cb602a837f074e0d1c1cd84e31679009e0228055029205441f7832d190631cc0928a59177a2e4c6478c8318ce10b428b801d14c21d1c8388385005e01140a48151024a116401383a706b5009e63e842d0a2e0074530874d0f461d1c3a9830917be138426a84df08f611f463c831305d2315c0bb859d189617ec2fe84f50a860d54376877d13c610e421d8343004e0cc24f1c4e109c62e8c25289e298fb14b46264c4b8b3a170c1098c5a977b323c6418c67085a015433e868b09be31f430885ff18962ef252cca5900a9312e5e184a513dd29663638c7908f629645c9cac318d9296626f84e3068e0e9c5a746c798962c4a196c3ef065a2e4c3638a5914b719f4345861321d5296685d867d0d16137c3088a5914b611ec2068bbc94b7383c21184e51785296626f8e1f1bfe105c52c46c7865a0fbc5c990bb2252138426f86c71c3e383c2068a5a8d8f01542ff86c71bfd2e4e5c980d51bd52e4e85d84591b7d2e2e2968cf0866713c42768332970f18046b54b7f8a5a339a52dc47b1772118c5d94a5988f62ef24eec08d040d0cb61f7832c87e32b0c6ee432d865a006c663432d9c5642ec701859b00aa145c6f7802f14b227741918dc908360e0c27084df09c62e145c38b7f06420fc41aa832d0e8d296652c911d1b9129660228315074527760b88cc687df011402a8ad11bb227746e483a307dd230e32e8da0865b41c4184832d06b90fbe1c1801d00aa14648738e03005e0c2427084df09c629645c28b8716fe230c19083ef07e20d543a3832d8d6e13d41968d5c94b32e2c1c190e71c06138426f8a5b07d629625c5ccc7036e06ec6988da10a46373a4eecdd9005e439c34283851be6277428c801d17262e2c1a6831d0ea21b2c2918ccf00b232ec0db81bb1a4e36646e7c65d196d333e26f84ab09662e425c5c385008a2e2a5c9c415199d27761c290e7008a1a140a4815109be36f423d8ccf172212c42598b931b9e27726f9c045074537862a8856c9bb3439c0228de51bde36dc1c6841507462e2e0a4815109be2e1c5c484a3094a2e2c4ed8dcf8cba04a26dfc4e11bca37ac6f7840d09ca2ed421b8ac31bb136b600d90469b4f146c00d81849b0711ec1fc4d5d8a520cfc6ee4c898b52023411c8206987b0e547134983805214bc19846d78a4a475a1dfc3cd130d0cae27b921c80ab015461e84e109be1b5c704831305d242ec2028b1321ce3574644807d0a06166427d8e31043e0cfc6f089831c4a10c4195839f1b9e14741a08f7a865710c470c8df3077e138c8378dcf0a3a0e047bd832b16fd260e10f84df07420c348e584cb099a373c31d80f70a3a171487e878c8daf015461e84df0dae38c42cd8d831c4a0e8418684cb099a36fc6e7863b01ee04746d3851d083632241188021130602aa6c1c6d71c6238646f986c788f6105c3634d0787922eea36bc055187a333436b8e24999b137c32d83a109951b5e02a8c3d1c3237cc23d86c7082a373c36ac39f20c91b1e26f84a789c62ee418dcb990796261202ace191be6137c0228ccd00aa38941c28ad11b9e439c704847b082a0e8c5c3405589be196c02a8dcf0736132a02ac4a7191201541058af30b5235741088d8280ab129c64490610cb6006470c8df3005e137c2678dad01ee02ac36a86d70db241c4363874d00aa47bc18d84e9078e0d72253c65b077e137c85d84cf1c1202cc5798503094d33367188d071c4a478c66691e51b05333685d8e09061a) (ReplayFast.packedGroup 6 0x324266ec4691a9d33662f08252999f25e45b6895f07962d3a4adc97b12b532be075849692f325e41ee83c7175125e64c983c312f125f60a58143024925ee4be897b078e0f7c5d6497b92fa25ec1e2899692fb0f741ed83c312f92e56298833a92d340f44b48971078e2e0a4b4c3dd078625a24b9cb9507ba0f6c1e78972972b2e544cb83d112e12e561ef83d317292cae59583c7164132661a0834d20510636296818c98ff31fc10e821b1dfd31fe76482331f6531f663e8fbb04663b2a63ec21d04363c4a63ccc011afe34cc6ac81b504da091c00642db85b6305a636d139040d319e05e85e304ba077c21d8f7922c9315e26b84db1799314e2c28512989b0584353914e987b16a42e8448d808212341ba470380461c0a602c03703612eae0b583029727037c0b0810887f3180411483f896e316740f54b4b8466087c64e4a75810201fc6a845c3823641ca21bcda913d5104e291855117790d2611381828667148c85c865d0a1215b2174cbab0666015c85d8cf705d20d242098ce706861bca209c33300ae42ec67b82e915a20d26685841b082e339c1868d0085d30ba4199805719260d2428d8bab15a2339c1a18c4d22890ba61748cfd0666015c64983490a362eac6858cdd0c0247d42e18ce686930d24685822919b90d260ab868b19ba096c1078b9286672eac2098c530666339c28c83431ef6324c1138cdc8667104c5d584e3068e2e9c67883a716950ba65d5834905d2339c61e84e109c6009c02b8c0521760e4c67b8cf1086e0e9c5a642e997560d2419f8519189a0ba402b8c9302e22dc41838437081e0c7c3a387530ede0ccc27a859b0b42342c53a8cd885d3313428c8bab06921384209831f0e9a1e8c1748cf7086e2d62174c4e109be0ba2629c4e109be020403f8cf721263362626c02319250ba618982e921ce33646748d0a987b104c5d5834908b219f43458ad10c222d8468585ff19f9104e88e8c3d18a6104c1138d6b21ce10746b9441398a6439c61e851b175613842098429083a31346ff441398a6439c61e801f0a3644745d58dbd0826370c0c191290de21aec28d833f068e14fa629d11d19ce30f428d911d013a2eac27084df086610a48708e1f06260ba46b0821b189b47d42fc8476987b447461e8cab0866334a61ecc3d1897439c65d4c3da23a10746554ba787222e9a610c2cd0cc52f7e83b91de97af38540c14bbd8cba15b25d5cac319d9029e0408413014d05de205817709ea07b42a08d2c9727414466c4b8b803e02048d94b7f823a13321a7c023069e451219fc52d0a5633b4294833e96e342ec67b4a7b80464512379c057004e015426f90bb0de632ec5ff92390daa333465a8cab198e14641c0841506321d1c3b78d8314f63272579c037035d29ee53a805694bf148c8fc46f380ae1bcc1058a5f0dda33346be820f0442355c3ae8da08ddb009c3768c3694bf1bcc02a851b00ae009c26f8ad10df648e453d8a5f1b6e008c20a831f0e921aec6b78b8b0416146c10782210a7e35346c985f922d12a4e0e0818a94f7082c85d8d73041e08846a8875d1b31297e23d8a5e94eb055c345825b20a1297e26f84e316b62db45a784b1095e2dc45a083c90ace2dba3bec77d041e08846a0477d9aca085469d4717973212c45d546f380aa146c02b90bb004e137c38b80231842060c91c86f70e9e0c7418f83790de61df420a89ff86f637ba38bc0570a460154192851b2176055c3458b7f1b7a339c12d8d6b20a2351c2d08087048e07ac38987170dfa1bd40c7800103051df670183811bc91bee6108c1a80af009c02a8bf91892146c3be86fb0dae319c0118a5f0ea21be44ff8057030527fe02a8c7d1892009c5fc877d0a361bec36b8c670046297c3a486bb14f5015e26f923918e61b5c633851b0efa008c52f87470ede27fc1d08c8314ea169c2d48c7900ae315a53ac20b0a46175a4ffc51b0efa1b5c633802314be1d2435d87510df2148c63e8a750b3227fc629858b208e060c2fc81b5041642e46304a5f89be48e4639831d07023334641477d8efa297a53ac4df247231cc184851b02e231f43a3874909ea1aec2a489ff18a51bee647802717f2015462486fb14bf1b5c63349ff8a3631f463f46fb8df6137c91c8c730612146c0b88c7d00460dec18e87470ea213d437c85410a92314c01b81b10306087411789ff18ad0e4e26f84e307260dc24ffc27b18c11bee27084df0b36167463c909318ad1bb6610830d183517f6102829088e71bb44ff43f98a3210b418c874d0e921e8c35d86fa80af11ec20a83f8804f009c02b8e27072231242fe8e27072201546558e2706f210e43a68785187a331c1a680d51982139421084730c0a328202cc1b90206016252cc4ad13df12dc5dc4977869e46848a9831c8efb2b0c1a18c6c8ddb2f5c2528bda80af006c02a851b004e451c71383790722015c0db81bb1a3a48d43a886f91a2e146c6899233030608a41078d391a1e148c32e897680af009c71383790036015428d86ed0ea248d402b46ed80361bb402a405789be009c271854f06ee00ac71383910036015428d83f716fe0de400d851b00ae1df44f78e15208d27be2718983878e0f74532477d89c60f341f08a648bf706ec1178da68b872b4452d45bf874e260a2a1c40b03d110e628c923487df047c26f913686ab27bc025898a865b)))) (q (q (q (ReplayFast.packedGroup 6 0x48ee2f884549ef33a8c10f8f2a96fb2df47bc8ab70b722d828d8c51f23613de62db8f78a46b16bc2d58692a46717b434985af08ad3d3620b8f4ca45b10b47adc41b1eb548ae68983e30e971dac3a552298b4a168c349522382ba0aec0258108a43b18b41485217a14e18d42ad828ea427058c15890549af3058c14b90549aeb35e46ba815aa40f179c2f28512a40b154460252038d62338a8fcc6af21f617942e38612a31b46340ed51f786da0eea8faccdb126947be60783891acd47b616491908aeb0c3c2ba51e58a9e0dda8f1c5330d25475e88e83a281cf02b417990f702b6039c889507782c64152050c01f030641dc05041f98a1e07e2855c163215601ea0fcc51103f2005a4ddc523137615b28bdc5a7080540ce369807a9faf40cc8124847908e284c51d82ad14a9211e4238aad05622afa423c2a9056e2c9a422c845108e005a7e3c4f70a0215b256fca0f15be2872671c2cf175504ce39e87390e361cac099825285d30ba402a40ab8a4210745c540a58156001405249c799c605f24abc957138d3d2e5e88bdb095a27ea6a3cb7716420acc4ea46319f8e3f441a08fd683e717bc0f941f78c6207da5b5c62b1e9503262fa80c8818f031c6a34463859a45ea22fc46308be2dd422d8b6aa39710d419251b3847a1974120502ba03a3a541c1902a88bf118c234845e88c72d745b0846316b141063ea8eb70852103c7854f479e8e39f40db8f929ff743341d14bad86820d347fd43bda0820f3c1de8baca33b148401192289e3b107c7414e599cb23c72819d033083a3c4a72cc1b503763962754cea9233a3aba754c41b08663aa2031c0390732018a684c0311a113c7678e81b91c8d46a673c8f43036e3e3a8d0c26d09e543e687c8c328a3b14747b24ed59da23b7420d8ed49fc74684219841d1fc546867e9841f1f95467620e8f5ca2fb166c2e25171a11a0d72464cf4d1d46107c7a9445f88be2d9a2d9c5b3079e0f6c46445b3918a0f4447740998b660262516ca2d138a28ec1518afca2d32de41308aea945b45a41578299145945a64d28297137d3f1e1a683471f8d28be14c82af145d3c1e783841b1ded0fde28d83f6a17b12944594e158a4238523dbc5cd0c251a9635285930f6e42f21fbc1b707ed41fe876907f21ad0d3e213834e963314e42c949c194a20abc4eb495792ae0a6c15989c092af2c6414c89fc820f188406e81068903187c06f84ad0901041e08386468e6716f48b6471f9202255a173c2e70bc2097c0ef86750e3e1ccc8a9ccd9026704cc13b4b1d8b6e11a4258916c925b24b41e1892a92830f2c58e49038052063a480c90112060a9c4a05151853e0a844e5495583be2c52480c29b0566240249fc34d0a323852494c54b0ad5026604c8408924f249c4948954924f24fc1318261124d24fe49f893492b3337c4b4895893030f0c4c04b2b9656254a7d9c6830d123eca8a7c343245544de14f8afc9eaf12dc7ab4b398d420be24e3c9c715fe0a9c59c5129853626fa890c5a90409442625284b316b5270e14a82ab055a270a576c26315d90dce2a98372a20b00d4019815aa1fb077c8b250eb807e056a870c1690166049c07280e7002e05ec11e50d18c0240da85cc17902f622746e788829adf15540d641f7859207dc6b750a5811a473254dc15f05661f3c54d9058a137174c822507f81e206ba372c4bb0dc941e62a5856ca0d303a416481ef051941862a5856e98a7162462950598d2a16dc30549a38572268a81ec313061e113a42ec85b10ba144a42bc85510ae144a0f9c1f304ad40a603b815a9237246c1e18918a01f00ec0d74b7d96fa2d8c2dd8abe9f67126c0a584569ef7187c06f86e58c8a041e37281069ef316f449a42758c4209d27abd151234d19ae3e387af0b7219aa64ccc99204a0d1c8074f4b898e441a796c04d134937660088076887702f421d4c7d98fa37647968f648cd7190c335860a9e630b0c10482409e5b087c1198f309d970d047a84ec98d3212c42734d8f896e0acc6c74ea582960962718c161054641a2712c499092603bc8694dd998fa3ab263fcc7f1bb1387e12081f505b90326064825a9c330f6c48f4e15804638526e1c0951b851e2e3c5873a9c2b425468943f780360fdc8ea412f84f60902086c09f0217042c097810c9c13126c2674dff87962b3a49bc27b05b924a649b825f125137ae1238f2a9bb33d5c752821f1e5936fe01a8dbe9b9f03d41484cdd8bc233726e1c27d040d36fe08a805c9b570a040d84da9811a08126c7cf05214a1d126c1c01100b935be074828c947335bc1568295147135be51582a11489357601b806092ef024410246c19a6e0c72182c3050d81168628c897689e7168427941fd8a1e07f216dc19305b501660168058869f14641a74c55843a3152627c01b189d337634a8cdc8e0714843814b93894a2e4a1a4c01f06912ef62918bbc9aa300748f7461b85de186a681c0191a05298600e8a609a9f129484d47d189ae1f42689c5211a25351e2f691a89a830a9c8ce4d3982be4422696c4c3220906962629120833b18d40d2417582ea06723ddc1710f751d1635387449a4f1ab48684d1789be4162689c0230639343e1a3834d1e95342e0bd817919fb0b641708cf781d20a42678c521085e1c0a676c48506e933a604480b499cf0d9c03983b499c317d48b84c91841e) (ReplayFast.packedGroup 6 0x37340048dc707ea06341bc838b06fa30640238db4860b105c2188dbb237631920c6cdc71ba6145426e84d909b6135c654818d1b8217fc211846f0efe1e243c1878520e21be43b5878f0f520f941f184bd097e163c31d8571060a30640258da7045235a2182c4dd09b20e646da835909da14fa0c6cdd31b8e32a427c851509ba136426d84d7031a36ec2cd841707e61de43b887730df21da43b0878f07ca0f8c25e84bf0b1e18ec1828571170a30641cc8c5119a236d25c2c04b208d06366e98dc70f6a2e5c5c284fb1ba6137426d8cad065e36bc21f818d080532b66e98cad1832136426b87590f2212fc07f8780970b137426c84d7170a10fc6d7832f0eb21d5c3c8876b097a0f8c31d9214995b0e6459f4b978f6a374c6da8b9718320e8c7148b850ebe10fc64bc755065e36ba5cbcdb50f6a374c65484f90a2a2e5c6328c511742346a628cc0521fe164a5d0c233003e137426c803106b633bc3b24b979b6a13ec27c84dd09b2023c8dd84091b5e43fc1978c050eae346c3b0803106b51ed66e384310f030354632430589ba1364001801b06b630646da813d8732011e01c806080130fd4023813d001106361b18b968013374c28a8009070e3314011818d07f20c1470943f989b6135c21385ff0f020c7a182c5150046387470084fb237632042198233228906360118ddb0a560cbc3a983048013374c27c851509ba13646b687470ea61c54838832f07f20d4c1ad8003001200ac0188ba10f6a347c0d781c1031a33aa3dac5151c3a1e3427c8c510f6a34940d781c1031a33d2628cd2b035e07040c68cfa8f6b13ec27c91bb087e100c87f81b10f6a31425d0c4dd0a2a35b43a38753065e1e3427c84d909b632fc6568cb9192e10fc0d881af21fe0edc5d04d6d9a260c642168cc487f3374c6b88cad1bb60fe46b64d718a2a374c3c68d711b4a38bc6cb8cb90046387461483991c1932e69168cb91bee3f5418c4e0d89b2135c0118d131c3a1d347008791085a3832717c4d909ae32fc7098c2f1a2610b41cc874d0f22383625f80f700c92e1626d8b849b4b14543c684fb196637a40118e1d1bc646ec3da8c709ae314546e9878d003a38746bb8d97197238041fc8d709aef32fc70983f91aed365e21f8b3d89ee0cf209ec04707ea374c27d8515027a2cf41c4801d0f1a387418e87470ea641c41978e29197232b46598cbf188f121421f8402967b04f41fa8dd30a2a2ff459e841b1c3a37dc01086bd0e9a0c641bc837b188e40ec6594b3d87ea374c023813d17fa13ec27c851509ba13641d08cb90e2232cc1bd878d197e2cf4656832f18071d5c3a987610e8e0d6c001831c967b136c8dd843f188e10cc5c247bb887e2ed23c6c4db09ae109c2ff83190f031e04237474b883637f209ec04707ea374c09e874b06f60de428a80231c3a13e43c6806501ee0474706802308660c7c3a886dd1b491e3628a80231c3a13ec27c8c29184a33b4242801108111d2e28a8023063a2cf43a3858f0e2a41c43a585710cc21eec032878c8f77136426b84c717211e3660a822f23391d2e27c84dd09b20e841ca8c2506b600240158031181206bc0e0818d180504f628a8dd30046387427f84fd09f6137426a84d707120c743a58b3d0e8e1d442c7875320e21be419785fb1c52365c5f68de31b22375c33085710f1a122426287bb18e2023c8dd8017027a420c0398b9a8f7710cc3dd804b13d51e36597878d18e1365e1ca8d970cc215c26cbc4d91b2e12145a04e2989ba13649244e0d98e21c4463b4dfd98522fdc60f91bb185d369621982330149332e2ce821d03d11ed6119919c8f1b10cc2c9404787ea374c023459389b22d6a09ec427085a384c6fe8c691bd1011e28a8ccb00463874706874b167a332c68987470ea21be436e9071008e321c28a80231c3a381c0478bf31a261d1c83884ff09fa137426c84d5002e00ac1ad8df1008200f484140478ce6137426c8131027a19a43dd85930f6a1b4c03d85db036e011c0dd878d1a6a0d6c6d28d5b04f643346f84e0d870e383270ec41b1c3938361c4837b1c19387618f8fd51bed383627c8c3b1c4637c43888e069bef136426d859b07e5374e27b8dd3069a0d2c1a08e171bbe0cf421f8e0709b6166c26c841b07e61de436e80d5190e360401091be9ba713dc6e6834706a236bc6e0833d087e36ec26b80d508ea31946b4841f0c022f0a668c3590a92346a646c039002d310601a908287eb38bc9158cd11c3a323426c84db249a374c0108389070e0dec6208e291bee153c3888e0d010210741fa86bd0e9a491c18f524d99a249161bc832299a33344717d11d1ba5361e01980390dfd0cbe26e84db065d33466c38e1d191a00849228e2f0a320c743a886f906923342925c43f16b14926017835aa48f14647175245a23a48ac6e94e1da48a38741928dd2a48b38742928dd2a487023c00b52418a4a0e4483740638236018a3a5c4dd09ae1d2a70ece1d24570d347174e1d9c3a0e249158c409c3b334426d84d71a261d343c280d51b0e387423886051c5d1d2e689874b07c948ae1bc838706f638a481d8df6967b137426b922a8fc3105438145438b061f848bf400d848e05f400686ef09e2150a4acc95919be2d0c1e58b3ca47f171c2e58c52983b010c60e523d8bd2184a7bcc01300c13b1e7bc8233043a3b1a796c04f1e59)) (q (ReplayFast.packedGroup 6 0x145c26e84d909ae0d341be83190e8e1d343a487530ede1e443b487591bee0f8c2c783e51bda375c6f184bd0c763f1c66b43e5869a137426b83f50a2e0df418c87490ed20f8c2c7874d0f221d1c838800909b20d643c085410ece15b4697863b09790df61a68517085a10cc20d8ded190238041be875908e2376a1bec4dd09b2300a197c18d0b5a022c1bc83f50a2e137426c837d074617141f2834d08de164c19787570ea61d843a3831d000600741ad8c2488df0fd428b8379069a106c3b5843308b2137426b8329087e1d2c2c783e30ed21d2418e801d08dd1d2e1fa851706f20d3420d876b086600243a583f917ee37f40478509080a130c2b6474b87ea10cc004874b18e215b404784c308091dae61483f91bc50f9660c8db51c520f943b245c5811616b41be818d06f20fd42e28c191b6a38a43b1875f0d7a1d546fb8dbb0bf636bc3acc347065d17ee2fd8ca88b8b022c1be818d06f20fd428b84db09ae0d3418c87470ea61dbc1978df70b2617143dd8c288b8b0d3426d83f92496378a2c9cc1f07f2375a1bec18d0b5a022c1bc83f50a2e002426e84d909ae153c1ca837d0b8a0d3418c87470e9a1d243a987910ed20cbc1f1858f0b261d646ed459387ea0d3428b837906321d1c3b78df7072a1dac2c98e008ed70de41a684dd09ae0fd428b83190e921da41f1858f0e9a1e442a7800909b21d663c384bc8b8b0fd404585ad031a0df41ca854f06f2002460c8dc70eb217146d7475989ba136426b8347065e1d643ab87910ed61e222e2c5931b7637dc3bc83e58df20f94654459389b2136c21f833906c62eca1bec39506fa1ed2238d1bb0a06335a1bec42d08660354640418d8b5a022c1bc83f5031a0df41ca87a908e237042168e1288e3145c1a8878d0846371a1bec3790a2e136c26b877106a217fc3c68c191b6a38a43b1878508e106361bc851707420e641be83510f1a371c211818c86fb145c26e84d91b8237a4709834d085a164c18c90ff0e8e41c41ad87810056278c695418d8a2e0d443c6837d1b6a371c3bf878320e21e3c3c0818d0b8a346a3d4c5ad01160de41fa83950f5237041a68d768f53022c1ca854f0b5a0de41fa85170012137426c84d706a21e341be8dc70f061dac3c7878987c612f42c787878c7615b23b8cdc1185e37a41a683f88ecf137426c8c0515e643fc1db8b4e8b8b03dc83945ad80120c9225fc54f0a25022e04583f3801241ba045c77101160fca1fcc01d1c52423418e408b87ea145c00484d5097e0e241c3837b0b5a011c6f68bed0b8a14242a6854b0aa21ae46c8878701160fe46f184270866195c6f48c710d26110486c474b884e10cc20d878887f3022c2198c71023a134a045c5170f0e378c045876707f20c7c6f487470ea6101c197843f1bad022e1498d211a96022c1368b028b8b2fb428b84d50ade15cc355863b0c9e19846c8874b0b32165491a91391bc617146a5474b8ade16542b9856f0d562fb428b84d50d261d2c6f187879c3a1d9e0118cb28e971374189874b0ece17c445485128ecf137426d8b4c8e970c4c26d84d7076614cc22488e50a2516b626a8c2517ba30d42a7856f0ae61aac31d86610c9e30543b3874b0b5a1dde2ca86928b5b16642d585ad185230342e2c41b043237dc2e287770f791d9e3558bdd09aa136c26b85810d2614cc2f88767077200f46768c2908362ed23b3c4dd09b6135c5d1474b862243742898c09002605ec6768bfd181a30a401181b5234112fe00483f509ba135c3c384bf07c6163c2b785410a12153c3b3806521921d2a3b3c4d909ae2dac5c8474b8a2e1e3426e84d9184a0d643af90710eaa1d1c19790810e960c6225fc5170f1a137426c87670ed21d4c8388749065e0c7484083190006007420d835b097e011c237cc291bfa307c281846e897f12fc6f447898a12153c6f18dd71bd246ec638478787ea145c3c6800909ba136426b85730ae21504284854f0b1e0f8c3b387690ea641c43a4832f06b2420418c8dd71bd231c420d91bb1bc51e0626e84d9006215241b0476d8ade15cc2c186ab0c561a4c2f68c7487e70fd43b88ca907e637042ff84d70c2e2dd21f9c3f50eda36ec06a8c6507e61bbc3a9832f0bf636ba3b6c76d07e91dc600483f5069a0d1c1a8906f1b5e370465485fb1b761db6276841f0f0117ee66b843f0a06101c86c90d319ca3514632807d003e31541238d6889db37dc3bc86f907e61e021f2c51707c900262928008897f0354638446f99ae30ba1f9c01f184d0f9e35785e90c21063626c84d703190df626d84d71a19063621184be8073136426b84c516d900261fa8009031a0fcc6e984fb1b9a32a401c8c1906fe36d41f38d8d0bf61bbc37b87530db61e1c197837d1b5e37046238dbb1a061e021f3cdd3195200e460c83790a2a19842b883e50b1e137426b86f70eda0f9c0278a4e80730de401c86b91b1900e6654837909ba13640328061023a00ac01c803718ca36d468d801f0a921ecc843836087e7063400483f51ba60fcc6c684ed08de3062276c3f31b1a32a46e68dd309ae17ec37790711c5236d41ca8b4288df32a41d08a47036a357468d43f39952374c28a83f30cc2137426b83e50dde1bdc838876d07c6163c7148571072a36d21f9c79318310f9600d921f1ad10df626d84d70bfe11bc215841118ca31a46dd418d8012) (ReplayFast.packedGroup 6 0xe3c1f3833516da100422985ed1326144c1e985611721100626c84d709b6030c5e443e788a2113c0a9868907710e3e26b84d906b20c141fa8bd509b2135c26d8bc9177216dc5e985e921850da6182808b1c2e0d2c6e64359860a00241fa84dd09b2136c26b8bc917522db41b4833508920d640ac807313260f7c5e884d709b223a426d8bc90626135400b84010a262ee43148bd50b6e0f9c5e943598eaa136426b84db17920da42248b6d060a00241fa835917220f445e8838f17720c5c597906f1b8210ac632438f89b2135c5c88b6d09aa16bc1c78bb920de2f4c18b86af0ebd0d6626e84d909ae2ea43aa86ff060a022c00483f506b22ee21c7c4d909ae2ee426a85b708d62f545f786ab24690d661ac8e17071e109c6e6475589b2135c26d8bc906d211245b68305011619ec5dc84d909ae184470b846b17a50da626b84d916da13745d484db17920c4c182836907721a248b7436989ae136447484dd1752136c5e483050012054c91d845513261a242f683d30766144c1b28b90860b137426c84db09ae0c141b48bc917521d5421f83b30b0611c23aac759011600241fa83379c0e106c19b46bd87660ed4344815308ad13b60a6849a86d313b4182800909b6135c3b486bd06261dac1b48bcf11ee1d521b4c4ed060a1da435e876b0b060c4c00484d70ede1d9c261836907ca1d523b7c30509da1da435e876b0b061d64045800907ea136c26b843f16ce2f2c1e88b8f09860d623b5c4db09ae1bfc1d9814d087e26445e78b6707a634b45c746bd8ed213b4182800909ae1dac2e2830f0d7a1bfc317814d11ee18ac24d46bd89da0c143b484930116002426b876f16ee130c83786bd16851dbe18284ed0ed2124c26b876f07be1de4261899a8ef3160c4b9476f860a1a0c24d80ef01e613b42c187690ed6171418784d711de005a3b5c49309b6135c5e78b670c56130c24d8b8f029a0f4437f858317951da6276830509b6135c3b4876f08ee2d9c3b586ff029a126c3b8c6810cee184a3b7c3050ed20fd4004875909da16dc26b85c5061e1dbc3bc862e8edf0fd43ac85b709ae1dbc23a8b748edf1d6427683f50b6e1dc41ef876e8ef311d447947718b06135c23a8bd88edf135c23a89988ed30024045830509da135c1898769087e0ff41d9858318a61db645a881107be23ba3b5c58313220f7c5e5476989ae136c23b84071eea2bdc6ad8d81048e34123b3c3b3076a1a0c8ab449389261254341915c89db137426b84db17460fd43ac84ed176216dc23a8bae8ec703d488d44ed89ba135c045800907ea13b42618cdf17050ef626e84d71706234c46884d516a241bc1de83170d5615fc3afcbeb0d251d6626c84d71772137426b8b9b00120c143a584d70eb20ecc18788df0c5d1d662c184d70eaf2d745e083df130d1d561fe8c528e97136c26b8bb48d7b37c41bd8dcc8c5f0ecc37f843f066a0534237849a8bf7111434945c59f660eca237c62f0c66144a1f9c5830dfd0c16237830501160fd426b8e2307e637341c3842d17110fce23783f28b67147c20b863f045e45f2237c46f06c60c14045800907ea13b626e84d706b22e6a237c305011600241fa84d909ae0d645dc44439bbe0d046e643599c4610b419bc3251b990c1626c84db09ae0cdc1828bc909ba136c26b836317450c1619b84d909b60c141ac8b8c86d3136c26b8b8f16ce0f4c4c84305890a0c1419b800920de022c1fa84db1c0e377c6e6841b06822d62182c33709b6135c5c783370622137426d84d706d2122c1828ba316ce0eac221846f07a22f2a237c4db09ae239400484d508ee481c603444381162fca182c50106090da619b84d909b60d665b283d3131d0cde0458009066e0da419b808b08dd0cde1ac854f08860cdc020837707ea136426b8bb90866106c2d9843f09d916ce0a683b90b27160c26c84d708e32f442388b6c89db035463b44bd8d120eac22b444381160d6426c84d707ea2ee4219844288e30f7c4c9444381a6321a19bc35909ba136426b8ba9066e10fc22181590d1e0ee2221c359066e110c21f831107ea136426a84d702b600f44748bb908662db41a0924318d50cde1ac808b07ea0cdc1bec4d909ae2ee21acc3f501160df4242833706b20fd4004808b0a9e0df423883150622135426b8b8911be0e243b684d705de2f748dc819317c62f945888a8d04da2fa21acc3f50116153c1be847121520d641c48c3a88e3121426e84d706c60cdc5cd437d81160df4237c38f1b990f962d988b487c70f4c4c3437d811600241b4d06f1b990d6626e84d717050cde20d8e06865f25a44ac430586d60cda0c6c07d2385022e2d6808b07ea063419783a106fa371c18283471b5e0da41ac84ed19510da620b83598bf636ea182c08b065e0e842d6818d06fa371c1cc8db506f20fd426e84d907ca0da42a0850906b20c1464b875e86d316b4045818d065e0df41fa83a11b8e0f9420b8dbb086231940478379073236d400484dd09ae1d9c68d87810ebe1d543b4875907c636bc2c78305087e15b42d7840516d60da402e43e581160de42d6832f031a0df41cc83a100120fd41f28dc71b6a137426c84d70ece346c3c087630ebe1e443b4878887cb0e646da83790a2e137426c85410a1215441ac8d1b0ec61d7c35e87551bee1d646dd8daf237631945d08ca886fb0e641d0837907ea))) (q (q (ReplayFast.packedGroup 6 0x378c29b853907f110062d285090a46136426b84db179206942b943aba2b6431218bc0ef001204b42fc83ab0cb60c5a1e8c3d117950c5e26c84d709b62f2431588e511ce135418b852306c60dac5c7840113e612e46cf848b233e2c5414f8299089e2b2a245cd9f09b2135c26d8bc90c56169c20384910bae0a3458a8299089f349c59944018c56148c0758d170b4e44fc2898c53024e05140a391e307710eae32e8008862f38942d38492825b03bc00485b50cde136426a8137026219a426d84d71792239c4728c57062e27cc1d58acb013e100414986e5179e18ac91f85c70b96197c2278e25227e0dac5f0812c889f18ac91f85c70b96197c83a8e25029e0dac096c12d0d25100626d80ef09ae0c5c4f983ab1596027c62b84d91792002426a840117d2317c89f848b01a2113a245c4d909ae136c5e48af720a234fc0ef8b1508af03d431b828c889f17ac7ba80c10b52277407a876321120ebc0ad44018556113a1d5c4db01de135c18b89f318ae00242e68bcf09760eac20082b3089f2ccc220c16d060510060778c5709ae136c18b89f3001217345e784bb0756239c2e488e50b9e314c26c8bc90b6a19bc33486451b3e1f74269874306c61bfc0a28303132241dc59943ab89b6135c00485cd179e16d433781370cd20a4c32287db0dc629cc9118990862f135c07784db18ae13645e480090b6a19bc098866902d20eac5e7840124062ccc18b86430fba1d0c82a440181de135c26d800909b22f240b483ab06d217642d284d709b603bc62b800909aa13645e488e711ca05a41d5840106d217642d48f7515ee2b2c0d28aa9171e0dac09684411796160c914908912aa2f92220c4db09ae0f461e88b66880300242d38ada875703ac68b84c7227e1974093431789b6135c5e782b114e503ce1ca8ad481df03bc0ac80f3062e002426c84d509ae23ac474899317a617a45b683d307be2e445e8858324521a4c291854d0a260cd41fe839107650c5e26b84d901e62db407980ef0012148c0ac84d50012136426b899307be2f442c1922907a62e442fc85670ba103ce18b80ef02b2135400480f32452135c1d883e507660c44200844107560da42d6440181e603bc18b83b10bd21a040ac84d5001248a40a69201092d0fd65a1896107b22dca1f2c68108920e3a1d8c15902a6135434983b1061e0cd400484d70756148c23743b188ae123c1d943ab918a22d41e98810862f03bc0ac84d5001203cc914814d09ae0d8c69683b3061e0cd418b84750bd21a4c3198ad10a46144c1ac88b4862f0024182c5230ba103ce07781530d120ec422a84750d1203bc0a983b108ae0ffc004831300e605340798d2d089d03ce34480ef02a60ec422b80090b4e0c4c2c184d712e62d0c2c184d706d2314c47783d9102103be18b83f508860c1400484d509ae0f9421f844501de1bfc1b18b43118a41940798beb24520cda079c4d5069a381c5f984150d26122c71140ef860a0fd418b83e5087e002426b8583080203bc4b98b4281df1a0c1d5849b01de03cc249830f0986113e25f8016880311d418243e58012135c1da83b906c62d0c8328400862f110c00480c3062e0f941da83b9097a169c19b43e5862e0fd4227862b060a0c3c21f844507ca0eac24d803981e600e21f2c62b00121354349865b029e125a18bc00906f241941fa844f0c560c1426a84d707ca22d42c1831707722fac2fd44bf89fe14442e8444f86f20fd4004844f06d6148c2b9444f8dfe0da42c1892887eb0fd42c986fe87eb0c1400484d909ae2b441fa843f07fa2db2221c589066a0ee2200c3ab07fb110c1a683471b5d0fd600483f509ae136447480c3097a0ee419a833687eb0fd400485a70b52136426a84d7018612f491482f118022f9457c83fb848e2f9a1fac4d909ae0edc37f858316da136426b8bd10012169c2d485090b320f441fa834d15a235141fe808789b2136c6da8dbb1832021c1fd90671c510ff626c84db15e61b5c6da8dbb1a36021c1fd90670f010fd626c84db1be2356c703808707f61dcc3b087811c5234d48c28c3a860b0c1400484d909ae2b445b6835987ea10046e043378622148c25f43058012135426b83370dfe0ee4188836306d60cd41b4906f060a0d6428983fd1b8222d4200c3511b990ff626b831711690d6691485a708010c161dc83350dfe0dac1b183110012135426b835907fa144c18284018b46055422943fd89ae23121acc3110b4e231428943378012148c00483590b4e1a2481e85850b120cdc28943f5869a0d2c70b43698a4600221acc689089e0f9a19bc58309ae1db2182c46f0d261bfc2f6836b0a25022e2818507066a16b201cc0ef002d002626b84dd00120da45a8400986b20c14045800907ea19cc26a813109ae0cdc189840107fa0da445a8b5d18a616b4224833508de144c1b586ff029a056424c869312c218a45b983d9168600e46968b770b6e2dd43588b211a8e1a92314c4d509ae18a43578b770b6e2dd22d6cc5307660ee41b581532476144a200c4db09ae2d9c1b4c5ad06d10cde26d84d70802022c00483f5066e2ed2200c359060a0f9c2008689089f1a0c1d591a308a51006061830507ce0cd418783590012135c22986810bda0e3c37f836b06c6144c837836911690e3e0a683ad09350d66182800909ba136426d84d706b223ac5e48ba911d2) (ReplayFast.packedGroup 6 0x1adc03f80811a86476c6dc432183c2065c0028c63194e0bbc507821b23c107860008ca7180205cc17782f105e6079c5038841030e0c84910801b06d245cc5078d4303c21adc377921b208d0da6653832100364884600800105e60bbc0f38a07030e0bb4515884102e619fc178868d041605f437786b71ace091c1308d43146e476c11c86151b7228c423a83ed14650c86611800083cf3004002819315b2350a000c2ef05e2287c0028193032e00046a14005994e01148e992308003001417882ef143e07dc6c58ca718020c84105823b03ce37443898c550dfa00041accd85031d0c8617882ef194e2a74183c20f1acd001617882ef143e07dc6c583071a8600146b3430780fa0bbc17891db040208d46dc808118c50016653800505de0bc403f820f18c62a7411d8dd10a3e13bc66541f7994e06d48e98d188273289451e826114b904c660b8063032d044e67481132105001e663813103ee14840118131000e137c2718055208e1bdc3a78139063a0de41b889fe82730d0c1f841378b1e256a098c1371b9204c45d38dee826304c428d8054826330dc017801b000e05c482386f715863774183802702621afc01482e8826f30dc00d80070a42411c37b874f0272354409b8dee827304e471590e71c06107401341398866106c1b48c82826f0c841bc8e26800f0fc41ac81371b92008c003805505d200a41d58d31036e04e461b8b0f06f90eae174802900aa0d6409b8dc90046451c1becdef06f60e9c21c87010f810d6609b8dc903630d3402a413795a2001e71580071a6206d40db8da1186e04dc1058233043a320c3ae8d5682ef0dec8b88d12826f137c91c8def03ee1384271837b233a0d0419c8ddc800f38ac8a38def06b2001c61b802f0466007c098851f02e233fc8a38def06121adc680802907e1001e7158359046604c400391471bde0c2409b851f006e06c46ab83ab06fa05da1d5c233003e147c67f41b1806e08cc00f91471bde0c2409b851f02e209ec0d8854106fa13d467f437d867e01521b4d0bb1c050d660038c83004e170c61b40079c56147c6d081bb045e30dc8c281c11a02015419f83591afa18040038cf886b30d340fbc6d71b9104e60da88c28263020403f8130826f16742cd81319aae2e04701412d8d36098c3e7873d0cd61cea083c25f03be188434a85b9020e1f4c32141078e321cac8a94097896e05848b6408782c2025a004c087020e0da4004833b0a0604b40fb895a825b021c083812d09ae13745a8833b0a062e545cd84db17460d64222843f06d213645d4800909aa04c42e8862b077a130c349814f20e904c6043812d09ae13745a8835909b611d45d1412d86d20c92083c00915a2137426b808707fa2d42045c65d0ae5021e004852309ae022c043897307e9021e043810703ee0022045c08706fa04b4083867b0cee002426b916306c6069432a83b30dfe022c2e885d903ee112c0a681450d621d5c0988bdb16ee0f7c4cd413189ae021c1d58677001216d43378137026219a409c809d047208ec372828d12ad04e609c80d8875727544fd83df12190df609c812d010e19ec33b800906fa0d8c37f808b028a054c89f80d886fb0da426d84d7020e021c0048b8f07a207de35786ab0ba104e60968107010e19ec33b80090c1e04e48b183630caa0ecc0458d970ba104e600480870c1e041c09c86ab060904e600480870c1e041c09c865506d2174209cc12d010e00248b085230ca64762096c4d709b2136c5e4812d01922be2096c4d709b2021c09681390bf2041c0048261166a1ab4182413989b2135c5b6812d06fa1f2c3d88087001216d4339866f09b204c409c866909ae07dc58c8bd083ef1aac3598bd503ee2cd21bec0090b6a19c4334860b06a218220fbc6770f861f143e687190f5e1d0c32191ab05260acc14d8acd13ea2c5c825906903ba336457c412d810e136426b8bd30d5e11c2083c1070012169c043867909b2136c26b8bc92186135c08384d9010e002433881310c1e04b456881f6825b183c35586b3025a2cd20fbc4d909ae2f4c5b680090b4e2f4429c8dcd1c0e03545dc841d190d04b65ea8bd308b22ee42ea81f315f203bc13089f520b207dc3e68b170e860a6c59c4107810e19dc33d80090b4e022c1b185090ca6165c083408b87660e3c37f40878012135c043812d011616942d383ab0d7a0df41c786ff0b061d5a1d5c0090116169c09680870756030c25e43ab8b52135426b922905e230045f283fb15e1022e096808709ae0fe41f2808b11be0da4629862f06d60d8c28985f10762110a045c08709ae022c1d58b5c811704b41fc83e5010e135426b88df01150f961898311061e1712045cc53011616b4237851306d61bfc0ac83e50d250fe6043837c875700242938358862f13fc2b9412d810e1d2a083c5230ad503be1308a9a810f04b42fc80ef0012136426d84d717920c5c043810713e60c142d285a7195d041e26d84d7179e135425d8bf1020e160c9148304820f136c26b84d9179219bc09b8131179648445e785b506c6440c2498b150b4e0a9c2e883ab0a4e37ca043c0ef09b6135c18b8bcf09b22f2409685f9001216d4338866f026219a424e92010c8216642d285a70fb21f4c3e3872b080227cc269837906c60e6c1d0849b0ec6053458a9101054e445c0838d411796021c214841d0c0e)) (q (ReplayFast.packedGroup 6 0x31ec054818501f603f40808c2d064e38420c2c127064e048a07dc0fb001a0bbc17689b3136a0a5c62240fb80c631ec1168cbc81e7471c4e19151137902a60318c7b1c3608c407980fb015103ce34382930cfe03cc33140a980c631ec149800d05de051c0a782ed239230b2031ccbd000a0004054849d000a00040c282ef001a0bc48b98d53042a0a4c0a3814f0daa018c0948c44830b0bbc00682f122e6354c10a82930d0e19fc1768e1b01e63844331863f15562acc14b8a1c81530c34708400d841600346a991dd1bf603cc70881851b3602a463d8239197a386c2d9851f0f7e1be4031817e815332f40068d5323ba37ec0798e11083206146cd81010102082c00f80a90db21bd403191a4830b00346a991dd01e638446fd820b046e08d465e8e1b18f6147c20b8b8a81f7001436b800081e700141868000801b32f41de800d1b36018c600815505de05640a3814f05e209b450f82471ae9018e0da83bc801b32f46008147029e05540ac81e51aea091c11d800d00b3474c6948005000206dc36b8c2c801b1a3433f861505e2336c5144005862a00140068059185a065c11d83f480b30034002865d00b2082c8e24059801a474c6948cbd036e001432e80230a42061437b86c900b238441c68cf1235e31ec07b83e480b332f400691d31a5206dc2908023030a1bdc3a786c90dde41c40028059070634248ea83c70639016632e852301e6379a006c005197a06cc6a980230a42366c0068059077a08540dd81850dde102c835802d04da067c27990bf09e237ec6f381ed0b4e121403e8408801b32f40d98d531b3608540118c0102aa05640a3814f05e630b48c28d2904da06d40068d7480b3384465e81b31aa6085400280230a421a1c0a781bb071a06143f08cf10dee37ec63d86c9235a016424c91351a51001665e81b31aa6008c2908bef18020b8c70d821d0b3a018c1fd8d9b03760dc437786f520d6102c3d18735000a18ec2e083bd0b3a09b418b90cb033607b416082bf049a093c2a285470386021407d8aa2800b06ec0d98d53043a0fc400283bda3a634a2002c52100460dc437b874f07f2384437a87350d921bbc205906b037606cc6a9859d043a2fbc60082e3005a09b418b90cb033642fc0f6824d049e15142a381c31bce02140028395077a13421fdc1b31aa6386c10e80230a420bbc17691d31a5206dc0c286f70e9e0fe4708866107f610cc90c8c7a87f7386c0d98d53043a474c69481b707e10fe62168a6080c732f40d98d53043a008c2908315185a065c1fc8d9b151a018c7088de718b210b41c08ac687f30bcc8c28d290366354c2ce821d004614840da87b304da1bbc37a84f320d61e8c6fd90bf1bce153c91c8711077a482c70843f585de0bb48e743ed8cc247120d9c2ef05e20fb470d81b3041608cc8b98c7a836747746fd83ed1c360c540c982ef05e20bcc1fa91730406080463d8509002206cc6618d2887eb47746fd83ed1c36106c18a819303ca08d46cd81bb07e30e2438143eda3ba37ec18a81930a420bbc17885b5191216a463d8203244a107411b8c4f1b350f9617782ed0d210f46119821d18f645cc6a943bd883610b46fd84851c210ec60ef8fa28757138489d437da272082213ec27d04110dc628f8d2286d31a6c06f84ad19610d666248b4b19a5041e1508106864306ac01d90ea862f167413681e8860f17ac30c42db890e100a15ecfe31da909be2a7837483ef3fdc1a38ff083e30b6c5fd41e78a1a0c5a0f1c1e31cd60dec73641e387120dfc7e441e1a3ca0e8a098c4bf047d03e67638fb104363bea053c5210a363f42041c5190a3901fe20784271d2501b60bc81d280a707c412a4025a282048a002c2c100a60af431e81630fbd000665382f100020014012806d2442006c07c8c630106350c8f8823300fe2832041cc0105e2086c04180a7141903e6653806d0036488400280250002300417782f122e6350c04180a7060e2832053c17303c6077c0c38839138d020e17882f31406077c502406d800a009400082ef05da305c0c981972372350c68c826d239e362a002c0010d0e053c17882f303ee00146c58c17032e046c8dc81e71a3206444d78131151a371424c8a8f094a2a42012c20b0002329c5f58c0105c60bc417982ed014e350c0f08a051442009460b81972372027468c826d04de070c6c5823b023637444d0851f0b3a057c0bf81050dde1b7c20586c3010607aa012c20b194e006c0be86ef0e2a009400581e106b23002012c6ef0816329c00d922105da0bc40f08a21107a0bcc50280a71a86082c0008c0102e62fac17181eb0d6e2dc427586230b3e01b40128dd11ace474c68c826d01f2362c11d8c6281f31bd4393826f038a32443508675014203e437341e197ea029e1058001194e30040b982ef05e20bcc17691db032636e400d830b014e318c11a920f0472359c6c585990a1237440d6851f02fa346437786f50f4607841908db314110c8614d82610b81078617882ed14420a6405989a0814f0bc417791db1b72329c0c9820b0102486c05087c901fa479c6e8407f85e20bbc8ed8db90616329c600819300364884040817305e60bb40be86ef0dee1adc36d81871412486c05391df014203f48798a0a8003329c600817305de0bc4179800103c2318c0cb801f244200145038841030e0c84105817d0dde) (ReplayFast.packedGroup 6 0x1c2c3a082eb00d2058c0e48251027d0ec634d90771a721fb2189c4bf02f6210c42f869b0d861d5440e815f1a721cec3d783b1106e08f411f809d0b6a0c4c42980f5107e188406e86e5109d0ec625f884310be1b0c3aa881d1a721cec3d7817b208a1d2c2da8f75062620ec42983b101ea20fa3aac755107e12fc42f86c3108605ec33988370e960ec47ba883a876309741d8475582f605e428e46c3908605ec0bc86c305660a24074881c8e9714440bd84ff0416426a39ac17b1ee91b0e36188428bbf177c375472382f605e414582890d023a9238cc06d02f206441528f6a820f20dc42d8107107d12fe0bd8719047e016425f471983b21c8c38c88728e4714440bd84ff208a01642e947198fee0f84438414382f6095c12a867902860c0a389c82300961fea374c16d21a90a7e374829f107e0ad4411429f853a0a7c40e46e9906e219c151881e8d2305ec874406d8d221c4c374806d0796075c40a406d80da075c46a47138d22075c37488ee849f09c4126824f0fbd1c46257880a87f70fec6aa86a08e0711a47644701a43a0b5a37ec69b24251ba6348806d0dd21b5636a88108dd31a4403686e787c20f3446846db8966233236cc4b111351b561e488068d9305ec0bc8cf68d870a6c41f46bf8d7e207414c883e8d7f0a5c15788228d7b210c45382a511050da646e882d109e226c471804b06d11ab61e383df11a91a9602582bb06d11a8640680f50ff51a5614d907680db01d42c6806c8d23218c43083dd0fe919d62518abc8ce705ec3394313895a0c4a339c0b30479192e27f850d03b2349c2b6450582f63b0c10e8e9e81eb03d428242cb82f605e416590ec8c93192c33286488ce30b146ce41fb83f60a421b9c58d06e5156614682890ab22bca307c60d0c1e1a4a337cb7713aa12b45b6453f8a5a146c29f45fb8bce14d226dcab707ba24ba261ceb70faa130c26d45c3a17a22d22d9c4270822405a206c4230842103480d450f895612ec2598bd48a1705840af815d12a514160bd81790c6e0a4227ec15f02ba1ff2268c4b70c8d123e0bf815300e6490c06c43118d5e1842187c5e30b8505fe0bf85fb061e19cc40b430f8bf60f741ef88f082ff143c27e850b0a0a0c3c3f9885702fe0f2c426430f8b660c3c47c84d110350c3e188830f056219bc24788128cdf17ec1ee817f078e234a2d9c5b30cde17ec40b881302fe0f0c40445b38cde19c42b385b307a617ea2d9c5b3118d19be33785fa862317ec188866f8cde19ce1ed881286230c4440b86718b6623c2337c3df0bf519ae32d85728cd31abc30946578d521eda32ad189214119068388d088c7f1c8c378463d8d621abc0ed462f85ca037c56b46298bd6096a2d9c3dd0b65188e34c84e68c1701a437492228c130b145d546078d5a0b1c18145fb8b6622da2facfdb1ce117161fd87e31e09170e1f5843a8b831a641588f050fc645e22d9c80307960f84455817f117516b67c0821d1f41169e16491668b3f0a9c878459d83b215b22cdc2b121bd164e15983688ad705a4091855b82960362249c35120190c3e1878493116d0c3e187846108b622ba249c49311c1152e1638058861f116418788e711b6119c45845479ffe103c7fc45459e7e3e240db8e748627187c34d8644861f0c3c1898a868a83461c6a04537809632c2297c1510d25149e1718e848a3b03a4144436186820d34813400f801e1d941b044f5a0160d1c80f438d8a4226c21c2d02b071a40441c28e8489e73e9410e8fe8871b0e041c68e8e89df0dec8ce44dd8a5e240a26dcf0f083a40ba268c3cb07ae05fc460856711b1123e86f849d096e128c247431183b20c42261c45920810c4618888a3114205fc44c83cb0ffd04ee152813a862322841f087fe82ff0c3c188848a815305fc05444bd85a60162247c7ef091e203a25ccf631e5e084c79d449b80ba0e8a24cd02d203a106c81b44938626119c235845d11ea0794473448f81d645aa245c583076511c68c390a081cb3b8c774847b1dc902c607280b1024d11be1919016825f04bc121421982d2464a10bc217045e02a210bc2171d5e086474e4217842e08c4799444f8cae193c34944438182110612d85330bea0cf2200c65106550ff6841812487f70a6c8d343f98a6617a419e43f18b062e5207ccec701f10fb62a5854d0d250f961c3838b1d090f468829028864f148419343bd8452088480243838d5218621b8c4f923f90c9e0119095063d0c1e3588306862f3bec2118ef685c701fc748841b1d310b061c4801d06390afe1cc9208854330f411e423b80420c7211cc5190a5a1b020f6c52114f5079606185e908ea114a07cc0f91ea5070e31a829083670a840ef9175233245920cfc52d245d066e79689188333183423b41898086156c0d74185a46a10220bfc21d045e08cc76240a98152086c1168fac81533bb410a8ecc80c717ac88640598d621102006c4f90a121762002ccbd000a366c00691fb1c36018c05480051b36003417982ed00b2471450a80fb8ace076a054c0051b36003405483ed1c2102a670d80630a3e474c694800d180205cc17782f1093a02a402c8a1b141e20e450684a10332062450c817f22ee1bbc8978d528153003424e837923a634a4343814f05e6280c54581b7094230b454480470931018e00682ef05e20f42002c0050002051c0a7829300c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc38386210d36058c0b78705037a190c024851f226233ca1d8c5dd07961d2c42a888d02c61a6c31741c98dd6003c14981c9104a20d434d83b10e760b743d7882d01ea20bc2549178839317740e4859391ae0f1c45e41c98bba1bac35283c7001e0a4c3ab80f503921d041d885dd078e1bac44a41c982ba003c14986e30392210c44e804b095a41f20e4c1c90096164c459475785ba003a352c5dd001e0b7407a884b1056235c44b86a5119d1bae2ee857d0dd6076446a46eb878e076445c46e78ffa1a6c007829320aa1b5639d87af07f518be007829300da06444b690548bbb201c40883c3100115f637386d489b320fc07a8852820f217c083883a8393003c16e80f500da01a41758853103a217c425884309b2187c06f815d1a7215f434d862f0e7202dc37585dd0392096c41d47558d7a0492391cf49043e3ca238cc1651639170e0078293104e22542e18cb08a6314c48f1417f82fe490a35fc17f191900e60bf8038804b05fc01246bd82fe450234ac17f23f119ce0bf920681cf05fc073464b82fe4382322c17f18a5189e0bf91128b0f05fc2c3460b82fe43ea2bfc17f0afd177e0bf86268ba705fc82d401782fe005a289c17f0a2517161ca8df48b6705ec87488788b5f0b4442f452f869a0b0226bc5bd09621912268c871094621ba25fc14f0a5d07f634d85c482c305840fe438b8d361a52189c4230b65085e149821685b7146c90f41438a22050a14fcd0b001d07ee07681fa853b16bc16d427d812a09f2041c52101050a5e28d834880a70314029427182fe070403690f683fb1a647ab41c5895a3dea0a1c5ef03f902160368867032220da007c06d02860a740c881c502f2003c4088297118a3de40278e56801f003c1388567053e01b40a1829d032205e40e28271010a003c4028f7903b2395c3fe838b213e3e44263880c853f01b40a1829d032205e40e28f1b02f63dfc7b582710b1e0f7414b8f791cae01247c9851b0a5a14f47c287ad041e33ba14ec29710aa21241eb87f0852f09c42b3800e849f038c8ac414380da07040a1829f03b5050e0bd8179001e43b43fd814311190716127829d052e0a540e28836853b0a7c1278843053a0714434424f82f605e400790ed053e220c0e2824e853f0764138c085001e4604098424f90ce0aa441f41c58ce602120c3c015016904d644180dd104902160c3808502f605e400790ed053e1afc6938842810b061c42a881d02c205ec0bc800f21da20fc06e808500261fc402e8135097e07141898e64838b01b40e287f100d2135c175827109a220ec12786a703b2210a268c4d700da0bac0bd909110a2076442186a722461cd439c85df10b512fe009805d0fe220740078e510627013413cc5671091061e042817b02f2003c876806d032222343fd814307c2223a0a1c17b02f2003c87680e18ace0f5c443408581c202140ec81358fe221541f0885881c3021442a80e1010a05ec0bc800f21da01b4421881d0fe21afc06e8069224642c439c413180da07040ed40e1810a05ec0bc800f21da20fa042c17b02f2003c87680e1111a04c40428882826305ec0bc800f21da1fec1f081d9111d03860bd8179001e43b4009805d010a038441288310fda0f8441981311a4e0a7a098c00f02f2395c2b3804f105103860bd817905463dfc72b804b0ffa050c3fc81df0c961fda042c01300ba05ec0bc800f21da01b40e082f50d7e395c0ed8567010a012c0288804810b20c441483d70fd9003e036817b002605bc0bc84bf062604c42e984d10c161af40f3805d09fa1c8c3aa84790d360ec40c887190c421ce439d8f7f1e36395c385872b0f5e006c037912d04f2190c3f3882b026a02140708c5506c6071c0c38f8d0af2003a3aac823096e2232391c825096e227a35ec06d06261af40c881790ba6079c27f850d0ada182c24e8131097e14442ca87550eae227c25184e5113a3e3c07587228eaf1d540bc85d300da0c4c35e81911e3614347c9851b03ce13fc2b6817b1efe04c431087190c1612740b7869b04a21ce439d872b0e0e1ebc88a8279037e190c04280e1008a006c10e8c55209e060c0c391010dde1fac35b4755897e0c4c03686bd0322174c098860b0e961a6c12887390e1601bc46884b111991d2e44f87fd0796225a391d10106c60ecc0a284952376049a35ec4d10262182c44684b11115182e268860b111a1fec1ee88848c17174c098831300da13fc286817903221c6478d8f910ada079c1cd858f06f23e2c2908f930a5a0d3469b8d1289fb1af425b860a89a313f4098869b02f605e4144828b0c3a03a407a85d307621cec3d7864709a21af641784a31061134632384d10c1712b447444fd82f605e414480db01d21c8c07a85d302620c4c25f806d05d6004c44e8879104a136425687fd00ba13f4025860b1ca2093473245d382620c4c25f817b02f20ac415d86bd0a3a2092098c81902f61d544408735026201b418984bf02f2229c3a58893052e06443aa88810e6a3c6c0bd8f7f0a2213fc2e98875043a3e523aac06d062612fc0bc88a70e96224c14b819102f63dfc7b582471f091d2e25f88a702c601b4034831305d605ec009817901ea0a2439180e911da036c440805d106a1364157804b1ca23994123824d153e0bda372c8770e6a2242361c61d0c3e188485c4251a24641dc40841c98e72) (q (ReplayFast.packedGroup 6 0xa4c38787310263071c3369124820f003c149806d05d605ec0bc82731ece1cc409f824b1ef903e600788370b5e210a070c0e1020e01b40e080f903b5041e083880503b21ff434d800f0526204412884b502ce1b52083c1d90ffa012431d800f020e0114098880d01ea0d8c16e8187898a475a098c00f05261a6c128873b0f5e20440b384a307f5041e40887f103b21ff4007829300da1a6417d81670e761c1c3d781bf07f6064425186a081c3038407cc63b09fe14342ce40e181c218ec0378049001e03e408382dd01ea13f2083c00f020e03d416484d0820f041c45a84b11159041e24e851109fe143428381310d36041c1ee8856820f058c007829320aa1ce43958187020e0f74474418782c601b4034836323ae01141ee8705111904c636c889e81f3038402480f90262069430e8187001e0a4c0b18abc826304c40c3c89f07ba2252098c13111d20f74459413182c6003c1498d54820f01b408383dd222a223207cc0f910620f7441340f9801e18ec16e80f5052605ec0bc80f90cca1874361861f0522214c06d853681f3003c31d82dd01ea03e40258131113e227434c80df07ba170a098c3c1001e0a4c55e40f98a22005427f80130a1a141c42b83dd1089038631d81e680df01bc1c5817b01c2076407c81310b66098c874887e8263091412f84d881f305ec27f87350cd2185c1fc80d518fe31f419280f90686225412e887a81c301bc0ec851109fe143428380e10fe204c442483d710ad04c6037820b01c2003c28884ff0a1a141c2b382d90262215a083c3dd10a9038608380e1001e0b34105806f026223dc13a85bd11bd04c6083800f059a04c4364861d01ea05941ee800f05262254459867511790386036820b00de003c16c818703221fec070888c830f082c0378187038a0e2c0e485671ef107260bd81791ca6398410e8e3e830f1acc0c341c580de07640e2810700de0e2c105800f0526072414f82d90d02187407a8311113e23dc4748163157a12a446f43118716003c14981650622227445386990946191c3ed879d09ce116430888a50e32226a188c165001e0a4c17b873b0f5e1a9c18888ed09ae2372188c165001e0a4c17b873b0f5e1d043ce86a700de0e2c282864721be116418888fd0fa2238a282c49f0946238a0e4c5670392215402788c48393003c166806d07ae212444381910af10716083806f0716003c149806d02f605e43f881d90ffa04c416685670cc21fec40888050322428c38885ac8263082c3fe800f10320b6407a8811101a059c09841878cee1aac14f413189461b9a083c20b001e01bc0ec82e105ae1434009804901ea05e40bd921d029a160c2b381c880df003c098806f05a60712037c00f020e01bc1c5801300ba0714163857b030e20fc38985051c8515ee0bd81791f52151441d81df107d071627f850d0ad9061e2bc820b00da05ec0c8883b03be061c7d48f27037b08cc7614107848a01bc083838b00da14440bd84ff0a1a141c0bc873510ba15e412b825503221a040a582910dc901be083851102f613fc286850702f201bc1228f7504ae095447d868102960a44372857b10b901be083838b00da05ec0bc81c50afa01bc42c81bd10f915f6036851102f613fc286850702f221fc42e81bd83be06442c982291e2d01be007806d0382076c18081bd071605ec27f857d0c2e184c06a83f9064a03e463f834300dd15f61c5817b0c2e035463e457b837a0e2c007829300da064485785930e1a08a43eb44d990fe097445241c580da07040ed81bd001e13fc286856d058e223c1f0888c820f06f4007806d02f605e4083826304be16cc180857d09b216e4114821304563c5c74e8191038a1a442bd8e410096208226cc10704be0e2c348887d04be136429c887a8b2705ec0bc8f83041e3c922bec17b21d220ea26cc17b1f76083c7b241c5801e004c84b4107820e16ec2be884e820f0e2c2be81bd00da07040bd8fa91e7e086c0ed820b02f6041c874800f0526216441d881d0d3a077c0ae883f09b20714163885e820f17e40bd90e9020d15f61c5800f02f6004c0bc857d1f523cfc2a2821b00ba046c76e457d80da0e2c00781c103b615e40c8830109fe004c28685b90a0a15ec02e8e430e260b1c2b6457b801e182416988928a0b0e2c2bc800f02f6004c0db821d0466398c84b85048af305ec0bc8f7d16aa3c620dec1bd1029041e00782d3058a041a1e0c16502ba20c21d8c5e90c310e2e105800f0a22297a13ac00f0526144427f850d0a0e204442b81d911ee227c14f869b0dfa18745d241c986ea1bfa0dec1bd10220f6c40041bd87be01be1f088b480931774024857d00de07643a5416f9d9a083c76e40498bba15f4024806f8d5a22e2024c06f0bba01242b382f50416003c16c829f01ea1874007829302de234446b88cd0d4e448c89384d682df058c0078293079623dc47488df09523552037c5dd00de22fc1e588c480df0f041eb88d080931774024886d079621c2024c6eb0bba003c02482cb05aa01bc41588971112212c06e804b11a21b6c626406f8bba0f1c0b788850e9617741e5816300dd05be00a8013108901be007829300da18bc0c8866500de1c34396912501ba20c2024c6eb0bba003c0e482c90b260ec444485dd1096225c3f4806d032201a41c587390e16071c2bc857b001e0a4c39582750e76) (ReplayFast.packedGroup 6 0x138c1df8b9a820b01ac26f810513d227aa082c4df14b102ee25281a4814727b41e489e080d7138c0e380a303ce01ac0998ac880d701ac05180bb1bf2041c0e440bb893a05440a4815d024a02e627182be814701ac0e4849d02a205240ae812521ce028c20c842f1bca0e4c6de40a3893a05440a4815d024a04fc03581c7026a0a4c1cc865d15b632d42d481bf030e2b22035c0a300d602e40e384e30176057c09940bb814601ac05c835309be138c0bc831a814701ac05c81c9038e137c5648bb908f6028c0af81048173072420c8c4b03cd028e035835321ce05e2035c4df09c6028c03584a9199d01ae0e480a3084a10640e3849d02a205240ae8125008a04fc05d806b02862b4c11380b882870a4c0ab84e10d16137c16682d315fe2cd45998ab1044e086c850872f0ef60c3c5708259212635ca035c29309be138c0a1816300d62ea45d88ac5059a089c10d8b0d08e20bda037c56717a101ae035813502ce2b4c2b3806e82cf058c11382f720661d020a1c42508321384345899b12622644166894718ce443449e40bb8146137c271849f199d02e60a181e68147137c25380a30392071c09f84e308fa11fc05c80bb02ce0b4c0e2416789c62ca41e589508287439c6b940bb817604ce56083cb125d02ee149822704361d1439c872b214202ec1e5898d059a251205dcb9f059a2c2a05cc293130e2b245e2822704360b341698b11165a09dc0b1918705ed028e0e4801f02e20c240e38135093a05440a4815d024a016c099813f01ee138426a84df09c6092c4c38ac917362ee45da822708f60d5c23f8143165a059c05d80b91b96028a0a1c4e1176a137c5dc82c5162206cc5788143162635ca125c63b037d07260ae8056838f057409f81c7046e439c16a820b01ee015402b82e90392092c28d80a08497055c345825909be327465d8ca10832091c57a8aef09462bc2124c01f19f1071e52d81c683cf057402b8431083210bc70786c71ba9077e2328bb48393138426f807d080a29d20e3c14902ba055c06c415d827e046c88e849d02b9059e172806b0dfa058c54f41338266071c2548167026a138c48f8a6515060f342b38a7e838f059c26f8a7682cf04cc24f813502ce137c2718a630792159c53c41678266127c25884df14f904ce26f8a6b038e29c409f829305a628fc2708a6905aa285c53686a7059a28c431281670266289c0ab868b04b2077432a41c7894629b209fc13f093a05240a8812721760274094867d037e071c6cc81e7039229b40ef8bc483cf19f426f8a7717aa0adc1588acd19c62cd20e4c13509c612a45d8899b078e0e7c6de842d0de6383a0e3c13f02a212740df81c7029204a409384df09c607245dc847b057e29b433e8d9303bf0a941588b110c122cb20e4c1bf038e027409a84df09c612a420b841512f20e7c3798dd4838f138426f8bcf17aa0fac5e241bf89c606fc24f84a3038b2e7c1e5898c837f137c27181bf07961c5a0dfc985096226520d2c4df09c6341c5cc413f82a2127409a8149024e04a42b3839f09c625ec09f41338bc609740ef813305f1061e6c98d4d0236086c6394179996a11ec65d415f89c2137c85d8b8122f60d620aec14902a2049437d809d004d04fe342867d013a009c3798cd50df504d6271832e821308746504107846632d2082ce0f046632ea07dc46921c9036e344867b0b12161406d861481f344a44e240f58bc610ea071c5970eed03862af85650a25037e2b085690ce5036e2e785c90a2502de1048205046e3672042d0850ec501be1e68dfe809301bc007829300da038402488190fee0b4416582d50ffa1fec3f687f102be037404287310e823f7c8924085809201bc3fb800f01c2206416a87ed05961fec06e82d10ffa057c149817b0dc6021402480e11032003c03787f70fe20b543f68051100a0b4403681c101f50216082809d23650126070806f009201b4175800f02f6004c0bc806901b620dc43a80df10d20b1c169808510ce207c02e80dd02ba012c0d28e53181204fc72a80b70492095443240df81be1a9c43840df85ea20dc007829320ee1d0439c86e30e56037c40f82d7009603d44378b9310e1037e41b806d001e0b34433911510de1c2443883d710d5036e03780e100da01a4024800f0526004c06f82d105960b5402e80e301f2041c40e88230322042483b87390e161cac0e391150cda20bc89280db1a5a20a402787048213003c16a86a71061041e06f8107001e0b4403681c103b6144427f850d0a0e215c1eb8278820f01bc070800f01be0b4416582d50026017407c8107026a04243a04135801e0a4c891888c821301b403486d30bb5041e025806f01c2003c06f82d105960b54009805d01f2038c03680690e0903e6071806d00d20bac0bd817901f204d44128883009606440d28c091ca6393c09f824d016e095443c40e382c6057441240df81c2003c06f816302ba229c167883481bf038400780e3112603d416482c3106a217c03680690bb623b441a80df10be012c00782930d9e1b8408484ab06d1038e070885f00da01a4024800f0322041c06e80e3106a23b416788a7030e1b34368870b0e7e071c3338d78830f01b4034807b008a013c4658363030d041e036819100d20694004806d05d605ec09f80b7020e0954440410782f2041c124824d1ed106960368191001e))) (q (q (ReplayFast.packedGroup 6 0x95a286c54d0c7100fe01f8daa8a0b112401744ff884a3c4227ec1ef05b911ce23984b7094627da276c68d02aa11521f7c3ef02b5138e32e852302e215b2270c6371b9d137e6878ecb1ea90dc629183710ad91366003833d0bda182a26bc13521a5135614882dc89a30d9c37f42d585aa159c03244018872100419d420d841a0eb401344cd9d2e180474c40ef8bc203ba255c55d0d56158c32884a7850200ba10fcf3f1e4e087c74f447f885e06fa23ec1bf086642da238c3ab0be2144a16bc2d7166d119625185c083f3174c0fc446192a2262c130893a83ff07fc14886350a25107620e84331d25015e02b90d2889f38e471e841b1c75113673785ff1ce510ee8c790ac885310cc218901c884b10a42158425204510e6003833a850317cc2f785128347070403682f303460a042e9802687fb155c017417382d205ca15fc17f057d0fee140803f13c50fbe140802687db194432c802e87d716c431c43d195ba097c59243c5807601da1c9c393078a40243019002878b18043029004878705a409141f7975a07da1e0c6730c250efe028804f1209034e06680d3004d0e4e7e28fc30bfe3efa1c5c17102ba15ca0b0c90f1292265c0b0899c86fb00dc2ac81aa86d700d402e4309861239f21b4cb2b0786253a1acc14d028a049a18dc359063627121acc2b1055e27621abc0932112132a19fc5230cd50cc60b48774865b3f141198ece82bf01742e9815e8643194c083431f920a0aec4b3431b85762c9a18cc5190d810c4628c8d3705810c3e06780d7004d0c2e1158f488613180473f42fb827e018217ccd490c2e148c33942f78d7a009a175c2ef03ea04fc00b42e98ba64272172c93912ca09844a642d784be2b82152cbdf23490a7e14f82a485a70b8449b8240859700e424b42bfa3b609020bed1e902f90a7e4c1829f14910a9648d891e853f0f2c5274279964209845744277808200f405c4275925a24c2139c93907962b9212cc9411299095612a8bb1078e266a12ac3dd1301094652a8a6707862a0a126c4b70946274a125c0f101da005a10cc6150bca0812106c44d2299017e06580d100bd079e020837483930bc406080268133367404c40a981521c8c75041c786d618cc27683ba80bf012409f862700bd07162058720821f03242034105820a043c01341bf837e0714785842d1de5071620a84171df506fe7838f108367160c37f83b7201d06c601f8026834b18841538096832b05ac07482c50245061e2918adb001a168c2d280e30ad9001e003853081c7001c0714185800e183a0bcc00707a105ce00383fc82e3001c1f64167800e06120afc00704310576003844e82b7001c1904157800e0df20a8c0071881044e00381128293001c9194143800e31b2073c00701cd04fe0039104826b001c91a4107800e48a2082c00719d102e600390828127001c30d4089800e44e2035c0072325015e003809280ab001c044402f800e1a4a013c15b000f04d40138135005e02e40038bf9185603546184007826a01ac00384df00ae04742668379026a015c0178055069a041406a919d026a00bc083840f198102e60178105027e02e40ca8054817300bc05c851900a902e6649802f00aa0d340a483190e8e1d4c05c8142827f04d403586ec826b04d4017802100d6001c26f813f00aa146421c82c1063e0de41bd911f0866132c05c865b1bf10526017837b00d6001c26f84e30b8a32d209fc7470ea604fc09a806b000e137c27182e90b8a050e65a85bf065904fe01781b109c6137c03580070b8a04140178c590dee1d3c29082c103da4674219911f06f633346fc4135836200be0358007061a2b0c6d8802f068e0152084c6410ddd00be655806b000e04241d08c1b0dda006402a833f005e37540828b8719f1042609a802f027e042460d413f80d6001c02286ed013a0cc2084c06b000e0e8408486b9048504d602a802f1baa2e1c082802f0cfa1a2c3098934817711845db402f95a200bc60d806b199a001a017cad1005e009c00c8134805f00bc01680ba826b439c5688dbd01022b0c6d882e9005235ac02a817306161adc377829719550426035800709be2dfa083ccbb21763122082c105020e36240848d3b041601ac0038ca10466316c013808d239a3042083c105021234ec105806b000e055c345825b20a2041c32f813e82130414084821519410426084810504363282084c13500ae01ac00383ef020a04246c441359aca0416082810700d6001c09a865f0416015c1138211193a04fe2d48ada826b04d4669822b189104d61138229191d0416345815704b604d4082806b000e02741058027027e08a462190a51ac104fe04e802700d6001c5ff90a5193904d6035800720a20fbc3be8c9d041a3292099c6dd0ec9041e083813318b608846304133844e08b46b24107994231241118ca4820b084c1078cd281f3006c8d840bb9b6e451c68e40a39222242c251890c80df03e44ec406b80d604d426f80a3020a02ec08381330a1e12cc037413389be27d41e189d2820f127c25484ab13fa159c4fd40bb817612ac26f84e313ca12cc5d441058146137c2718105095612cc5d483c516d90416051806b01760f241e289d48177137c27189e7093e2792051c06b026a138c08289f10ace02ec05189ea817701ac08289f1026a159c05d806b020a27c409a85671782) (ReplayFast.packedGroup 6 0x114e5cc8985079a2eea159d0c30d1a114a135c03d186501be0378499056609ac153806e852b0a544df465592e6410c5a245af877201cc137457da1f237d222ec46b08ba2f32282c3350af9100e20190d30b5e389214ec29d0c1d121e49583e11571109e59784870a0a0c4a207c427081e382a28fc5b123210a160138285092102a610180a8882b020c28f851b2049103620684150ca90c4e09a90d884af095c18946559e9a3d4a24cc667164d10367b18f5b1e9d095e2068499085a095a24cc40d0caa4082229c0c308a619e4396431389320c4c811840f206112a64fe84a913e91cb6340868908e1077e0ef845e882b10b420a8f5c8e471a04344868d08e10d2e000834b0009079e2a781e68aa7154c10241df8176077a145c95d07c22d7212bc4172029026604c91da83df07bc12b868105151c867eb90191e12106c77c471785860162227c9eb0096261a13cc27916e91076227841d1e3a3a2a131c92707ba098a389c9d50796273a388c6030c0a3a6a387cb2d15e209845e1426384c624d4558826115491c36013833b05af01cc00b426385ae09741318afa891b153c246470795c62c6c1308b4685030a048864705944e29bc1308a3e8e0312cc17e46f387a21bca0d8c03b03611bce37989348df700048ce835e87a70f3c1e9891e8de72a841308aac87df403c1f7465f80b6174a09fc13f00b918d627081890ec50efe0cd90c886370c6c31a419b877e066a079c0f30cbd1bb619e84888dbb2d5c4b383cb16ed199622b84ca8c47059431145578aae1b72156c2ad0cc91bae01e837484b3096459046e7807a009a33ac3210c9a001c33a46e5826a100a371d0051fea106c7fe46dd847e483412146db9f9a385479c426984d218fc0c140518db6014402789088db7276c025896a877b0474032422f877a08ba359c16d0d660c0a36cc3ed21a9069e0d381d284b70a0412d46d581920ce2369d17f0b751b3e2c6807503a517de01780070bed1b3608791da8d930244104444d889a39d2363c63315b512b625689928af317a46a443bd877a3d0c1128f5e865b0cb479a422f9e723efc1178fe88923024410344898c8a0eca15cc50f096215e2156c2ad164e0ae44e24425884a0c5a204c409091212441d1459d9d0206dc7cb4341868e0d042ce46338a1218ca156c2ad05562762253c4a7067912361ca848c8d873aa446446c18a361a7e2968bd6882310447414217884e10447f940a9842e02a233fc67f1d0e040471c467f820603f477b44a7a16a001a0ffc6530c9a129a08bc0ed03fd045608b8115004d17f600b8091812217f223ec0e10833160429a41bf88fa06fc21884188beb1a3433f861287033f6c2fa869f070239b235bc52302e219342b643fd87fa0dba2bdd1210b52154e04a80910af6080a1fec55307f91ab61a08efc8d4b0aec1578ab28d43196c1b84149a1c60522349c69303111a7e7ed8e6a8d0b008c342469d8d520f0231ac6351475129e17884a68d27463c83644fd848613f4120468b896612c44ec4021803a0082342c01b003e38e232ac415205d0ace1598afc8c6713ec2b64161921e05841538948891f19141dc4311869a0c42215c145091d05460198150804b003c01240e782d2039a154c2a90c6510a62158428816f16a405b45858b6219520e3c585038d0316062910e81f71a7c07d467d8046465a070c04901c119d62b1855d0092144a2bac1690ae9092629682488cdf3f341bd8fd88cdb15fc29a422d845a08bc76e44ff8c82290a212c42109fd0c5e3368425062d19b680e902108623bd227fc42709fd136e26d8ac888ff090413e82428787003c31383c28833106423f901a87a30f4412e8aec8bfb025401341df83be2f0a078c01101e217f2335c0c322de1a340a441f583ea0a221f2c3e51d2a0e2480e466785322c2223ed0b708fa43bc0df40bb88ce11b405d4665936e2ab41598abe8c1728ec52982631425177e5298a3b04c2288a1c1c5e907050eae2b186ab0c16177c1d5447188e200ba31cca1d0c72284232fca3915bd18ce31989a3148904b6156812c870b0e1452e8a3d134e28bc1c9465584fe080a323c487099518463088647149e11ac540464788ce11a4529464193560acc54246398566267a31aca5505662692319c2ad055626b2317c0af002d186e38082e0897f1af425f4615a33e101c2704611949629bc2368a6c8c1f001c19e45f387222b522f8c00f02531af409445ed807212522f0ce4b03723c822eec1bb036a39722e7cfbf1e7206ec73745c99cee3d040db8f8a8b8b0aa44da82b1137116ce8e985b28b87358c68881b5193d17067c88e7b036e3d120f8c1f1032d16ee8d485bb1cb606d472445bb837206ec78f45b98a460d822d9cca3182606dc68a45af802230ca2d6c4b713a113d634c87e489273a340db8f9a81d70a0c16e80eb2165095e0f7825686c3041c2e84345868a0d8427a434586960d142494149829248ec2894021804238ca2cecf99036e3a222c9c34b211515f62f885348af70bbc01344d582361354170424d8cde093488489d88af3127c4fc4559804608e226ac23509a912fe12582dc856f13dc28185d0854713e419240558ba6005c02a80d881e70a8c0794287850e12fa151c2af05760a8c58041ad835a140419d42a985520ad415b89ca8aaf16c411f45378ca215342b945318502)) (q (ReplayFast.packedGroup 6 0x61c16b82c903e902f606680e902d20484092805b017a256a090c12105921324177895b0092157c2b281870541048609081d712b504860b480cd01d2048c02d8076819b03a417780ad01a609c4066847501d20bbc06980ad04e2012416b812101661474031851e819b03340b481b122fd048608d811f23ae00f40c4861506ee0a8c0f040bd83ae01da02bc5e50bce1a0417784750092038434a84d3099605a419e80571b3a11d42f380490d2a179407084cb05de1a042698169067a015c27084070d5e182418685eb0332163c24e84590bf20a4c090811f0366067405e8b3121be2f120d9c0830e420af420e8eb50d8614b429d801b0f5a1be414b8c6f05b606dc76040578aa21a4c3d38056833b29c453680bd123a0f7452540bd893a116414580bd130e262435786090b36254205ec49d051613bc074847508b2162c5da8bc115e207642f180bd165a1a6c158816320ee1cf43bd871b223210f407a8b9b06520fa40ce8ac904ba094c0ee81b3023e160c024809b077106ce074849d051a187455e419d82d202cc1649195033a033c175419d81d20ab4144837d033a0e5c0d9458b893a0a2c1ee84ef88b225745ae8b5f0c461e843a186fd03b22c7a145c28b09ab0f7c1ed898682f7006c0db91d4808705ec89a80430bf9114e1168934873b092c86740718a26161c03842fb82a60bea1bfc33b06890d264ae8b3f07ae2d72196c5af1be90b560a2815301b100fe16a84d4803f3eec00f834d0d89007e01f8f331f763ea400d8e67003e3b340118fb11abe035402f8fb70c2e0e7430284531f7100fe01f8e671e663eec28d813d1f6a1b5c7d884ef06f6489c35b403f9e663eec7b6852d0a36357c196853d0f5a1be463781b703763e0c7d68551007e1e9c7d4834901723b32196c58f1f521c7c1968fb50a9e0dfc7d88525072215ba1bfcf6d1f7614b4799851b05820e2470a87470e9206dc38a86bb1f06162c0c4825f15250cb67d48f330e3e089c76690451abe0dfc88e8fb11c2a06dc7c1855106591c7e7dd8f330a361e7c37b874f05821b1688e8fb08d6f3ccc6af8fa9208a0a5c6df86b71d9911ee0568d8288a713945ba4115844e083c110820b09f613e408a871f0e5e41146af8ecd065b00fc3d380b8822b082c27d81b70d8a1cb47768c8b1c7a14940648793027a02144bb9085040608140df8f111e063c2c91b8d8308f6159408a82c5065a114a362d0451abe3b343628e668e5f13ec3968eed04f60324101472d811a13ec06482048e3f3e0c76080c91b510106020830e8d8b36fc35bd097006602e20c1c52d0eb61d4c36286f90f4a063c0c1825f0a7d1a96238860e8d3f25ac1ee8b888ccb012491b87548c87111430745ed803647ac6d64535897a076a293c91314360f74509404d809a295a03fc07f0a4d0e162dd83848923434c12b42a98196039a0d2c2a9072502de22c85b50a9a1a1c341861d0d0201240378491061e08f48298407016e00440eb80770a6a0eb42f6849d21be2c9c57e81a5138912465bb8b210d3601bc32187dd0e86448c83b8960840f12446ec8206893312644d446138bd211d430c45418aba158c12d44a98c2617942f380e0893326941ee88fe85fb2dcc17e8b2288bf06bc30d445d82ba0e8a010c68500410e362a08d3883cf3cec1c68fce83bf0ecc1dc815303cd02ee0ef845f01761172208c4a91e6d043e80786fe8133043c04c43ab94a224641f08a4e85c7053404d42ab834e0eaa03fc07f05563a2a157c2af16760aec4e442d98c4e0362156c4630cc90aae1718410852b0ab486b849905b20aac14a426b84d6078a2fbc64d0ca617da320cb1f15ce09845b046399e62090a2f0c7b920f51716064806308ed0b6689b89c485530aa416c863889fb13f417045c18d0219dc35b45a18c0a4342157c64105620abc500409b82a6026c16b411980ca046417d4403880615f216cc6a50b8902a616c80a88a23020c28841fd9246245c48f81fd1229155672c8f408a231b0c390869f1d69141630285a089b33f0c7de8e691ede14b418842a18ce619a2118c2a10485089638f8231044a08847b1448f807a123a254cdeb1e2910968c5822c822f11642124015802a045a0d3c5890a0901c603881a683a315540e843858c2e0e120fcc51103f110de33c84d882bf01240af42eb82f60baa106c68d04190ae621b82b909510c2e7c581b71ced040e18585e10b81040607f8103020238d20bec01b02f903fe7678fc101fe39a228fc08d0a3d1b9e8248fd28a3f36a428f82008d5b0edc0ed404d809a24722eec55120fe44aa196c07503b507b673581ed1c8507460e8900e84df073c0ed41e783ce1b9c137430b8bba1702118cf450452401a116c22d04471ab4111830b1d41088e11282231d5d08b6196822d1e7e08c474f47238cf21c8a38fd04d1f811ab6113822104523bb2347cfed1fca17fc7f54655872624d214cc71f1202252c14c891082b3056434786fe8c8b1bfc1da85890679121e32a84871575145e16b86450dfd0f564b983d4882b0d343564083882a020c7a985171ea1199e16b83b88cab195449983dd159d19561ef83db1261134600b82d709a1151e29991428227044c0914085810a080a193c001064e0d7a1ecd085037d0f5632a903f07b20f544b04217842e151a213c135084d015e02b8aae89332a9c5568299136d) (ReplayFast.packedGroup 6 0x140c28084f70b2e038c2a182f9054219d4052805d074612742ec862f03b2026c0ee8237014e133c24c84590a0213dc2c483b30dfe054c283825b029a0cd46ce80b703fa0f745208a83071a28d2053c58902b20ecc19a86ff00e6043c0018597076e150c29980e30a0213dc0a9850704b60a8417c8675014a01741d185030bb218bc0a681d9013608dc2678d9d016e01bc7a3834d0b91026e087858907660cd40ac86ff029a01cc001850109ee141c15085970cea029402e83a30a06176414e862f013502960ac8589021e0ecc2cb850709ee140415086750ae5000e08785890dfe01cc0a683b30a6605641db84f7023e038c001837902dd000e2c483b3022a03dc08785f90dfe01cc0a683350a6605641db85290a0e140c28084f7074a163c2cb80e30a8605bc2b3812f0742015c313801705420d64253807d15b608dc23c820b000613a405280a70a3614847bb90131f5e3e64648803106ba1d8439240a589d6029428c8f2b1e6e104413381c503d5000e08480a50a761e943d587ad20e21d3c39480031e6e10441334003869a0c6411d800306b63a9a052cf611ea23c8c7ac8ead1a1210bc09980a4821302840c18ef91d7e3c040848c58830714ec3d287ad20e21be43cf8c5900060d6c778416f80c214dc1e1412f8b120ecc19a8597022a1bfc039814d0a66056428084f707860fb42b983a3098a015c253411f8a0213dc29a856c80df0a644ab83dd00dd043e2c483b3076e056437f81450a66140427b810f0ada1b640ed410f89ee0c9427b85010a06141c2c483b70766056429983350dfe0514039810f02a604bc2b380e30b2e047c02e862702dd047e2c483b3076e056419a86ff029a05140a98073021e076427b85010a06141c299825b025e0e8c0c180bb023d060e2c483b3066a11da08fc5d103060f0c08f80d88307133c84482dd084a155c3698526825f41bc030856f0ae607640ae83ed025e024c23b80bb0be20e120b7c47701b104be0ff85f6823318bc121410f8b1214040c4810e822b13dc192404f848204bc8ed4029a23a3bec014804f0352163c08a8eaf03463c4a027d2451df63c4c757851b062a013c77f834d02320e2471e411986f23abc0118f130b1e322c1c38f1102de1bc435d853d0a520cf4061811882df1e7c35c822c809f3abc77d80231e26146c2c783430a56453c18c87a50f561eb41bc87150e9e1be433e8c6f0f3e082c0ec8eb91dba08b426e820f048a097400f894d210a013c0c181be80530f5408a819d005205bc781419d9d5e04541bc8d130e921aec3a38753062a3c4c28d83a107323c0c0ce8eb91dfe14fc8ce820b1dba067c107825f1e1e007c067844107b22b9a08ac34d1e2500a67578e3d00360de478983531d723b740148eff223a3bec1d185591c2a46742c781b7045a3b0433085511f8e15b408a833c8053146c01441a9a23a3bea0b7ceaf1e26447477d834d06f246740b78e148347156475c416f9d5e0e6471e81b703763b0477690cd04f605ba0cec5bf1d71060e35c8e3c805300a40c185be832b083c00f417380920aaa093c61f094613d2090c275078e0f74562411d829a0514092411b8aca19b4070411388e63d2a069c4b7095901ae03586e71fd901ae0358fe108363f3a035d049082e3f2a01fd1bd008a00fc36b8192807f01ac2fa82ef05e200fc1fa80cd81aa10948fa403fa37201ac343814f05da00fc11f406b80d60354002406b88b22b4400082f120a2011403580cd06f2034c193842105e20bb48db85df077a35ea069c2f120a22b44066837923720bb48db80650166046c37985c2819b01141af80012372385437d820b019a0bc417691b707a2170a066d1b9029e0bb408d861a80d711641a5405782d201ac02b80d92296185c8638153019a034c02485d303520be2069c06b02d2015c06c914b0c2e431c0a980cd01a615ac0ca81a303b5034e024865f1ab9033607491ed019901ae02b8049055201ac2f5863d0c3101ae0748057015a02f403580b30c2e431c86080f080d70bbc07480ad017a01ac01b803b02e502f6024801680d702cc056805701d2047c02c806300d6076c08e811f016602b407482ef02d209c4089406b8d5e431c14690510431015e05e804900ae02b407482ef01a60b5c1974057817a11d407482ef02d204840ce812700ae118c26586370ec618d41b68373231e0614106866907a9015e090806b231e18f405e812702d2048403581b3099611d40ce81c70386018c02b41c3809213ec2d483c080af0bbc05e812702d2048403581b3099618dc8c78475033a1d8c34991ed0ce2154c1d7802f00ae076a0d9c0e9059a131c89e8123242e0662035c127017a11d4177806b09961aa4316860e80d7048423a8169017a067402486370ec60e3c1b685d300d5049e0b48475017a04840ce80e9024a169c0938665058a0b340d981c3067a018c8e041c382d2199423a80490d7e19141d9848b04dd06ce8cf81b3038630740cc41c399fa070c34190a7076506ce8cf8049067a13dc2808503214e145a0cec0e9080e118c0ce8665080a434c31b84e1220e140c19e8692833b101c32384cb090a0a441db8199067a1404807864483330ecc0e883b482430cbc05ec0bd01d20bbc18740cd8af60a4205ec0bd00ea18f406680bd00ea18240ed40cd817a0124357807501d20bbc2b384a90a86)))) (q (q (q (ReplayFast.packedGroup 6 0x1b42c3421d839a35ba0ffd0db04e9002600482e6834718b4610402b80560eac1ee83df14fd04964be816904ce049208bcfed1e7608747d3402d822e0c5c0d1802d1e1907f61a481e98d3e0f3c1f1419d9c3e0b82080c5950ac601242a786510386065c0e286610a9e04042d5857d0772053483a86ea820301242a785630ca219840ff81c504fa075c0ec81c301160404201819d077205340a2907503fa07a4332824108bd09f633981c30112151c203827d092e0402045c52301150a261448b7713aa12ec5ae42898d1616b45b1411b80920a2408d85c70aba0006326800082370a2429180490236352417c85e50bce17a42a7855f0dda0cba08dc2890a461abc306815f0ae60a4402482890c1a03841cc811b00060a5623a833885230a2430685a501c50a2e158812285131dc407185e50bce038430b828580c200d60198035030d001e29186530ac2001c2894171a0f205c44dd42778cb605c41824041807a010213ac35904a509b6300872084cf0534129425f8c0244cc16d425b8092032c053425982d201240a9807305b1094e02480a6849f030c053421f844605fa0e8c02f0c56074210dcb9d178506f610f81bd0052086c00f41bd843a06f2119c54504663aec0db8e34848b000c19e848a8477061c24683f2836719741064001800206ca11bc0010d9105ce00081728447000413b4041800201020d8c0010361088600082fa84330004352420f8002190a103c001040d077e00081de841b00042dc41ff800212aa0fec001062507d6000842683e300043724133800204ca0f5c0010e1907a600084d68123000404841e1800217020e8c00107f9071e00084e2838b00041f641c3800211c20ccc00106c1065e000860e83270004200418780020c3a0c2c001087105f6000833082f300041c541778002061a003c001000d038e00080e282e300040c24167800205e20afc00102e10576000816682b700040ae41578002056a0aac00102ad050e0008142826b000409a41078002041a0a7c0010ae9051e00087748173000405c408980020222017c001005d009e000802682532574525804b13a1048e091836904b1048e12c83dd165503e615c8d4f0a1e27bc5df402d885e00b2072c22900510336528804b13ad02de4ae8b5f16062d6c1278a9480ab00040d88054814f00040b482f680a3000402a404d93162f1c1f08bc2804b05a4012403fa31e06240cc402d885a00a2015c3ab1c32248200dc01b06f20c8c76f802b027a00b2015c01b06f20c8c76f83891c6d006e88e803f1dbe3a840158e3700363bac2c780a704723aca01fcecf00023b7c750802b1c6e006c775851b001e029c18e8e15233a1d1c0db82230e2a3af429185c10aa2378408485130ca614a4759800701563b8412f84dc80573a8409e8ee3007e0e840308d5d00563af42a486d71dbe029c19783a502ed00fe09e8ee31dd63a8428d803f073e3b7c0538023063a1d1c83880371d7a47cc68480e5074a0e9c770833b067214a421f8ecf0a0a3b9a01bd205006e060c0af403f80c2019401a9148805b0dec771401d800204a2005c051009a1262002c6010051000688e800b0002065c01f8c388003002c00e8c851afe00140e18d59000233241078c590dee1d3c90d82c101aa0d2a00ec00b000a3324000815505de051c17982ed022a35fc6998227005a06dc1c48cf102fa388407b908e8017002c00e80450016327c002800102aa051c17981151a2247bc0db893e801730042968001016e065c01f81c706be002c1148c3e8017300429680010326071c1af819700461e7c01f86ef187e302c38a8247001502ae28c9154800b474c00280011afe327c2e1802318de1bdc3a781d1003b065c01f8c0e800b486c000801d1b4634cc66481b50046411c377840b019a064c6d18cc9044200048ee8e05000a02ac6424005a3ba0bc406a800520a2483c2078e2d19b6166407c40cd844234cc6008d5918f2091c13684f103d10076000801d02460bbc1788193038e065c11f80cc8247300429680b783d646f200ec00105de051c0a782f10d1a0bb42fa91b7038e0354022801d016e048c0e291dd236a082c32b806f03c1071606a85f9029e0bb411e81c5069a0a520f5c58f062107866518c5d015636520e2cc01194634f4637863f192102de02281c5016d074628c852e838f07c401f8196838b06ec2d941c385de0bc411a91728367148c17c857f030906be0e986cf172906a6689831d0a323cf2040c0810bc1068e18b8429022e10bc81b418fa19a062422b843a80173154005818e820b00fc08241098cba0422038c00f0739004e0098070833f1a4414041598d0e056202fc03f00bd054601f815080430c54010419d80e647da0c1c5510f4d058631d816082df1a3421b414989da05220acc5b1050904fe01f813e82671aac33a412f95722ad41e5892a825306c40d7411f801e05a4094410186ea123c1b740ffa40a3fea07ec10101fe39c407e8ed8822b15448e983ee8213474c19085a9039a177205bc5b306be06e464a40a5816e15541a680a4816f02dc72c81b503760d3472f40b79e8e0d3418540a59c9a3c8c0dc8f46813714942f9400389ee0c9400185890dfe01cc1d9853302b2140427b809b0149029e76f834d1dd5029602e856f08ba15b204dc10f0006162437f8073076614cc0ac83b70a0e) (ReplayFast.packedGroup 6 0x6c401e86d5040e035407b80b301ce012402f862704b6032c0b481b1015a0b5c01e86d519c202ec00485d516fa3a647cf8f5f036e182a01ec03d0baa05745be86f31cea3fbc7ee8f3f0a8a146c2f6911d04110576131800902ba07fc236821a83ff2e6c1e3898682bb11ac2338baf078e2662073c0ad016605a402480d50196189c12d80e7036200f416b913d16d607fc0ae82110176059c0044211a186115459785030675057606586790d021a240c2815d08a202ec00486f3040f44741a241ffa21a43a42f7820680f7460402485690ac2159c09281ff0322197c05386510cb209bc0e1869d08ed006e73f801b1cf10086273905f00f5006601080188153082c054420986f209aa0b7c68102dd07360a2822083830b8416e827f048106d6109822b1d39007e014801f042206f2089c2950bf5028e051824d07be044a0d4c65b0c66078413b41a1809200040208c330b0605ce0b984768337041c19b410183360cbc24e83d50b060684315915f020207f425984af01be09d2080c6ab0202198a0d0c1a107ba0f5c5a484b1167d06860d084b5079e259a0d0c975096225aa0cdc19b079e0f744b7849f12d5066e0cd8b41093e2cfa0cdc3d70942257a040c41f010106563608e508323016c174847b0179062e2f384188313096c05a41818092000429a417b874600c42674003875a000c19e41318d5e12a200cc6851c8e006475141178e161cac09840238046045a0bad09700920ba402e416d87aa122c197414b845a090c24340ff84860e4c30b845281e70d94244403b81a2032c09f401b841639f4722834f1cee006c211830d1cf5006e73485b508b2185c1848b6106a239f2007c01b02da003c01d80cb00be04fa01dc03b00b205b405fc2d50282051c05d403b80761acc0b6800f0036017c06c865f07a9017e02f805b0c4d006e05f80ff003603cc2b540ff81fe0a8c35986e9233503fe0b6800f014a0d142a887a703aa01540c480c30c8a0ce201dc01b02da0c0c33d86b30dd2003c0ea803b017e1b4c2dd80110ae237847e384d10a4a0dfa05fc6b3005500ee02e8d8712b5006e0ea817b007600240ba816d060619dc33c86b30dd20bd47a1910d20063dcc0a580d9003602fc113829704921bd41c9872704ca091c7d585a9041203fc7e3833c8297003c065813f1cf2066c0a581570362092c146862f20c5052e73c8f431f1e16ec0a583f682f700ec0b683030cf21acc00790c3018603640bf81b102a216ec1d5403b82ea05b418186790d660164374817b2186030c22a80d90886023c01d91db1376411411f865482f7016405d41758d661ba40ba86b3075505d60ba831f07c2275415d8b7682eb2dec15d89d68297293c1f08a5081ff1acc0a9816d060619ec0ea8677029603fa01dc16d060619dc00780d9049602e400b803b051d03fe14781890776256a079c6b3001e032c053825912b502ae0608976808f057c3d381b113c6073414380268063198437483950ace00c201bc0090b260d447e840318d5a256a011c195097100267f38f710a5a011c8e58fcd0062422c00484351e721b6c0118d130ab246740558751079a082c2fc86f9006e39bc2e7818106663e1c2798c9b1bc209ec33080fe806f472c7e680312116344c3a39071027a00dc7ec8d091f0d011e2c791cb1f9a00c47f3908b042a3ce2004c00923963f32004c03100123ce2018c31506f219bc1c480471cdd0026011908b1fce06a43a3875120e21be40798e6f027a3f640bd8f8723e6342423c82350b1e16441e480090382076c6378971036a06441d08fbf128e3f9416282c701450026845802303521d1c8388d0907523f9c2a491f300621d2435d871520d605d40d081b50c4a3dc429f852d233a00240c54235a1163f9c10ac5591ee105ee07980371cdd03ce845802303521d4437c86cb1fce146418a8435008a05ec7c385511ee215646d6919d0b1e173c6f08c9b177a1984279827b01fd01ae035819508190256149809501da08f407941bb846a36a207ec38101f906561148194834b0abc27f4183845a090c0d28934826f09fc16e4105809213dc280828081d33b6c0748ebb223a3b4474f802304fa0d346898e150e8e06dc8388e35027a3b4c68483a5069a3ac409b823881d344747688e9f0aa209f40c18ecf1db60d348ce8e15041608b410a81bb1d8638d4902907301d204120c1ceb11d3e4474768827d03060fec14c8d130e921aec3a687911c2a46740118edb047214fc2c78291030e3b5a14cc34d1db50a462fc820b0bfe00a4350833306e23b64767863b0842139415a84c084fb0dec1c48ed3027a38d207ec0fd04e904c606e81910261000634a855d0ac6140c000869c82b719cc0ad4275920e27341ee89de828305042ad4267a12e36fc01980b8843b101c0649084839f05b48a541ab81ca3aac1158f6281a7090416481548147028c0698995094a266a0b3c2630de5039611380e4825f1af40b34121824204ba0a1c21d028600440d5809083971c4c48241ab839606aa082c1690f4e07242bd40df8c9a194c06f802f01c6148c830865d001e196c0b4864b2306099c0e7865f020a07fa133c65d0cb6047a06fc0df0cb6197432540df8b46148c2eb806d8b96193432e800f00da157433980e280db1aa4326806d0cba003c01780df0cb6047c02f81fe80db171c2e585350382)) (q (ReplayFast.packedGroup 6 0x75c0718037048611fc0e081871bb2034a01bc0030676002c0008b9502260ada016c0eb02a900a60148003001603542ca859703ae0cec19c86d5005e140c22380d7005a007c090402d840a37640ac4029800205da001c00b0b0600040248597005e15340148b3d067a091400185730a060104880850d002e03b40c340298052012401682d707e500b600580290092010400b40298016069c064843f0b06165c017868103b2035400080490b1e01f40088475041a4474041803704760eb4171808901c20a1426984cb06ae006407b8085015200b405987210d863ad4050852d04be00a2016c103005900de00585830b2e447423a8001041a00440d380c9087e076406a80490b1e06fc0598037030e053c04a836b097e136201bc00b0b0600bc2a680d5000201240a683ad05c6125404483eb01c209fc14280b4805f083c017402d83c6058a000c02d0b06002c024800102e500b6005856706461aac0248285000203540c9816f030a2e5436a833903b2193c32681d1087e02d40df80b28037361c030400b801601242ca859700362cf401b85670abe0be4038833d0672140c1228367072a066405d802d023208bc26d4071809200dc2af82f90ace006c04d833d021e0ce201bc32300362cf419c85970b2a0cf412281970a0614cc195813d218e05e4099802d01760f940b1401b83ae002c2bc80c900e213dc2b185650a4a148c19d81350a8607642c78025006e060c00d816680e3002c064857903ae165c2ca80490126032c068803d003a04fc038855f05660c940af407183b2163c83780708127002c064857903ae07642c7832501fe024c09a8071814a00de26c8037004a0c6c0388a2c826b012403281cd049d029609a80a50e0e0b941eb82788127165402485510a8606b465b8723012504d62ef83d3027103fe2ca85970ace002c0ec8579064a03240cc823101fe211c0b3803681d70a2c14f400b87e203ac88e800a81d701240b781c4801703ac2cb8049026a064c005808b84b2093a005c597026a03ac04580c90af20fc40ec806505c2082c0d984d304ae002c0b8413581d6022c02485650abe0aca075c59703b2065c19c833d0ca2431c122800309ee140c195813d072a0d8c85a8283015a02e42e881c081171124075808b09ee0c9422480e30b2e03ac045858103b20cac6a48049026a05fc0a8815f843e07d41d1413580920b5412781b3038103ae1f881c481171124225804907e20cec2cb81d901c604d40af80e10a26022c075842b04a602e40e04171816600dc0f6415584aa1b72073c905129a259c073895e82070afc15e40fd8d86039415e4099806a017203ac1e10a4605c2037c24304820b0c8ed40558196034406a81db12b6012403a80550d9d006e30b8049015e003c06580d1027e055411f801b03de367412584cf01f2009c08182d70c220024800903704a21c142db81a4803701bc88e80990726006c07e835514dd055611f807103120124057800f0196076c2ca854102a9062600781890c7a003c35a86770cf2038a0c4c6ab03b5023e0dd82d50aa500b62488257011e00b20c0c98917820f745af415b9c8a065473e401d8aa20072097ca3b14aa3554526411f938a27646aa89d2823709cc574406d897a01b4354811b12b60f5426481a32319046e2b38049065e160c0ad812f0236047a0adc32f0b0601242b1855d02b5058e0f48b3e82af11d41c1414587ce02ea097c5630aba19cc0e240c780da05da059c70f08c20f74320409d89f214242a78488810306240ab918f02d60d140b1847702ae160c0248667018e069c1a281810c62137c09783b901aa027400c807d01660514245833703be068464c808308f20ffc0408433086202848ff846e8313055c8c7816b068a160c024866702c6060431884df025e01f406a80b30916014c04e86af0316066c0d08c99010610cc05080f709a6067433f81f68303055c2c1848b00920604357818b033604c20c0c157068a11dc0d380c701c1058e1a2863109be04bc0ab918f02d6160c024866700fa0354059803f013a058c152415792b6075c1a281810092033c06b815704960f140c3418189be027414f81638682058a0b5c05303b504be097834482c7124c1a6859c80a718c40ec84df013a0d141ea897b005600fc052830100a6121c097c22701aa02ca029cce709be0bd404e8049068a082c16882c31f8e03540598019002e014c097868920f2071c28a8c99057e09a4136818c825f02cc1058ce709be01241d9819b072a020c15f81bf031902761a280d50166027409781db02bb463c4ad412f868a027406a803500ba01240b5897b09be05742438ce3059e19ec0a58667035202c204ec34501aa02cc08d809c81671054097409d89be05741a281d903ae18c401a805d050a027407b804908ee171406780d702ce005c05986bd03f201f42458365034e028428a851282bb089c318412f9dde0d1c77c412b85a6090a07ec2170dc502d609580fc811b023401e80b4824b1aa42e6923c82230bfc0ed401f837a007c11481b481cf34e43c584828167012409740ad807a0492012c03d0049017e0b18960807b035401e800f015a044401e81d9009202e416b895a807b02b401e80b304e2062201ec03d0166035430b8181001a012417c86c6807b03dc05980e701aa012402f862704b602b416b80cb02d2) (ReplayFast.packedGroup 6 0x1164020805b083a1b0c1348539000a00ac024804b014100ee00084d5030100be0a6800103b6007406a8243059e0c041618293006a18cc88e8063037e171431c8dd900be442c02e911d0a1a00bc040401d819e035c00e800103b600d431980d5223a018c1bc803f045a007c6e1821d01fa17141018585058a0264021803b01f206ac0f382331e75010e03183951c110106390843f00a500fe0008486806b018c018911d0002035c01a80df0cba026437483a303b600fc367895a807f197403185610002001c3d38043031d00d606a8063006200d403d8098806b018c2b08569007e035c06a8031223a00041d180ad008202f44ad814b0cb21944036809100be00d423b406d800246cc034c01f090d019e22687110999019634785a12072180c81a406380020f52030c00100e9017e1d780730935017605b8a4a809300040b0899c800b001407440078092001a02dc0490205016602480f280af0124125405180920462022c049043100fe024869c80770124165403980920b5a01bc04903d500d602481c280670124028402d809210aa012c0490071005e0248336801701242e9400783c204240034003800606045b9802d002e2c8c0058b7b00da275c380845b02ae2da2005c02d16e6005c591905d0e761ebc3a087370f3a256c1ea896303020124258862308b2116c5b4808b13ae002c0128abb0b7a192200bcb7312c60594001818100b200cc01a803705262da44eb84b300762dec31180170f2e2c1c370871715760334086403b96e6060401b89d70966000c01a8b6912c600b42a58d27160e294403180cd15762bac718871d21f900b65b98003030200b402b803d00da2c1c5bd84b1006e2c8c14d895b21be116422d8259028205f45b440378302000c0368b7b0962015c583862112c6059402c920300660a4c3998aba805b2dcc4b18165000606044eb802d006a2da401b8abb1a4e1c5c5bd8017160d00de0c089d7013e00cc0018059052606044eb84b312c605940ea8a51019a2a6408580690dbe1b8408b8797160e3b242a58b7a806b1ac4309403380061ac40c0845908b60ec45b4402d96e606044eb84b312c605940018b230d4e0f544ad800b21be415422c845b0e822da439b80c3004a2aec12e862915d50096024800303ca10ac1f4812501b62dec82b848116dd002e4e08b22800706045bc800313ae002c5918b7308d243d4015400b83022de400189d716e603ec3cd86d112c607545288a9900d2176a001cb790302258c5b9816508d20f2c5a98003001646040168b7b19ba2baa005cb7303020bf4258849f02022dec3848b6e8007002c5bd9181005a000a005c18116f22dcc23489630962002c149871921be188459182c5160d002e0c08b7312c605945bc87030f361b44016800b001e033c0128253008a4442016c169007a03042e280d8805313840bd402184f6426413d8142803700f401d401781ba188415384bb0d32116c2738087012e1e643ca879700961dec39586e11a82167c0ee841f1eea03d4511400385ca000c13c83e1000245a2005c003007a05a413c800b015a009424e829321be116405f400b84f20b94024800b0036094a005c04504f205a4001869b05ca012437980670066002c00b849d01620a4c855401b8cbe0f5c383400b85ca0594024804507ae1c1c0c884590041000e00180011645000e17283e1164100060008029000600d4004804900160be44bf802d0236006c2b28280800300d4014801b0ace1594001804900160be42cb85950002122c1dc803f06c60e441cc839502a6052410681f104ae2d8c5ae8a4b16b625740b284a3024e3e740dc8e94806b006c2b280030092002c17c85970b2a000433580ba805b09840ec81228053000400d80810aca0c9200dc0030092002c17c859500020cbc0b68029003649040404029877210ac0a2401b8002165419783b90036000c0248029029a09640e6842b077e41d41448e9480530cbc00d80010b2a0ee40b6800b00060cfc242924104b207341df807f03f9002e00080490abe027419740038002002c0148399091600d402e81d7000500a6000911d0102002c22c802903b202b42b38001093a0e54262848b199e0a7c0aa8123005a119430f805f157900a601b8001223a02040058567005212741ca848b03960a7c0aa82bb03b2048c2858abd0c3a038a014c595001600dc00081d900521abc098810708f900a688e800b07460d4c01b80010102157c2b3856508b20124014853100b60d8c08281cb02aa048c4bf80e103e6142c096812080b70004040831b049a039c03080e3026e39ea014c5670002020418d83a306a60de402d824d01ce01847388e871c9639ec014919c80c30c6c03c811f009604ba02dc567000202041b181cb02360a7c0aa812312fe142c077812d04c2363c4b0804b03d900de005855f0aca0124391867308ed006e0008583065a122a005c05b00920004197809d006e002c8e8816d06560cdc2c183b900e60c8c2c7803d0036006408e8ced03fa0af436180e50a21016e0248001065e00dc00591d102da0cac19b8583077201cc1918065077e01242c780d503b2005c00c831b033a08b40ad4037800206840b640298416159c1e882e1018e04c2005c00106460202001c04900b601dc06780a68003000c19d800b000214cc2818b9501aa1b54014859703b2))) (q (q (ReplayFast.packedGroup 4 0x1b3c0ed400b85aa073c060825309f9001e000895b000e0014328865900c615842b4918f0b1a0112003c0050cba018c2b080310ad2000408881db0026349c303819f223a001c008836704020e8c00d806c800f00040ed8d27090e00ac88e80050222018c01886070026000c32e829302ea002c01983a301b202341d6802d06c601ac0b580b6800b018c0008005001a076c00986cf231e001c02a814a801b000c0074005800a000c16a8001001a148c83c8de10006074c00c400d800a00040a54005807a0004006801d0006185c00d8063223a0e8c111895b06c6028c0288004803b000c0318001072a004c1db8019801e076a009c00112b5003600086331f8e000c291856d001a02bc00781db002602f2002c22500ca24d2001c03500c2035c067803500023f1c00181d5000a0cf419d844508ea1b3c35a8046800b00040ae400381aa00040ed801d0486090416180050d9a000a002c00103b6007406a82430586090401a863301ae171411b40038002076c00e80d504860b0c01a802f093a00140018019005615dc01b83e10d46259c09d8942806f15dc5bb8b050d2e04ea00cca9707c22492002c14d0002076c01a8fc701ae033c88e80530b8a0cf419d803700e601f401d80d5223a00040ed801d04860b3c04c80190586082c17a8083006a) (ReplayFast.packedGroup 3 0x5405e40098012003c000895b223a001c001800d0986095c065803d01a202bc2678039004a009a004c001000e000c00786170c6600140088009002e090416a800b01660bfc0488638802f001413380010006003c30b802b007a0604026806702520f6c22740118002000c0078617005600140088267007a0134033812908da113a008c001001a001c001800f0c2e001416a81410176051c543817d05fe044409581ae801b003c000895b223a001c31980050006018c016801100160032008c267015e102405c400f8002256c0038fc70c6600140318523177a005c02c83b703b60c040e383f913750036000806f009e)) (q (ReplayFast.packedGroup 2 0x400180071f8e18cc17082df00160ccc18082ff00ca24d401180210156370c13f808f004e07ec01c895a801b001400480010006001c7e3863305c20b7c005833305fe018c1cd83a1072a004c1db8057001a023c243801f01960454014400d818a00e40e4400b85fe000430b90c7060e148c20980f1011e) (ReplayFast.packedGroup 1 0x48001000e18cc0018005007a05a406c80ab02ee01a2002c00b001a0014004800705be018c009910301f1002e00680050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26911 : (runProg 6 (evenMask 217) (s26911,get4 s26911 0) p26911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h68 h76 h84 h86 h88 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4010 u72 72) u100 100),Z7723,(R u1 Z3 1)⟩,⟨Z1282,Z5192,Z1282,Z1282⟩,⟨Z2125,(R Z6038 u83 83),Z2125,Z2125⟩,⟨Z3086,Z6659,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R (R Z5413 u86 86) u112 112),Z1481,Z1481⟩,⟨Z2318,Z6155,Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z6992,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4756 u72 72),Z690,Z690⟩,⟨(R u88 Z1647 88),Z5662,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2530 113),(R Z6280 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,(R Z7149 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z887 u20 20),(R Z4882 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1929,Z5790,Z1929,Z1929⟩,⟨(R u127 Z2837 127),(R (R Z6483 u92 92) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3726,Z7419,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,Z7762,(R u1 Z44 1)⟩,⟨Z1299,(R Z5341 u86 86),Z1299,Z1299⟩,⟨Z2147,Z6068,Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R Z6690 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4540 u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1507,(R Z5511 u100 100),Z1507,Z1507⟩,⟨Z2350,(R (R Z6188 u82 82) u92 92),Z2350,Z2350⟩,⟨(R u63 Z3271 63),(R Z7042 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z717,(R (R Z4796 u72 72) u86 86),Z717,Z717⟩,⟨Z1737,(R (R Z5713 u100 100) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2551 49),Z6319,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3581,(R Z7198 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z1049,(R Z5075 u86 86),Z1049,Z1049⟩,⟨(R u118 Z1970 118),Z5823,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2932 49),Z6520,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7485,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4267 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5369 u86 86) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2218,Z6099,Z2218,Z2218⟩,⟨(R Z3198 u54 54),(R Z6904 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4592,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1525,(R Z5559 u106 106),Z1525,Z1525⟩,⟨Z2374,(R Z6216 u82 82),Z2374,Z2374⟩,⟨Z3326,Z7081,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4838 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1819 40),(R Z5756 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2700,Z6408,Z2700,Z2700⟩,⟨Z3618,(R Z7238 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1129,(R Z5134 u112 112),Z1129,Z1129⟩,⟨(R u40 Z2034 40),(R (R Z5847 u106 106) u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2987,Z6551,Z2987,Z2987⟩,⟨Z3854,(R Z7639 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R Z4330 u100 100),(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨Z1401,(R Z5391 u86 86),Z1401,Z1401⟩,⟨Z2247,Z6128,Z2247,Z2247⟩,⟨(R u118 Z3223 118),Z6945,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4660 u106 106) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1552 u86 86),(R Z5604 u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6252 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z7119,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4864 u72 72) u100 100) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R (R Z5772 u100 100) u106 106),Z1897,Z1897⟩,⟨(R u118 Z2787 118),Z6448,(R u118 Z2787 118),(R u118 Z2787 118)⟩,⟨Z3665,(R (R Z7287 u82 82) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z1238,(R Z5165 u106 106),Z1238,Z1238⟩,⟨(R u40 Z2050 40),Z5883,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3025 63),(R Z6592 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3881,(R Z7674 u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4020 u72 72),(R Z7731 u116 116),(R u1 Z8 1)⟩,⟨Z1287,(R Z5316 u86 86),Z1287,Z1287⟩,⟨(R Z2134 u106 106),Z6043,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,(R Z6664 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z5426,Z1494,Z1494⟩,⟨Z2328,(R Z6160 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R Z6998 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R (R Z4761 u72 72) u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5671 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6290 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3531,(R Z7160 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z935,(R (R Z4886 u72 72) u106 106),Z935,Z935⟩,⟨(R u40 Z1937 40),(R (R Z5798 u106 106) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2849 127),(R Z6492 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3732,(R Z7433 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R Z7795 u116 116),(R u1 Z104 1)⟩,⟨Z1303,(R Z5350 u86 86),Z1303,Z1303⟩,⟨Z2151,Z6079,Z2151,Z2151⟩,⟨(R u127 Z3152 127),Z6699,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,(R Z4558 u100 100),Z484,Z484⟩,⟨Z1511,(R Z5525 u106 106),Z1511,Z1511⟩,⟨Z2354,(R Z6195 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3291 127),(R Z7047 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R Z4815 u72 72),Z721,Z721⟩,⟨Z1765,(R Z5725 u106 106),Z1765,Z1765⟩,⟨Z2594,Z6330,Z2594,Z2594⟩,⟨Z3587,(R Z7216 u82 82),Z3587,Z3587⟩⟩,⟨⟨Z1069,(R (R Z5084 u86 86) u112 112),Z1069,Z1069⟩,⟨(R u40 Z1980 40),(R Z5828 u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2947 113),Z6530,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3797,(R Z7577 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z259,(R Z4278 u86 86),Z259,Z259⟩,⟨Z1344,(R (R Z5374 u86 86) u100 100),Z1344,Z1344⟩,⟨Z2229,(R Z6104 u82 82),Z2229,Z2229⟩,⟨(R Z3202 u54 54),(R Z6912 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4610,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1532,(R (R Z5568 u106 106) u112 112),Z1532,Z1532⟩,⟨Z2394,(R (R Z6222 u82 82) u116 116),Z2394,Z2394⟩,⟨Z3378,Z7098,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R Z4846 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1826,(R Z5760 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2719 49),Z6418,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7247 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2038 40),(R Z5853 u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2995,Z6556,Z2995,Z2995⟩,⟨Z3861,(R Z7644 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4378,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5397 u86 86) u106 106),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2254,Z6134,Z2254,Z2254⟩,⟨(R u63 Z3235 63),(R Z6971 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4694 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5613 u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6258 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z7124,Z3462,Z3462⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4868 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1906,(R Z5776 u100 100),Z1906,Z1906⟩,⟨(R u118 Z2796 118),(R Z6455 u92 92),(R u118 Z2796 118),(R u118 Z2796 118)⟩,⟨Z3690,(R (R Z7295 u83 83) u92 92),Z3690,Z3690⟩⟩,⟨⟨Z1257,(R Z5173 u106 106),Z1257,Z1257⟩,⟨Z2083,Z5911,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6611,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3943,(R Z7681 u92 92),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4034 u72 72) u112 112),Z7743,(R u65 Z28 65)⟩,⟨Z1291,(R Z5329 u86 86),Z1291,Z1291⟩,⟨Z2139,(R Z6056 u92 92),Z2139,Z2139⟩,⟨(R Z3118 u116 116),Z6674,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z5439 u112 112),Z1499,Z1499⟩,⟨Z2339,(R (R Z6170 u82 82) u83 83),Z2339,Z2339⟩,⟨(R u127 Z3262 127),Z7022,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z703,(R Z4767 u72 72),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5689 u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6302 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,Z7169,Z3553,Z3553⟩⟩,⟨⟨Z1025,(R (R Z4890 u72 72) u112 112),Z1025,Z1025⟩,⟨(R u118 Z1956 118),(R Z5807 u112 112),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u40 Z2876 40),Z6503,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3746,Z7440,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4174 u112 112),Z7839,(R u1 Z213 1)⟩,⟨Z1307,(R (R Z5356 u86 86) u106 106),Z1307,Z1307⟩,⟨Z2155,Z6084,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z6708 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,(R Z4568 u100 100),Z491,Z491⟩,⟨Z1515,(R Z5538 u112 112),Z1515,Z1515⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3297 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4822 u72 72) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R Z5737 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2632 113),Z6336,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R (R Z7224 u82 82) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z1074 u86 86),Z5102,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2022,(R Z5834 u112 112),Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6536,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,Z7596,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z267,(R Z4290 u86 86),Z267,Z267⟩,⟨Z1361,(R (R Z5379 u86 86) u100 100),Z1361,Z1361⟩,⟨Z2237,Z6111,Z2237,Z2237⟩,⟨(R u118 Z3212 118),(R Z6921 u83 83),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4634 u112 112),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1539,(R Z5582 u112 112),Z1539,Z1539⟩,⟨(R Z2399 u106 106),(R Z6231 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3395,(R Z7108 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4852 u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1835 40),(R (R Z5764 u100 100) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6428,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3641,(R (R Z7254 u82 82) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z1171,(R (R Z5150 u100 100) u106 106),Z1171,Z1171⟩,⟨(R u40 Z2042 40),(R Z5863 u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z3012 u106 106),Z6566,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3868,(R (R Z7649 u92 92) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4406 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,(R (R Z5402 u86 86) u106 106),Z1465,Z1465⟩,⟨(R Z2267 u12 12),Z6139,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3242 63),(R Z6978 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4712 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5634 u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6264 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4872 u72 72) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,(R Z5782 u100 100),Z1919,Z1919⟩,⟨(R u118 (R Z2803 u86 86) 118),(R Z6471 u92 92),(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩,⟨Z3699,(R (R Z7338 u83 83) u92 92),Z3699,Z3699⟩⟩,⟨⟨Z1264,(R Z5177 u106 106),Z1264,Z1264⟩,⟨Z2096,Z5939,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z6619 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z3986 u72 72) u86 86),Z7688,(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4046 u72 72),(R Z7756 u116 116),(R u1 Z40 1)⟩,⟨Z1295,(R Z5335 u86 86),Z1295,Z1295⟩,⟨Z2143,Z6063,Z2143,Z2143⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6680 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R Z5470 u100 100),Z1503,Z1503⟩,⟨Z2345,(R Z6176 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z7030,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R (R (R Z4789 u72 72) u86 86) u100 100),Z712,Z712⟩,⟨Z1733,(R Z5704 u112 112),Z1733,Z1733⟩,⟨(R u49 Z2544 49),Z6310,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R (R Z7190 u82 82) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z1038,(R (R Z4899 u72 72) u112 112),Z1038,Z1038⟩,⟨(R u118 Z1960 118),(R Z5818 u106 106),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2912,Z6512,Z2912,Z2912⟩,⟨Z3760,(R Z7450 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4259 u86 86),(R Z7850 u116 116),(R u65 Z227 65)⟩,⟨Z1324,(R Z5362 u86 86),Z1324,Z1324⟩,⟨Z2210,(R Z6090 u116 116),Z2210,Z2210⟩,⟨Z3175,Z6891,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),(R Z4578 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1519,(R (R Z5547 u100 100) u112 112),Z1519,Z1519⟩,⟨Z2366,(R Z6211 u82 82),Z2366,Z2366⟩,⟨Z3318,(R Z7067 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4828 u72 72) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5749 u112 112),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2664,Z6348,Z2664,Z2664⟩,⟨Z3614,(R (R Z7233 u82 82) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z1084,Z5114,Z1084,Z1084⟩,⟨(R Z2028 u104 104),(R (R Z5843 u106 106) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6546,Z2978,Z2978⟩,⟨Z3842,Z7629,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z272,(R Z4302 u86 86),Z272,Z272⟩,⟨(R Z1390 u92 92),(R Z5384 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,(R Z6122 u92 92),Z2242,Z2242⟩,⟨(R u118 Z3218 118),Z6936,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4648,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1548 u86 86),Z5596,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6244 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7114 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4859 u72 72) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1892,(R (R Z5768 u100 100) u106 106),Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R Z6438 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R (R Z7269 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z5156 u100 100),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2046 40),(R Z5869 u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z3016 u106 106),Z6572,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3876,(R Z7662 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u40 Z368 40),Z4426,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1471,(R Z5409 u86 86),Z1471,Z1471⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z6987,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R Z4720 u112 112),Z682,Z682⟩,⟨Z1629,(R Z5643 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R Z6274 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7134 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4878 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1924,(R Z5786 u100 100),Z1924,Z1924⟩,⟨(R u63 Z2821 63),(R Z6476 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3706,(R Z7361 u83 83),Z3706,Z3706⟩⟩,⟨⟨Z1271,Z5186,Z1271,Z1271⟩,⟨Z2108,Z6032,Z2108,Z2108⟩,⟨Z3071,Z6628,Z3071,Z3071⟩,⟨(R Z3998 u72 72),Z7696,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u72 72) u100 100),(R Z7724 u116 116),(R u1 Z4 1)⟩,⟨Z1283,(R Z5313 u86 86),Z1283,Z1283⟩,⟨(R Z2130 u106 106),(R Z6039 u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,Z6660,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z420 1),Z4470,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1483,(R (R Z5414 u86 86) u112 112),Z1483,Z1483⟩,⟨Z2319,Z6156,Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z6995,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4757 u72 72),Z691,Z691⟩,⟨(R Z1655 u92 92),(R (R Z5665 u100 100) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7151,Z3521,Z3521⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4883 u72 72) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,(R Z5792 u112 112),Z1931,Z1931⟩,⟨(R u127 Z2840 127),(R (R Z6484 u92 92) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3727,Z7422,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,Z7765,(R u1 Z45 1)⟩,⟨Z1300,(R (R Z5342 u86 86) u100 100),Z1300,Z1300⟩,⟨Z2148,Z6070,Z2148,Z2148⟩,⟨(R u63 Z3137 63),(R Z6691 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4544,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1508,(R Z5514 u106 106),Z1508,Z1508⟩,⟨Z2351,(R Z6190 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3272 63),(R Z7043 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,(R (R Z4798 u72 72) u86 86),Z718,Z718⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z5714 u100 100),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6326,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3582,(R (R Z7199 u82 82) u116 116),Z3582,Z3582⟩⟩,⟨⟨Z1063,(R Z5077 u86 86),Z1063,Z1063⟩,⟨(R Z1972 u104 104),(R Z5824 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6522 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,(R Z7567 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4270 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5371 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2219,Z6100,Z2219,Z2219⟩,⟨(R Z3199 u54 54),(R (R Z6905 u82 82) u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4593 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1527,Z5560,Z1527,Z1527⟩,⟨Z2382,(R Z6218 u82 82),Z2382,Z2382⟩,⟨Z3327,(R Z7095 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4839 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,(R (R Z5757 u100 100) u112 112),Z1821,Z1821⟩,⟨(R u49 Z2712 49),Z6410,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3619,(R Z7243 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1141,Z5137,Z1141,Z1141⟩,⟨(R u40 Z2035 40),(R (R Z5848 u106 106) u112 112),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2989,Z6552,Z2989,Z2989⟩,⟨Z3858,(R (R Z7640 u92 92) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4354 u112 112),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1407,(R Z5392 u86 86),Z1407,Z1407⟩,⟨Z2248,Z6130,Z2248,Z2248⟩,⟨Z3226,(R Z6959 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z634 15),(R Z4670 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,(R Z5608 u100 100),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6254 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4865 u72 72) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1899,(R (R Z5773 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u118 Z2790 118),(R Z6450 u92 92),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3666,(R Z7289 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z1247,Z5166,Z1247,Z1247⟩,⟨(R u40 Z2051 40),Z5895,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u63 Z3037 63),Z6607,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3885,(R Z7677 u92 92),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4022 u72 72) u106 106),Z7736,(R u1 Z9 1)⟩,⟨Z1288,(R (R Z5323 u86 86) u112 112),Z1288,Z1288⟩,⟨Z2135,Z6050,Z2135,Z2135⟩,⟨Z3094,Z6670,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,(R Z5427 u112 112),Z1495,Z1495⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨(R u127 Z3258 127),Z7000,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R Z4763 u72 72),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5680 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6292 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,Z7162,Z3536,Z3536⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4887 u72 72) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z1939 40),(R Z5801 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2850 127),Z6494,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,Z7434,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4158,Z7808,Z194⟩,⟨Z1304,(R Z5352 u86 86),Z1304,Z1304⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨(R u127 Z3153 127),Z6700,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4560 u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1512,Z5531,Z1512,Z1512⟩,⟨Z2355,(R Z6196 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3292 127),(R Z7049 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,(R (R Z4816 u72 72) u100 100),Z722,Z722⟩,⟨Z1770,(R Z5728 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6331,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R Z7217 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5086 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z5831,Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6532,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3799,Z7583,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z261,(R Z4282 u86 86),Z261,Z261⟩,⟨Z1349,(R (R (R Z5375 u86 86) u100 100) u106 106),Z1349,Z1349⟩,⟨Z2230,(R Z6106 u83 83),Z2230,Z2230⟩,⟨(R Z3203 u54 54),(R Z6913 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4618,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1533,(R Z5573 u112 112),Z1533,Z1533⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6223 u82 82) u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3380,(R Z7104 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z4848 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1829 40),(R (R Z5761 u100 100) u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6419,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3635,(R Z7248 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u88 Z1158 88),Z5147,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2039 40),(R Z5857 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3002,(R Z6558 u116 116),Z3002,Z3002⟩,⟨Z3862,(R Z7646 u92 92),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4386,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R (R Z5398 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2256,Z6135,Z2256,Z2256⟩,⟨(R u63 Z3237 63),(R Z6972 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4696 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5614 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6259 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7125 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4869 u72 72) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z5777 u100 100),Z1911,Z1911⟩,⟨(R u118 Z2800 118),(R Z6456 u92 92),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3691,(R Z7296 u83 83),Z3691,Z3691⟩⟩,⟨⟨Z1259,(R (R Z5174 u106 106) u112 112),Z1259,Z1259⟩,⟨Z2084,Z5915,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z6612,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3955,(R (R Z7682 u92 92) u116 116),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4036 u72 72) u112 112),(R Z7745 u116 116),(R u65 Z29 65)⟩,⟨Z1292,(R (R Z5330 u86 86) u100 100),Z1292,Z1292⟩,⟨Z2140,Z6058,Z2140,Z2140⟩,⟨(R (R Z3119 u92 92) u116 116),Z6675,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5447 u106 106),Z1500,Z1500⟩,⟨Z2342,(R (R Z6172 u82 82) u83 83),Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z7026,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,(R (R Z4785 u72 72) u86 86),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5691 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6304 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,(R Z7171 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z1027,(R (R Z4894 u72 72) u112 112),Z1027,Z1027⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,⟨(R (R Z2881 u24 24) u54 54),Z6504,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3756,(R Z7441 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4178,(R Z7841 u116 116),(R u65 Z221 65)⟩,⟨Z1308,(R Z5357 u86 86),Z1308,Z1308⟩,⟨Z2156,Z6086,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R Z6884 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4570 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1516,Z5541,Z1516,Z1516⟩,⟨Z2361,(R Z6203 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3299 127),(R Z7057 u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4823 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R Z5739 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z6338 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R Z7226 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z1075,Z5103,Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z5838 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6538,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,Z7604,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,(R Z4294 u86 86),Z268,Z268⟩,⟨Z1364,(R (R Z5380 u86 86) u100 100),Z1364,Z1364⟩,⟨Z2238,Z6112,Z2238,Z2238⟩,⟨(R u118 Z3214 118),Z6933,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4636 u112 112),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1542,(R Z5583 u112 112),Z1542,Z1542⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6232 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3397,(R Z7110 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4855 u72 72) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5765 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6430,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7256 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z1181 u83 83),(R Z5152 u100 100),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u40 Z2043 40),(R Z5864 u112 112),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3013,Z6567,Z3013,Z3013⟩,⟨Z3873,(R Z7651 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4410,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1468,(R (R Z5404 u86 86) u112 112),Z1468,Z1468⟩,⟨(R Z2268 u12 12),Z6140,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u63 Z3244 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4714 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2521 49),(R Z6270 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,(R (R Z5783 u100 100) u112 112),Z1920,Z1920⟩,⟨(R u118 (R Z2804 u86 86) 118),(R Z6472 u92 92),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,⟨Z3701,(R Z7348 u83 83),Z3701,Z3701⟩⟩,⟨⟨Z1265,(R Z5179 u112 112),Z1265,Z1265⟩,⟨Z2104,(R Z5943 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z6620 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z3988 u72 72) u86 86),Z7691,(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4048 u72 72),Z7758,(R u1 Z41 1)⟩,⟨Z1296,(R (R Z5336 u86 86) u112 112),Z1296,Z1296⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R (R Z3123 u92 92) u116 116),Z6686,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z455,(R Z4526 u106 106),Z455,Z455⟩,⟨Z1504,(R Z5489 u106 106),Z1504,Z1504⟩,⟨Z2347,(R Z6182 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z7035 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R (R Z4791 u72 72) u86 86),Z714,Z714⟩,⟨Z1734,(R Z5708 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2545 49),Z6311,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R Z7191 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1044,(R (R Z4900 u72 72) u112 112),Z1044,Z1044⟩,⟨(R u118 Z1967 118),(R (R Z5819 u106 106) u112 112),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2920 49),Z6514,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,(R Z7458 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4262 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R (R Z5363 u86 86) u100 100),Z1333,Z1333⟩,⟨Z2212,(R Z6091 u116 116),Z2212,Z2212⟩,⟨Z3177,Z6895,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z530 15),(R Z4580 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1520,(R Z5548 u100 100),Z1520,Z1520⟩,⟨Z2367,(R Z6212 u82 82),Z2367,Z2367⟩,⟨Z3320,(R Z7070 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4831 u72 72) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5752,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R Z2669 u20 20),(R Z6404 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3615,(R (R Z7234 u82 82) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z1093,(R Z5120 u106 106),Z1093,Z1093⟩,⟨Z2029,(R Z5844 u106 106),Z2029,Z2029⟩,⟨Z2981,Z6547,Z2981,Z2981⟩,⟨Z3847,(R Z7631 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z282,(R Z4306 u86 86),Z282,Z282⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5385 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2243,(R Z6124 u92 92),Z2243,Z2243⟩,⟨(R u118 Z3220 118),Z6941,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z618,(R Z4652 u106 106),Z618,Z618⟩,⟨Z1549,Z5597,Z1549,Z1549⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6246 u83 83) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R (R Z7115 u92 92) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4860 u72 72) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,(R (R Z5769 u100 100) u106 106),Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R Z6439 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7279 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z5158 u106 106),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u40 Z2047 40),(R Z5870 u112 112),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z3017 u106 106),Z6587,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3878,(R Z7663 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u24 24),(R Z4430 u100 100),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1478,(R Z5410 u86 86),Z1478,Z1478⟩,⟨Z2300,Z6150,Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z6988,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z685,Z4722,Z685,Z685⟩,⟨(R Z1630 u24 24),(R Z5648 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6275 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4879 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1925 40),(R Z5787 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2824 63),(R Z6478 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R Z7387 u83 83),Z3719,Z3719⟩⟩,⟨⟨Z1273,(R Z5187 u112 112),Z1273,Z1273⟩,⟨Z2109,(R Z6034 u82 82),Z2109,Z2109⟩,⟨Z3073,Z6654,Z3073,Z3073⟩,⟨(R Z4002 u72 72),(R Z7702 u116 116),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u72 72),Z7726,(R u1 Z5 1)⟩,⟨Z1285,(R Z5314 u86 86),Z1285,Z1285⟩,⟨(R Z2131 u106 106),(R Z6040 u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,(R Z6662 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z423 1),(R Z4474 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1492,(R Z5417 u86 86),Z1492,Z1492⟩,⟨Z2326,(R Z6158 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z6996,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R (R Z4758 u72 72) u100 100),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5668 u100 100) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6283 u83 83) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3527,Z7158,Z3527,Z3527⟩⟩,⟨⟨Z889,(R (R Z4884 u72 72) u106 106),Z889,Z889⟩,⟨Z1933,(R Z5796 u106 106),Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R Z6490 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R Z7423 u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R Z7767 u116 116),(R u1 Z102 1)⟩,⟨Z1301,(R Z5343 u86 86),Z1301,Z1301⟩,⟨Z2149,Z6071,Z2149,Z2149⟩,⟨(R u63 Z3140 63),(R Z6692 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4546,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1509,(R Z5517 u112 112),Z1509,Z1509⟩,⟨Z2352,(R Z6192 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3273 63),(R Z7044 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R (R Z4803 u72 72) u100 100),Z719,Z719⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5715 u100 100),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6327,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3583,(R Z7201 u82 82),Z3583,Z3583⟩⟩,⟨⟨Z1064,(R (R Z5078 u86 86) u100 100),Z1064,Z1064⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6523 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3793,(R Z7573 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4274 u86 86) u100 100),Z247,Z247⟩,⟨Z1341,(R Z5372 u86 86),Z1341,Z1341⟩,⟨Z2223,(R Z6102 u82 82),Z2223,Z2223⟩,⟨Z3200,(R Z6906 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4606 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,(R Z5562 u112 112),Z1529,Z1529⟩,⟨Z2383,(R Z6219 u82 82),Z2383,Z2383⟩,⟨Z3328,Z7096,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4842 u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),(R Z5758 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2713 49),Z6411,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3620,(R Z7244 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1142,(R Z5138 u100 100),Z1142,Z1142⟩,⟨(R u40 Z2036 40),(R (R Z5849 u106 106) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2990,Z6554,Z2990,Z2990⟩,⟨Z3859,(R Z7642 u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z4370,(R (R (R Z299 u66 66) u72 72) u86 86),(R (R (R Z299 u66 66) u72 72) u86 86)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5393 u86 86) u112 112),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2250,Z6131,Z2250,Z2250⟩,⟨(R u63 Z3232 63),Z6960,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4678 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5609 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u40 Z2465 40),(R Z6255 u83 83),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3458,Z7122,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4866 u72 72) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1900,(R Z5774 u100 100),Z1900,Z1900⟩,⟨(R u118 Z2791 118),(R Z6452 u92 92),(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3670,(R (R Z7291 u82 82) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z1248,Z5167,Z1248,Z1248⟩,⟨(R u40 Z2052 40),Z5903,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u127 Z3045 127),Z6608,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3886,(R Z7678 u92 92),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u72 72),(R Z7738 u116 116),(R u1 Z12 1)⟩,⟨Z1289,(R Z5327 u86 86),Z1289,Z1289⟩,⟨Z2137,Z6051,Z2137,Z2137⟩,⟨Z3100,Z6671,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z440 65),(R Z4498 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,(R Z5436 u106 106),Z1496,Z1496⟩,⟨Z2330,Z6167,Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R Z7006 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R (R Z4764 u72 72) u112 112),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5683 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6298,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,Z7163,Z3538,Z3538⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4888 u72 72) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1942,Z5802,Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6495,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,Z7436,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4162 u106 106),Z7833,(R u1 Z200 1)⟩,⟨Z1305,(R (R Z5353 u86 86) u100 100),Z1305,Z1305⟩,⟨Z2153,Z6082,Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z6706 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4562 u100 100) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1513,(R Z5532 u100 100),Z1513,Z1513⟩,⟨Z2358,(R Z6199 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R Z4818 u72 72),Z723,Z723⟩,⟨Z1783,(R (R Z5734 u106 106) u112 112),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6334,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R Z7218 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5087 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R Z5832 u112 112),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6534,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3800,Z7587,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z262,(R Z4284 u86 86),Z262,Z262⟩,⟨Z1355,(R (R Z5377 u86 86) u100 100),Z1355,Z1355⟩,⟨Z2235,(R Z6108 u83 83),Z2235,Z2235⟩,⟨(R u118 Z3208 118),(R (R Z6914 u82 82) u116 116),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4622 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1536,(R Z5577 u112 112),Z1536,Z1536⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6224 u82 82) u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4849 u72 72) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1830 40),(R Z5762 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6420,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3637,(R Z7251 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u88 Z1159 88),(R Z5148 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),(R Z5858 u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,(R Z6559 u116 116),Z3004,Z3004⟩,⟨Z3864,(R Z7647 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4390,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1452,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1452,Z1452⟩,⟨Z2259,Z6136,Z2259,Z2259⟩,⟨(R u63 Z3238 63),(R Z6974 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4706,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5615 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6260 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z7127,Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4870 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1912,(R (R Z5779 u100 100) u112 112),Z1912,Z1912⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6459 u92 92),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3694,(R Z7331 u83 83),Z3694,Z3694⟩⟩,⟨⟨Z1260,(R Z5175 u106 106),Z1260,Z1260⟩,⟨Z2087,Z5923,Z2087,Z2087⟩,⟨(R u127 Z3056 127),Z6615,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3978 u72 72),(R Z7684 u92 92),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4038 u72 72),Z7754,(R u65 Z31 65)⟩,⟨Z1293,(R Z5331 u86 86),Z1293,Z1293⟩,⟨Z2141,Z6059,Z2141,Z2141⟩,⟨(R Z3120 u92 92),(R Z6678 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4514 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R (R Z5466 u100 100) u106 106),Z1501,Z1501⟩,⟨Z2343,(R Z6174 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7027,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R (R Z4787 u72 72) u86 86),Z705,Z705⟩,⟨Z1712,(R Z5694 u112 112),Z1712,Z1712⟩,⟨Z2541,Z6306,Z2541,Z2541⟩,⟨Z3557,(R (R Z7178 u82 82) u83 83),Z3557,Z3557⟩⟩,⟨⟨Z1032,(R Z4897 u72 72),Z1032,Z1032⟩,⟨(R u118 Z1958 118),(R Z5811 u112 112),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6510,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3758,Z7443,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4186,(R Z7843 u116 116),(R u65 Z225 65)⟩,⟨Z1320,(R (R Z5359 u86 86) u112 112),Z1320,Z1320⟩,⟨Z2189,Z6087,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6889 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R (R Z4574 u100 100) u112 112),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨Z1517,(R Z5543 u100 100),Z1517,Z1517⟩,⟨Z2362,(R Z6204 u82 82),Z2362,Z2362⟩,⟨(R Z3316 u112 112),(R Z7058 u83 83),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4824 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5743 u112 112),Z1808,Z1808⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6339 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3602,(R (R Z7227 u82 82) u92 92),Z3602,Z3602⟩⟩,⟨⟨Z1081,Z5104,Z1081,Z1081⟩,⟨(R Z2025 u104 104),(R (R Z5839 u106 106) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z6539,Z2965,Z2965⟩,⟨Z3831,Z7611,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4298 u86 86) u112 112),Z269,Z269⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5381 u86 86) u100 100),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨Z3215,(R Z6934 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4638,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1545,Z5587,Z1545,Z1545⟩,⟨Z2401,(R Z6234 u83 83),Z2401,Z2401⟩,⟨Z3412,(R Z7112 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4857 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R Z5766 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6434,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R (R Z7262 u82 82) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5153 u100 100) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2044 40),(R Z5865 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z3014 u106 106),Z6568,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3874,(R Z7655 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4418,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1469,(R Z5406 u86 86),Z1469,Z1469⟩,⟨(R u76 Z2278 76),Z6146,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3247 63),(R Z6981 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4716 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5637 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6271 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7132,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,(R (R Z5784 u100 100) u112 112),Z1922,Z1922⟩,⟨(R u118 (R Z2805 u86 86) 118),(R Z6474 u92 92),(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩,⟨Z3703,(R Z7356 u83 83),Z3703,Z3703⟩⟩,⟨⟨Z1267,(R Z5183 u112 112),Z1267,Z1267⟩,⟨Z2105,Z6030,Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6626,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3990 u72 72),Z7692,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4126 u86 86),Z7759,(R u1 Z42 1)⟩,⟨Z1297,(R Z5339 u86 86),Z1297,Z1297⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨Z3124,Z6687,Z3124,Z3124⟩⟩,⟨⟨Z459,Z4534,Z459,Z459⟩,⟨Z1505,Z5509,Z1505,Z1505⟩,⟨Z2348,(R Z6184 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R Z7040 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R (R Z4792 u72 72) u86 86) u106 106),Z715,Z715⟩,⟨Z1735,(R Z5709 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3578,(R Z7192 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z1046,(R Z4902 u72 72),Z1046,Z1046⟩,⟨Z1968,(R Z5821 u106 106),Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z6518,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,Z7479,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4263 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5364 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2214,(R Z6092 u116 116),Z2214,Z2214⟩,⟨Z3190,Z6900,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z531 15),(R Z4586 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1521,(R Z5549 u100 100),Z1521,Z1521⟩,⟨Z2369,(R Z6214 u82 82),Z2369,Z2369⟩,⟨Z3324,Z7071,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4834 u72 72) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5753 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2670 u20 20),Z6406,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3616,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1098 u24 24) u54 54),Z5127,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u40 Z2031 40),(R Z5845 u106 106),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2984,Z6548,Z2984,Z2984⟩,⟨Z3848,(R Z7633 u92 92),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R Z4308 u86 86),(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1395,(R Z5388 u86 86),Z1395,Z1395⟩,⟨Z2244,Z6126,Z2244,Z2244⟩,⟨(R u118 Z3221 118),Z6942,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4654 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u86 86),(R Z5598 u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6248 u83 83) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7117 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R (R (R Z5770 u100 100) u106 106) u112 112),Z1894,Z1894⟩,⟨(R u118 Z2781 118),(R Z6440 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3661,(R Z7282 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1235,Z5160,Z1235,Z1235⟩,⟨(R u40 Z2048 40),Z5879,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3018,Z6588,Z3018,Z3018⟩,⟨Z3879,(R Z7666 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z406,Z4458,Z406,Z406⟩,⟨Z1479,(R Z5411 u86 86),Z1479,Z1479⟩,⟨Z2303,Z6152,Z2303,Z2303⟩,⟨(R u127 Z3251 127),(R Z6989 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4730,Z688,Z688⟩,⟨(R Z1631 u24 24),(R Z5653 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6276 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7142 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z885 u20 20),(R Z4880 u72 72),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1926 40),(R Z5788 u100 100),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2826 63),(R Z6480 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,(R Z7411 u92 92),Z3722,Z3722⟩⟩,⟨⟨Z1277,(R Z5189 u112 112),Z1277,Z1277⟩,⟨Z2121,(R Z6035 u82 82),Z2121,Z2121⟩,⟨Z3082,Z6655,Z3082,Z3082⟩,⟨(R Z4006 u72 72),Z7718,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u72 72),Z7729,(R u1 Z6 1)⟩,⟨Z1286,(R Z5315 u86 86),Z1286,Z1286⟩,⟨(R Z2133 u106 106),Z6042,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,(R Z6663 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z426 1),Z4478,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z5424 u106 106),Z1493,Z1493⟩,⟨Z2327,(R Z6159 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3256 127),Z6997,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4759 u72 72),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5669 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6284 u83 83) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3528,Z7159,Z3528,Z3528⟩⟩,⟨⟨Z934,(R (R (R Z4885 u72 72) u106 106) u112 112),Z934,Z934⟩,⟨(R u40 Z1935 40),(R Z5797 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2847 127),(R Z6491 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3730,(R Z7429 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4150 u100 100),(R Z7788 u116 116),(R u1 Z103 1)⟩,⟨Z1302,(R (R Z5345 u86 86) u106 106),Z1302,Z1302⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨(R u127 Z3151 127),Z6698,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4550,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1510,(R Z5522 u100 100),Z1510,Z1510⟩,⟨Z2353,(R Z6194 u82 82),Z2353,Z2353⟩,⟨(R u63 Z3274 63),(R Z7045 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z720,(R Z4813 u72 72),Z720,Z720⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5716 u100 100),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u113 Z2575 113),Z6328,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3585,(R (R Z7215 u82 82) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z1065,(R Z5079 u86 86),Z1065,Z1065⟩,⟨(R u40 Z1978 40),Z5827,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),(R Z6524 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3794,(R Z7574 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z250,(R (R Z4276 u86 86) u100 100),Z250,Z250⟩,⟨Z1343,(R (R Z5373 u86 86) u100 100),Z1343,Z1343⟩,⟨Z2224,(R Z6103 u82 82),Z2224,Z2224⟩,⟨(R Z3201 u54 54),(R Z6907 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4608 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R Z5567 u106 106),Z1530,Z1530⟩,⟨Z2384,(R Z6220 u82 82),Z2384,Z2384⟩,⟨Z3375,Z7097,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4845 u72 72) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1824 40),(R Z5759 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2718 49),Z6412,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3632,(R (R Z7245 u82 82) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5144 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2037 40),(R Z5850 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2992,Z6555,Z2992,Z2992⟩,⟨Z3860,(R Z7643 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5396 u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2253,Z6132,Z2253,Z2253⟩,⟨(R u63 Z3234 63),Z6970,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4680 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5610 u100 100) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,(R Z6256 u83 83),Z2477,Z2477⟩,⟨Z3460,Z7123,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4867 u72 72) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1901,(R (R Z5775 u100 100) u112 112),Z1901,Z1901⟩,⟨(R u118 Z2793 118),(R Z6454 u92 92),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3689,(R Z7294 u83 83),Z3689,Z3689⟩⟩,⟨⟨Z1256,(R Z5168 u112 112),Z1256,Z1256⟩,⟨(R u40 Z2055 40),(R Z5907 u92 92),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z3049 127),Z6610,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3903,(R (R Z7679 u92 92) u116 116),Z3903,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u72 72),Z7740,(R u1 Z18 1)⟩,⟨Z1290,(R Z5328 u86 86),Z1290,Z1290⟩,⟨Z2138,(R Z6054 u92 92),Z2138,Z2138⟩,⟨Z3109,Z6672,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),Z4502,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,Z5438,Z1497,Z1497⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z7011,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4765 u72 72),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6300,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,Z7166,Z3542,Z3542⟩⟩,⟨⟨(R Z941 u20 20),(R Z4889 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,(R Z5803 u112 112),Z1955,Z1955⟩,⟨Z2859,Z6496,Z2859,Z2859⟩,⟨Z3745,Z7439,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4170,Z7836,(R u1 Z201 1)⟩,⟨Z1306,(R Z5354 u86 86),Z1306,Z1306⟩,⟨Z2154,Z6083,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z6707 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4564 u100 100) u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1514,(R Z5535 u106 106),Z1514,Z1514⟩,⟨Z2359,(R Z6200 u82 82),Z2359,Z2359⟩,⟨(R u127 Z3295 127),(R Z7052 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4819 u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,(R Z5736 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6335,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7223 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R Z1072 u86 86),Z5089,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,(R Z5833 u112 112),Z2019,Z2019⟩,⟨(R u113 Z2955 113),Z6535,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7594 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z263,(R (R Z4286 u86 86) u106 106),Z263,Z263⟩,⟨Z1356,(R (R (R Z5378 u86 86) u100 100) u112 112),Z1356,Z1356⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨(R u118 Z3211 118),(R Z6917 u83 83),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4630,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1538,(R Z5581 u112 112),Z1538,Z1538⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6230 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3393,(R Z7107 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4851 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,(R Z5763 u100 100),Z1832,Z1832⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6426,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3639,(R Z7253 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u88 Z1165 88),(R Z5149 u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2041 40),(R Z5859 u112 112),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3006,(R Z6560 u116 116),Z3006,Z3006⟩,⟨Z3866,(R Z7648 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4402,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1464,(R (R Z5401 u86 86) u106 106),Z1464,Z1464⟩,⟨Z2263,Z6138,Z2263,Z2263⟩,⟨(R u63 Z3239 63),(R Z6977 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4710 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5633 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6262 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩,⟨⟨Z811,(R Z4871 u72 72),Z811,Z811⟩,⟨Z1918,(R Z5780 u100 100),Z1918,Z1918⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6464 u92 92),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3697,(R (R Z7332 u83 83) u92 92),Z3697,Z3697⟩⟩,⟨⟨Z1262,(R Z5176 u106 106),Z1262,Z1262⟩,⟨Z2095,Z5935,Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z6616,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3980 u72 72),(R (R Z7686 u92 92) u116 116),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4040 u72 72),Z7755,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1294,(R (R Z5333 u86 86) u106 106),Z1294,Z1294⟩,⟨Z2142,Z6062,Z2142,Z2142⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6679 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R (R Z5469 u100 100) u112 112),Z1502,Z1502⟩,⟨Z2344,(R Z6175 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7028 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,(R (R Z4788 u72 72) u86 86),Z711,Z711⟩,⟨Z1723,(R Z5698 u112 112),Z1723,Z1723⟩,⟨(R u49 Z2543 49),Z6308,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,(R Z7189 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z1037,(R (R Z4898 u72 72) u112 112),Z1037,Z1037⟩,⟨Z1959,(R Z5817 u106 106),Z1959,Z1959⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6511,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3759,Z7444,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4258 u86 86),Z7845,(R u65 Z226 65)⟩,⟨Z1321,(R Z5361 u86 86),Z1321,Z1321⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6890,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R (R Z4576 u100 100) u112 112),Z512,Z512⟩,⟨Z1518,(R (R Z5544 u100 100) u106 106),Z1518,Z1518⟩,⟨Z2364,(R Z6210 u82 82),Z2364,Z2364⟩,⟨Z3317,(R Z7062 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R Z4827 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),(R Z5748 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2658,Z6346,Z2658,Z2658⟩,⟨Z3613,(R (R Z7228 u82 82) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z1082,(R Z5105 u100 100),Z1082,Z1082⟩,⟨(R Z2027 u104 104),(R Z5841 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,Z6540,Z2977,Z2977⟩,⟨Z3832,Z7626,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4300 u86 86) u112 112),Z270,Z270⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5383 u86 86) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,⟨(R u118 Z3217 118),Z6935,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),Z4646,(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R Z1547 u86 86),(R Z5591 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6242 u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3415,(R Z7113 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R Z4858 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R Z5767 u100 100),Z1886,Z1886⟩,⟨(R u113 Z2743 113),Z6436,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R Z7264 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z5154 u100 100),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2045 40),Z5867,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z3015 u106 106),Z6571,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3875,(R (R Z7657 u92 92) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4422,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1470,(R (R Z5408 u86 86) u112 112),Z1470,Z1470⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6147,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z6982,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4718 u112 112),Z671,Z671⟩,⟨(R Z1627 u24 24),(R Z5639 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R Z6272 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,Z7133,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R (R Z5785 u100 100) u112 112),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6475 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R (R Z7359 u83 83) u116 116),Z3704,Z3704⟩⟩,⟨⟨Z1268,Z5184,Z1268,Z1268⟩,⟨Z2107,Z6031,Z2107,Z2107⟩,⟨Z3068,Z6627,Z3068,Z3068⟩,⟨(R Z3994 u72 72),(R Z7694 u116 116),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4134,(R Z7760 u116 116),(R u1 Z43 1)⟩,⟨Z1298,(R Z5340 u86 86),Z1298,Z1298⟩,⟨Z2146,Z6067,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6688,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4538 u112 112),Z478,Z478⟩,⟨Z1506,Z5510,Z1506,Z1506⟩,⟨Z2349,(R (R Z6186 u82 82) u92 92),Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R (R (R Z4795 u72 72) u86 86) u112 112),Z716,Z716⟩,⟨Z1736,(R (R Z5710 u100 100) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2550 49),Z6315,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3579,(R Z7197 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1048,(R Z5074 u86 86),Z1048,Z1048⟩,⟨(R u118 Z1969 118),(R Z5822 u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2927 49),Z6519,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,Z7482,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4266 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5366 u86 86) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2217,Z6098,Z2217,Z2217⟩,⟨Z3196,(R Z6902 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4590,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1522,(R Z5550 u100 100),Z1522,Z1522⟩,⟨Z2370,(R Z6215 u82 82),Z2370,Z2370⟩,⟨Z3325,(R Z7079 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4836 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1817 u67 67),(R (R Z5754 u100 100) u106 106),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2671 u20 20),Z6407,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3617,(R (R Z7237 u82 82) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1100 u24 24) u54 54),(R Z5128 u100 100),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z2032 40),(R Z5846 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2986,Z6550,Z2986,Z2986⟩,⟨Z3849,(R Z7638 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z4310 u86 86),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1398,(R (R Z5390 u86 86) u106 106),Z1398,Z1398⟩,⟨Z2245,Z6127,Z2245,Z2245⟩,⟨Z3222,(R Z6943 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4658 u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u86 86),(R Z5601 u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6250 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z7118,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4863 u72 72) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R (R Z5771 u100 100) u106 106),Z1896,Z1896⟩,⟨(R u118 Z2782 118),Z6446,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3663,(R Z7286 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z1236,(R Z5161 u112 112),Z1236,Z1236⟩,⟨(R u40 Z2049 40),Z5882,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3024 63),(R Z6591 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3880,(R Z7673 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,(R (R Z5412 u86 86) u112 112),Z1480,Z1480⟩,⟨Z2304,Z6154,Z2304,Z2304⟩,⟨(R u127 Z3252 127),Z6991,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R (R Z4752 u72 72) u86 86),Z689,Z689⟩,⟨(R u88 Z1646 88),(R Z5659 u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2529 113),(R Z6278 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3506,Z7144,Z3506,Z3506⟩⟩,⟨⟨(R Z886 u20 20),(R Z4881 u72 72),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z1928 40),(R Z5789 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2834 127),(R (R Z6482 u92 92) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3725,Z7412,Z3725,Z3725⟩⟩,⟨⟨Z1280,Z5191,Z1280,Z1280⟩,⟨Z2122,(R Z6036 u82 82),Z2122,Z2122⟩,⟨Z3085,Z6656,Z3085,Z3085⟩,⟨(R Z4008 u72 72),Z7722,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26911 ok26911)
