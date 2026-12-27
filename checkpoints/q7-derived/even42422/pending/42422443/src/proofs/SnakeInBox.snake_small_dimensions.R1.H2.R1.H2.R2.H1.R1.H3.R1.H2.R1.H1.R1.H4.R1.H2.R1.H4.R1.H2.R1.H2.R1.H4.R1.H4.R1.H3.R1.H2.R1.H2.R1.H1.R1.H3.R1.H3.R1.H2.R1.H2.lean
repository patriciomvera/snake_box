import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s20142 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6198808649475800924176) (lf 155653) (lf 155653)) (node (lf 128105521160359) (lf 81370236403732) (lf 128105521160359) (lf 128105521160359)) (lf 68725987057755) (lf 3293453)) (node (node (lf 9887652990688889487364) (lf 6715389554328785485864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 108858027098182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257831) (lf 3440975)) (node (node (lf 12282159239) (lf 864785694508711980) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 828753594659684364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1974511) (lf 1008895936393117712)) (node (node (lf 1826977) (lf 105561169920064) (lf 1826977) (lf 1826977)) (node (lf 16174932113) (lf 101166478721066) (lf 16174932113) (lf 16174932113)) (lf 16846119099) (lf 1335368))) (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 12819152934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 70925010313305) (lf 3490079)) (node (node (lf 13892968591) (lf 11274879016) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 765686706262343688) (lf 103916399648923) (lf 103916399648923)) (lf 1080992019110461608) (lf 3408225)) (node (node (lf 14563942537) (lf 138550143057966) (lf 14563942537) (lf 14563942537)) (node (lf 1728707) (lf 891794094777729044) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 963877533110681628)) (node (node (lf 6509830161) (lf 1080987063388209224) (lf 6509830161) (lf 6509830161)) (node (lf 8929206034056095482002) (lf 108863999754296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 909407) (lf 864791194952532022))) (node (node (node (lf 4764803079) (lf 6715371533333206204444) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 14966784056) (lf 131403384971431) (lf 131403384971431)) (lf 1990885) (lf 3522863)) (node (node (lf 5570256915) (lf 8855301938875533361192) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311931) (lf 93467615510536) (lf 68723839311931) (lf 68723839311931)) (lf 2072811) (lf 3441009)) (node (node (lf 12550643867) (lf 131954281152576) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 11408850980) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880279) (lf 981891932425502760)) (node (node (lf 1368227) (lf 1004384089891045384) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151174) (lf 14496235588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1827007) (lf 963875884313002048))) (node (node (node (lf 9740205152082650513412) (lf 123155772080156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089971177395601554) (lf 1004403883919212594) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047258181) (lf 3227973)) (node (node (lf 1243008891726479364) (lf 7084333445201925619756) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139101174472861) (lf 8560136001704948105224) (lf 139101174472861) (lf 139101174472861)) (lf 7449731119) (lf 3359103)) (node (node (lf 85837127663781805736280084) (lf 14630715482) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 134148203773988) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 113643491687329514818043960) (lf 981879287706239020)) (node (node (lf 8486322024707362447522) (lf 1564684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66526426882121) (lf 8560136028093227171896) (lf 66526426882121) (lf 66526426882121)) (lf 17248952545) (lf 1135020366734786638)))) (node (node (node (node (lf 1138821) (lf 7084306408210998558736) (lf 1138821) (lf 1138821)) (node (lf 127555698237606) (lf 1099000914557960212) (lf 127555698237606) (lf 127555698237606)) (lf 1567320846489067610) (lf 3457297)) (node (node (lf 5301739535) (lf 7895981175048344272936) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 1098987173548294214) (lf 66524279136297) (lf 66524279136297)) (lf 16577781927) (lf 3162451)) (node (node (lf 12416376981) (lf 1080958476085690412) (lf 12416376981) (lf 12416376981)) (node (lf 141300197728441) (lf 12616957964) (lf 141300197728441) (lf 141300197728441)) (lf 1990771) (lf 774708756574732316)) (node (node (lf 1826971) (lf 1008911877701107776) (lf 1826971) (lf 1826971)) (node (lf 131956429406352) (lf 11409113130) (lf 131956429406352) (lf 131956429406352)) (lf 16980599029) (lf 14362894422))) (node (node (node (lf 2483101701) (lf 819734305072136208) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 122606687125542) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 106390194929471084095537184) (lf 3227941)) (node (node (lf 18143082815497) (lf 123156577386536) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001394393243) (lf 74771354189832) (lf 138001394393243) (lf 138001394393243)) (lf 1925227) (lf 3514795)) (node (node (lf 972865490509791368) (lf 105565330604086) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953940559313576148996) (lf 97866467393556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 68727597867123) (lf 1008913529384468508)) (node (node (lf 12953329821) (lf 8043744299713359953998) (lf 12953329821) (lf 12953329821)) (node (lf 16443449493) (lf 12348784696) (lf 16443449493) (lf 16443449493)) (lf 2105583) (lf 102265520717882))) (node (node (node (lf 10134560903) (lf 8043537106642709839900) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 13289119814) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990887) (lf 3391803)) (node (node (lf 12013707411) (lf 963862685005971496) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 103363220307976) (lf 35738221912093) (lf 35738221912093)) (lf 2072817) (lf 3539313)) (node (node (lf 12550627467) (lf 14362001480) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 557092) (lf 40136939708425) (lf 40136939708425)) (lf 16577650871) (lf 107213658980392)) (node (node (lf 10773348921001831055364) (lf 12818907144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804250415315) (lf 13288161350) (lf 135804250415315) (lf 135804250415315)) (lf 8658067569) (lf 1135012670153392192))) (node (node (node (lf 11342520453) (lf 864776895194464284) (lf 11342520453) (lf 11342520453)) (node (lf 65424633258023) (lf 122607895085112) (lf 65424633258023) (lf 65424633258023)) (lf 6778560549) (lf 3162439)) (node (node (lf 10537312389) (lf 102266124582956) (lf 10537312389) (lf 10537312389)) (node (lf 1135012671898730652) (lf 1044909887320719368) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16040943791) (lf 3539327)) (node (node (lf 87971467575444) (lf 16107110512) (lf 87971467575444) (lf 87971467575444)) (node (lf 61028197556295) (lf 1099005860212703268) (lf 61028197556295) (lf 61028197556295)) (lf 8389615707) (lf 94568939716652)) (node (node (lf 1384489) (lf 122607894986764) (lf 1384489) (lf 1384489)) (node (lf 1777879) (lf 8560262131081817030716) (lf 1777879) (lf 1777879)) (lf 3162371) (lf 117658683899990)))) (node (node (node (node (lf 1138823) (lf 9297915697060171284496) (lf 1138823) (lf 1138823)) (node (lf 127555698237576) (lf 1826852) (lf 127555698237576) (lf 127555698237576)) (lf 778331) (lf 3277077)) (node (node (lf 9731956875) (lf 9297933724652820332584) (lf 9731956875) (lf 9731956875)) (node (lf 12416639145) (lf 118753631862858) (lf 12416639145) (lf 12416639145)) (lf 66528037642313) (lf 3539287)) (node (node (lf 14564139159) (lf 963864886311043116) (lf 14564139159) (lf 14564139159)) (node (lf 9445602264933595545760) (lf 14093533196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7718199347) (lf 837759151358033948)) (node (node (lf 1564815) (lf 113257751363656) (lf 1564815) (lf 1564815)) (node (lf 12470512451469747699730) (lf 134151828045866) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 141304224719037) (lf 15033983072))) (node (node (node (lf 4630618117) (lf 1008885487811231760) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 1004421475300212774) (lf 33538124898317) (lf 33538124898317)) (lf 1153045214564909216) (lf 3162407)) (node (node (lf 9731956873) (lf 819747495990444072) (lf 9731956873) (lf 9731956873)) (node (lf 7010609527555859234970) (lf 828737101985251336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13355992209000575352874) (lf 3342691)) (node (node (lf 972878685320413320) (lf 105565599039546) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 47834057990151) (lf 108861583835156) (lf 47834057990151) (lf 47834057990151)) (lf 1675407238955417700) (lf 774711505823563816)) (node (node (lf 1843361) (lf 8265123247394833252438) (lf 1843361) (lf 1843361)) (node (lf 16376283284) (lf 108864268189756) (lf 16376283284) (lf 16376283284)) (lf 2056431) (lf 981886984287633466))) (node (node (node (lf 13355835527) (lf 9297915703657241051164) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 14497079384) (lf 1466419) (lf 1466419)) (lf 1925315) (lf 3375425)) (node (node (lf 12013756563) (lf 1134999473396187176) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 115457848393736) (lf 106115557187757) (lf 106115557187757)) (lf 1876141) (lf 3252619)) (node (node (lf 1286173) (lf 983112) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 14496235556) (lf 57730333745221) (lf 57730333745221)) (lf 70926621122665) (lf 13087637548)) (node (node (lf 88859811120682653817520134) (lf 122604673859592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061571270) (lf 753738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658034785) (lf 123158389325896))) (node (node (node (lf 2885787659) (lf 1080949679992668188) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 1099000916973879352) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 3424585)) (node (node (lf 5838659603) (lf 131952938975276) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 294924) (lf 516155) (lf 516155)) (lf 8855513644349823500462) (lf 774708755769425936)) (node (node (lf 270351) (lf 8265006136212335362102) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 103365233573926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255135803) (lf 13087653934)) (node (node (lf 31338833174537) (lf 6376095756) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398278219) (lf 1044953867785797700) (lf 51133398278219) (lf 51133398278219)) (lf 3326211) (lf 119859854639194)))) (node (node (node (node (lf 1204363) (lf 8264916043329066860560) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 6375948324) (lf 102816082665643) (lf 102816082665643)) (lf 1827035) (lf 3473693)) (node (node (lf 11745222795) (lf 8264925063722461151272) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 1099000918718709842) (lf 33539064487979) (lf 33539064487979)) (lf 108807456308923179341512744) (lf 3244381)) (node (node (lf 12416360585) (lf 11677532206) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 16375513100) (lf 581699) (lf 581699)) (lf 16443662515) (lf 107212853280796)) (node (node (lf 2214830097) (lf 117655797940296) (lf 2214830097) (lf 2214830097)) (node (lf 14430134419) (lf 127555295051826) (lf 14430134419) (lf 14430134419)) (lf 1056887) (lf 1597560))) (node (node (node (lf 10000343173) (lf 8265105194513416765456) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 12819185706) (lf 1433647) (lf 1433647)) (lf 876579) (lf 3359023)) (node (node (lf 3422724115) (lf 9297978760649094119464) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 1044909887320260616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943787) (lf 3506539)) (node (node (lf 6107127827) (lf 12885491776) (lf 6107127827) (lf 6107127827)) (node (lf 118211393151111) (lf 765703198936973348) (lf 118211393151111) (lf 118211393151111)) (lf 2023543) (lf 837761900606865448)) (node (node (lf 303139) (lf 122604673818632) (lf 303139) (lf 303139)) (node (lf 65426915254343) (lf 134153036005436) (lf 65426915254343) (lf 65426915254343)) (lf 2023647) (lf 102265521111098))) (node (node (node (lf 7305658333200028598407) (lf 102265050841116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 15570821224) (lf 133603213631667) (lf 133603213631667)) (lf 1597603) (lf 3522881)) (node (node (lf 1220629) (lf 1008898683561574440) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 134149546344456) (lf 139100906021037) (lf 139100906021037)) (lf 7584211023) (lf 3187075)) (node (node (lf 33537050976269) (lf 123159664394326) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098123534344) (lf 1044936275599491108) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 66528305946681) (lf 94568939323436)) (node (node (lf 127005875314855) (lf 1004418174752014344) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076798001593970114710) (lf 134154915053656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657838145) (lf 981897979403911246))) (node (node (node (lf 11476885643) (lf 927827293198991388) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 122609640030276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6912794663) (lf 3244363)) (node (node (lf 1499287) (lf 819749695013699628) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 6174310412) (lf 1564855) (lf 1564855)) (lf 202318730371182) (lf 864780748316999696)) (node (node (lf 1319067) (lf 1008906380142968886) (lf 1319067) (lf 1319067)) (node (lf 1071978770998018190) (lf 127554489745446) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980598971) (lf 12483584058)) (node (node (lf 57728185999397) (lf 14966489108) (lf 57728185999397) (lf 57728185999397)) (node (lf 137453853434066) (lf 1044943972181180486) (lf 137453853434066) (lf 137453853434066)) (lf 3293449) (lf 123156242038880))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 122605479215124) (lf 128104447402121) (lf 128104447402121)) (lf 53332555816989) (lf 3326221)) (node (node (lf 9887652997285959254020) (lf 6862963506918730334248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515577) (lf 122608834658374) (lf 1515577) (lf 1515577)) (lf 16040911047) (lf 3457359)) (node (node (lf 14429642887) (lf 963864884029227052) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 11408850956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 17248952553) (lf 1134996725959720976)) (node (node (lf 1269911) (lf 1135012667535720512) (lf 1269911) (lf 1269911)) (node (lf 1974497) (lf 103365502009386) (lf 1974497) (lf 1974497)) (lf 9298289549712696230074) (lf 1597512))) (node (node (node (lf 7158066364012550996100) (lf 9664659472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 14966636582) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 53332555800609) (lf 3522847)) (node (node (lf 7600842263877932630150) (lf 113260972589096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393267) (lf 9126903816) (lf 138001394393267) (lf 138001394393267)) (lf 128108541542568) (lf 3440993)) (node (node (lf 14564139169) (lf 864786790799114286) (lf 14564139169) (lf 14564139169)) (node (lf 1459221259681833026) (lf 1044916484390027284) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16309182643) (lf 981874339434151964)) (node (node (lf 6510092321) (lf 123153356161096) (lf 6510092321) (lf 6510092321)) (node (lf 16443449555) (lf 12348637240) (lf 16443449555) (lf 16443449555)) (lf 115457138689183988937637950) (lf 100066497462326))) (node (node (node (lf 4764917767) (lf 6862945485923151052828) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971407) (lf 1564740) (lf 131403384971407) (lf 131403384971407)) (lf 1876163) (lf 3162419)) (node (node (lf 5570453523) (lf 864783495485456424) (lf 5570453523) (lf 5570453523)) (node (lf 33539064438813) (lf 6936741458422261956616) (lf 33539064438813) (lf 33539064438813)) (lf 1925293) (lf 3457393)) (node (node (lf 14698127515) (lf 12885884992) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 11945787428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577880247) (lf 1008898686447255592)) (node (node (lf 1400995) (lf 105012487553032) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215151126) (lf 753732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445859000902036996286) (lf 981890282822516800))) (node (node (node (lf 9731907719) (lf 131951865233436) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376418857106) (lf 122607492431922) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7047258149) (lf 3260741)) (node (node (lf 151734483853316) (lf 783720897994670124) (lf 151734483853316) (lf 151734483853316)) (node (lf 139100905906333) (lf 972852292208853000) (lf 139100905906333) (lf 139100905906333)) (lf 16175194319) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 131956428636256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 972886377069330468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 113643749955258445145505848) (lf 1008900885470511148)) (node (node (lf 8486285992611741450374) (lf 778252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66526963769417) (lf 9002857885863061717048) (lf 66526963769417) (lf 66526963769417)) (lf 17248952513) (lf 1135020368882270286)))) (node (node (node (node (lf 1204357) (lf 756683907067609104) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 122606686879780) (lf 127554691580040) (lf 127554691580040)) (lf 1567305453124927516) (lf 3490065)) (node (node (lf 5301723147) (lf 8264916056523206393896) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 1099000917913403462) (lf 66524816023593) (lf 66524816023593)) (lf 15503777959) (lf 3277139)) (node (node (lf 14563860629) (lf 94566053642284) (lf 14563860629) (lf 14563860629)) (node (lf 141300197695649) (lf 557068) (lf 141300197695649) (lf 141300197695649)) (lf 7852679251) (lf 878297595318222876)) (node (node (lf 1237135) (lf 1080969471739166784) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 118758665027626) (lf 1728595) (lf 1728595)) (lf 139105067245757) (lf 14631067738))) (node (node (node (lf 4630585349) (lf 864770298124697616) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1004411579695415334) (lf 1417261) (lf 1417261)) (lf 12987084341976450695200) (lf 3260709)) (node (node (lf 1224996691971784716) (lf 131952670539816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 666607514057605128) (lf 102816351084699) (lf 102816351084699)) (lf 7449960523) (lf 3539297)) (node (node (lf 972878685320429716) (lf 12214403126) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1459221259480481796) (lf 101165002326036) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 68727597867109) (lf 1080971123422527516)) (node (node (lf 15100813469) (lf 8265105228598277226574) (lf 15100813469) (lf 15100813469)) (node (lf 16376332498) (lf 127555697705016) (lf 16376332498) (lf 16376332498)) (lf 2105567) (lf 927843788759089210))) (node (node (node (lf 11208302727) (lf 8264898035527627112476) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 14966898758) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892547) (lf 3473723)) (node (node (lf 14161191059) (lf 1008898681950765096) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311917) (lf 9127362568) (lf 68723839311917) (lf 68723839311917)) (lf 16980517037) (lf 3178869)) (node (node (lf 14698111115) (lf 14630469704) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 13288128548) (lf 57730333745223) (lf 57730333745223)) (lf 1112522164304265398) (lf 1134999476013858856)) (node (node (lf 10773348923200854310916) (lf 14966390792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311441649815) (lf 118760544075846) (lf 119311441649815) (lf 119311441649815)) (lf 8658067553) (lf 117658683621448))) (node (node (node (lf 11342585993) (lf 963856087936204828) (lf 11342585993) (lf 11342585993)) (node (lf 65424633159703) (lf 1004411580903374904) (lf 65424633159703) (lf 65424633159703)) (lf 1908965) (lf 3211591)) (node (node (lf 1286293) (lf 105564659515436) (lf 1286293) (lf 1286293)) (node (lf 1135011022429847708) (lf 81366276538380) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16040911055) (lf 1597475)) (node (node (lf 103364831715482) (lf 138554572243056) (lf 103364831715482) (lf 103364831715482)) (node (lf 43435743043599) (lf 93469628776486) (lf 43435743043599) (lf 43435743043599)) (lf 8389615675) (lf 107213927415852)) (node (node (lf 31338833174565) (lf 103360468844556) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101272279) (lf 9002983988851651575868) (lf 15101272279) (lf 15101272279)) (lf 3187075) (lf 117660831383638)))) (node (node (node (node (lf 1204359) (lf 94567664025616) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 122607894986788) (lf 1400875) (lf 1400875)) (lf 778327) (lf 3293461)) (node (node (lf 9731956871) (lf 95668786282536) (lf 9731956871) (lf 9731956871)) (node (lf 12953526441) (lf 6376095818) (lf 12953526441) (lf 12953526441)) (lf 66528037642281) (lf 3277145)) (node (node (lf 10805747849) (lf 1008900882584829996) (lf 10805747849) (lf 10805747849)) (node (lf 1153027620231151776) (lf 14496235532) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577896691) (lf 878304192388087836)) (node (node (lf 1826959) (lf 1135020364117164104) (lf 1826959) (lf 1826959)) (node (lf 12470512453668770955282) (lf 7305739408983605051434) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 17249050813) (lf 16107462768))) (node (node (node (lf 2483200005) (lf 1080943082922901520) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 122606687322150) (lf 33538124849165) (lf 33538124849165)) (lf 876647) (lf 3326247)) (node (node (lf 10805715081) (lf 7896026211044618059816) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 74771354386440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1958123) (lf 3178857)) (node (node (lf 3959660571) (lf 12482838586) (lf 3959660571) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 9932865556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980549875) (lf 878296496611885096)) (node (node (lf 12953329809) (lf 8855446079352376918102) (lf 12953329809) (lf 12953329809)) (node (lf 16376332436) (lf 118759872987196) (lf 16376332436) (lf 16376332436)) (lf 2056415) (lf 1008908582051905594))) (node (node (node (lf 11208417415) (lf 94568469331996) (lf 11208417415) (lf 11208417415)) (node (lf 63225878437907) (lf 14967046232) (lf 63225878437907) (lf 63225878437907)) (lf 1925283) (lf 3408193)) (node (node (lf 14161240211) (lf 8265105207707556298792) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187741) (lf 118756383326216) (lf 106115557187741) (lf 106115557187741)) (lf 2072749) (lf 3424633)) (node (node (lf 51129237069845) (lf 16912449608) (lf 51129237069845) (lf 51129237069845)) (node (lf 48933166948361) (lf 753700) (lf 48933166948361) (lf 48933166948361)) (lf 70926621122617) (lf 819749701120606252)) (node (node (lf 100617059377319) (lf 1004411577682149384) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191327264458147414166) (lf 15570108490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658034753) (lf 10939727944))) (node (node (node (lf 5033271307) (lf 85769960620060) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 122608834625604) (lf 135802102669479) (lf 135802102669479)) (lf 7047274567) (lf 3457353)) (node (node (lf 5838921751) (lf 11543707692) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 97859890610188) (lf 516143) (lf 516143)) (lf 1974385) (lf 10939924496)) (node (node (lf 221199) (lf 100063611781174) (lf 221199) (lf 221199)) (node (lf 16040714439) (lf 11140628518) (lf 16040714439) (lf 16040714439)) (lf 16980599027) (lf 878304193596047406)) (node (node (lf 57728185999399) (lf 127550328922124) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626206978123) (lf 127550328897604) (lf 67626206978123) (lf 67626206978123)) (lf 3350935) (lf 1135026963804553306)))) (node (node (node (node (lf 1335435) (lf 105562780467216) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 14965882916) (lf 129204361732267) (lf 129204361732267)) (lf 1827031) (lf 3490077)) (node (node (lf 13892706443) (lf 100066832859176) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1099000919121363032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108807751456828358694338600) (lf 3277149)) (node (node (lf 14563844233) (lf 123156980039726) (lf 14563844233) (lf 14563844233)) (node (lf 614467) (lf 101159633616908) (lf 614467) (lf 614467)) (lf 16577880275) (lf 927831143905607708)) (node (node (lf 4362346525) (lf 1008926169741606984) (lf 4362346525) (lf 4362346525)) (node (lf 16309248211) (lf 134152364916786) (lf 16309248211) (lf 16309248211)) (lf 1056879) (lf 16912769148))) (node (node (node (lf 9933226117) (lf 6346436651858344083484) (lf 9933226117) (lf 9933226117)) (node (lf 11142328850567594852366) (lf 93464864309290) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 106994141370981130044981282) (lf 3408175)) (node (node (lf 5570207763) (lf 864783492264230952) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 91268592222216) (lf 1548349) (lf 1548349)) (lf 16846250155) (lf 3285391)) (node (node (lf 6107389979) (lf 113262583201856) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 11140382756) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121147479) (lf 878304193193394216)) (node (node (lf 319523) (lf 122605479125012) (lf 319523) (lf 319523)) (node (lf 48934106488855) (lf 13288128580) (lf 48934106488855) (lf 48934106488855)) (lf 2023615) (lf 1135009371618508858))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 15571083368) (lf 133602945163411) (lf 133602945163411)) (lf 8929278100447367282850) (lf 3547567)) (node (node (lf 1243008891726479364) (lf 1080956277599633448) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139100906021021) (lf 8560117987306438590472) (lf 139100906021021) (lf 139100906021021)) (lf 7584210991) (lf 3219847)) (node (node (lf 51129237020685) (lf 131955757547606) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 108856349327396) (lf 58829979639883) (lf 58829979639883)) (lf 66527500640313) (lf 107213927022636)) (node (node (lf 100617059360903) (lf 1004421473286946824) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777753) (lf 15570108508) (lf 1777753) (lf 1777753)) (lf 17249050865) (lf 981897981551394894))) (node (node (node (lf 93468824289419) (lf 8265105201110486532124) (lf 93468824289419) (lf 93468824289419)) (node (lf 9076653869361651925158) (lf 122610042732612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040927463) (lf 3260747)) (node (node (lf 1761431) (lf 819749698234925100) (lf 1761431) (lf 1761431)) (node (lf 1564847) (lf 127550328438796) (lf 1564847) (lf 1564847)) (lf 1657395039200723048) (lf 927831143100301328)) (node (node (lf 1319063) (lf 8265105217603160948794) (lf 1319063) (lf 1319063)) (node (lf 1843407) (lf 134151559610406) (lf 1843407) (lf 1843407)) (lf 16846315739) (lf 13087752250)) (node (node (lf 57727112224777) (lf 1004400583371014164) (lf 57727112224777) (lf 57727112224777)) (lf 122060489244826) (lf 3326217) (lf 123158389522528))))) (node (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 128105521160329) (lf 1004418175557320724) (lf 128105521160329) (lf 128105521160329)) (lf 68725718605853) (lf 3375377)) (node (node (lf 1171471) (lf 7084324435803647606824) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 972886383981690950) (lf 35737953558569) (lf 35737953558569)) (lf 16040911015) (lf 3490127)) (node (node (lf 14429905047) (lf 981879282807144492) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 11945787404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1974505) (lf 756694358065217564)) (node (node (lf 1269903) (lf 8265105220901695832128) (lf 1269903) (lf 1269903)) (node (lf 1843345) (lf 11409063978) (lf 1843345) (lf 1843345)) (lf 2072701) (lf 13825761358))) (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1004400584578973734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 70925010313249) (lf 3178789)) (node (node (lf 1187857) (lf 117659019165736) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 828737101985054728) (lf 103916399583387) (lf 103916399583387)) (lf 131957033582760) (lf 3473761)) (node (node (lf 14564139145) (lf 1008901980485648430) (lf 14564139145) (lf 14564139145)) (node (lf 1459205866317692932) (lf 91269397528596) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 9224480056519836713138) (lf 981891931620196380)) (node (node (lf 1319069) (lf 1135030259721961544) (lf 1319069) (lf 1319069)) (node (lf 14564352149) (lf 115461069619256) (lf 14564352149) (lf 14564352149)) (lf 2105595) (lf 1008906383028650038))) (node (node (node (lf 4765048839) (lf 7084306414808068325404) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 778308) (lf 131403384938639) (lf 131403384938639)) (lf 1876131) (lf 3309875)) (node (node (lf 10134659219) (lf 9298023796645367906344) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 97865662087176) (lf 68723570860077) (lf 68723570860077)) (lf 16980517093) (lf 3482023)) (node (node (lf 12550627475) (lf 138551351017536) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 12348489764) (lf 48933166964805) (lf 48933166964805)) (lf 16577781975) (lf 1008913530189774888)) (node (node (lf 1466531) (lf 122604673597448) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 15570108484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105473) (lf 1008911880586788928))) (node (node (node (lf 11342520455) (lf 10469965852) (lf 11342520455) (lf 11342520455)) (node (lf 1499191) (lf 1004418177570586674) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 3293509)) (node (node (lf 10537312403) (lf 8264925065921484406828) (lf 10537312403) (lf 10537312403)) (node (lf 864795044787617948) (lf 7969885227341442498568) (lf 864795044787617948) (lf 864795044787617948)) (lf 16175194287) (lf 3441023)) (node (node (lf 103914386186389) (lf 15033368672) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385788735498) (lf 1044953867785797668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 113643749955257345633878072) (lf 1080958479508570156)) (node (node (lf 8486322021408760414342) (lf 1826828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12691900407449987498056) (lf 972880879511175228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 17248821441) (lf 1008923975214694486)))) (node (node (node (node (lf 1335429) (lf 8264898028930557345808) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 1564708) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1826911) (lf 3522833)) (node (node (lf 5301723143) (lf 8855211866882985787432) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719529) (lf 115455096930378) (lf 106115288719529) (lf 106115288719529)) (lf 9076870068535266164902) (lf 3424599)) (node (node (lf 12416376969) (lf 1135001672419442732) (lf 12416376969) (lf 12416376969)) (node (lf 869299194305118368) (lf 13288128524) (lf 869299194305118368) (lf 869299194305118368)) (lf 7852679219) (lf 10940022812)) (node (node (lf 1564823) (lf 981897974504865864) (lf 1564823) (lf 1564823)) (node (lf 50033618214931) (lf 11409260586) (lf 50033618214931) (lf 50033618214931)) (lf 16980598973) (lf 14631329882))) (node (node (node (lf 1409392645) (lf 8265006115321614434320) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 122606687174694) (lf 33538124898341) (lf 33538124898341)) (lf 12987084341976450662432) (lf 3309861)) (node (node (lf 1224996691971784712) (lf 11275272232) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260109995) (lf 747672307484622856) (lf 138001260109995) (lf 138001260109995)) (lf 8255266891) (lf 3162467)) (node (node (lf 972878684649324680) (lf 123157516910646) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1630279) (lf 103364025614356) (lf 1630279) (lf 1630279)) (lf 13724936103172250681444) (lf 1134996726765027356)) (node (node (lf 1319057) (lf 8265123242996786741326) (lf 1319057) (lf 1319057)) (node (lf 14497235092) (lf 134152767569976) (lf 14497235092) (lf 14497235092)) (lf 2105535) (lf 927848738104918074))) (node (node (node (lf 13355786375) (lf 8855193845887406506012) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 1826890) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1892515) (lf 3522875)) (node (node (lf 12013723795) (lf 1080956277062434856) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 108860778528776) (lf 68723839311901) (lf 68723839311901)) (lf 1974445) (lf 3277173)) (node (node (lf 14698373275) (lf 15033172040) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 606244) (lf 48933166964745) (lf 48933166964745)) (lf 66528440393833) (lf 1135014319756378152)) (node (node (lf 1368103) (lf 1004400582565707784) (lf 1368103) (lf 1368103)) (node (lf 135804116164807) (lf 13288308806) (lf 135804116164807) (lf 135804116164807)) (lf 8658067521) (lf 117660831105096))) (node (node (node (lf 756683911430455428) (lf 981870486714122268) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107957927) (lf 101161445703736) (lf 101717107957927) (lf 101717107957927)) (lf 16443580645) (lf 3227975)) (node (node (lf 1220741) (lf 11543314476) (lf 1220741) (lf 1220741)) (node (lf 1135012671898615964) (lf 9932275724) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16040911023) (lf 734172510832263184)) (node (node (lf 103364630364308) (lf 16912449656) (lf 103364630364308) (lf 103364630364308)) (node (lf 12322848423038629232654) (lf 97867675353126) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8255332411) (lf 1135001675037114412)) (node (node (lf 22542605918217) (lf 6375899148) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843417) (lf 9003056046445689634876) (lf 1843417) (lf 1843417)) (lf 3219847) (lf 1008926174237950042)))) (node (node (node (node (lf 1335431) (lf 7084324422609508073488) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 14965833764) (lf 32438747504683) (lf 32438747504683)) (lf 778319) (lf 3326229)) (node (node (lf 11745239183) (lf 7084333443002902364200) (lf 11745239183) (lf 11745239183)) (node (lf 105565532897448) (lf 127550328922186) (lf 105565532897448) (lf 105565532897448)) (lf 62129453998121) (lf 3391835)) (node (node (lf 12416458901) (lf 1080958476622889004) (lf 12416458901) (lf 12416458901)) (node (lf 1153027620231119008) (lf 753676) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846332147) (lf 864780749122306076)) (node (node (lf 8191210140627507527822) (lf 981902372551442504) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698602707) (lf 101167015591986) (lf 14698602707) (lf 14698602707)) (lf 16980549821) (lf 16107724912))) (node (node (node (lf 4630683653) (lf 79172890853392) (lf 4630683653) (lf 4630683653)) (node (lf 12684992683) (lf 1044957720237375526) (lf 12684992683) (lf 12684992683)) (lf 942183) (lf 3162411)) (node (node (lf 87970662170760) (lf 8264961092519480180776) (lf 87970662170760) (lf 87970662170760)) (node (lf 9224227824150620029082) (lf 891787497707962376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056427) (lf 3211625)) (node (node (lf 6107144219) (lf 12483231802) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 127553281785876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980549861) (lf 11275624488)) (node (node (lf 15101075617) (lf 9298167937122211463254) (lf 15101075617) (lf 15101075617)) (node (lf 1761367) (lf 12617220156) (lf 1761367) (lf 1761367)) (lf 2056383) (lf 1008913531397734458))) (node (node (node (lf 13355901063) (lf 774704902646890524) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 1826908) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1990851) (lf 3473729)) (node (node (lf 14161436819) (lf 963862687287787560) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472891) (lf 9127559176) (lf 139101174472891) (lf 139101174472891)) (lf 1135039063198040236) (lf 3449251)) (node (node (lf 51129505521685) (lf 131955220676686) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259970569) (lf 15570108452) (lf 57729259970569) (lf 57729259970569)) (lf 66528306077785) (lf 837764099630121004)) (node (node (lf 127005338443943) (lf 74773166637064) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798002144061571222) (lf 127557442535506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8657969249) (lf 13087211592))) (node (node (node (lf 5033517067) (lf 1134992876326420508) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 6375948356) (lf 135801968418983) (lf 135801968418983)) (lf 7047274535) (lf 3162443)) (node (node (lf 1237139) (lf 138550008840236) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 4563697676) (lf 1581247) (lf 1581247)) (lf 1657395039200723048) (lf 13087408144)) (node (node (lf 188431) (lf 8855401025763917086774) (lf 188431) (lf 188431)) (node (lf 13893165199) (lf 118758396592166) (lf 13893165199) (lf 13893165199)) (lf 16980599019) (lf 12215148598)) (node (node (lf 57727112241161) (lf 81370236092436) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398212635) (lf 1099005860212703300) (lf 51133398212635) (lf 51133398212635)) (lf 3211529) (lf 1135026965952036954)))) (node (node (node (node (lf 1597579) (lf 9664266256) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 6376095780) (lf 102816082649227) (lf 102816082649227)) (lf 1827023) (lf 3522845)) (node (node (lf 11745222791) (lf 102265856147496) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 666607512983797768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131957033582820) (lf 3318163)) (node (node (lf 14564139157) (lf 131953073193006) (lf 14564139157) (lf 14564139157)) (node (lf 680003) (lf 1044936275599491084) (lf 680003) (lf 680003)) (lf 16577880243) (lf 927848736091652124)) (node (node (lf 6509830173) (lf 119854821228616) (lf 6509830173) (lf 6509830173)) (node (lf 14698569875) (lf 103366441533496) (lf 14698569875) (lf 14698569875)) (lf 1007727) (lf 16913031292))) (node (node (node (lf 1105927) (lf 6420223628153316507676) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 14966734898) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892581) (lf 3457327)) (node (node (lf 5570224147) (lf 7896071247040891846696) (lf 5570224147) (lf 5570224147)) (node (lf 35738222026797) (lf 6789149491433807593480) (lf 35738222026797) (lf 35738222026797)) (lf 16980517099) (lf 3375473)) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 828753594659684388) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147447) (lf 92369916067880)) (node (node (lf 352291) (lf 14965833791) (lf 352291) (lf 352291)) (node (lf 47834326425623) (lf 606276) (lf 47834326425623) (lf 47834326425623)) (lf 1958111) (lf 105564055601216))) (node (node (node (lf 40134926016521) (lf 10469572636) (lf 40134926016521) (lf 40134926016521)) (node (lf 837769598262853778) (lf 16375513183) (lf 837769598262853778) (lf 837769598262853778)) (lf 1876069) (lf 3178821)) (node (node (lf 151734483853330) (lf 1134999473396580392) (lf 151734483853330) (lf 151734483853330)) (node (lf 106115557073053) (lf 846751501300236296) (lf 106115557073053) (lf 106115557073053)) (lf 7449960527) (lf 3391869)) (node (node (lf 51131384569877) (lf 14362280022) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519692063694914) (lf 118753161936932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 113643749955258445950943320) (lf 927836092177694764)) (node (node (lf 127005875364007) (lf 1099000913752653832) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287348809) (lf 134155988795496) (lf 53332287348809) (lf 53332287348809)) (lf 17249050849) (lf 1008919577168183374))) (node (node (node (lf 24740957921293) (lf 1080949680529866780) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 6376095812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577798375) (lf 3342667)) (node (node (lf 12282159251) (lf 864785691287486508) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 765703198936973324) (lf 1581121) (lf 1581121)) (lf 202318730371176) (lf 963859940119330832)) (node (node (lf 1319055) (lf 1008911876090298432) (lf 1319055) (lf 1319055)) (node (lf 1974479) (lf 8560118003799113007142) (lf 1974479) (lf 1974479)) (lf 16846315707) (lf 12886237248)) (node (node (lf 57728185999369) (lf 122605479165972) (lf 57728185999369) (lf 57728185999369)) (lf 1126021967331868826) (lf 3244301) (lf 1135030262339436640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715371526736136437776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166412513416) (lf 122605479362580) (lf 101166412513416) (lf 101166412513416)) (lf 68725987057693) (lf 3408145)) (node (node (lf 3154255887) (lf 774711499716657192) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1004421477447696454) (lf 66524816023607) (lf 66524816023607)) (lf 16577781959) (lf 3539279)) (node (node (lf 10134659209) (lf 1008900880974020652) (lf 10134659209) (lf 10134659209)) (node (lf 106115557171361) (lf 12348489740) (lf 106115557171361) (lf 106115557171361)) (lf 2105585) (lf 878294296783290396)) (node (node (lf 1564827) (lf 8855446067257749012544) (lf 1564827) (lf 1564827)) (node (lf 1974417) (lf 108863060230186) (lf 1974417) (lf 1974417)) (lf 14020102025499227422780) (lf 13826023502))) (node (node (node (lf 1409359877) (lf 7084369458605781860368) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 1004403883113906214) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12987084341976450695256) (lf 3195173)) (node (node (lf 9346855575561) (lf 119858042454056) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 846751500762972168) (lf 138001394393259) (lf 138001394393259)) (lf 131957033566376) (lf 3490145)) (node (node (lf 828750302433935496) (lf 95665565270062) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11953940559313576148996) (lf 93468420816916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007157) (lf 1008895937198424092)) (node (node (lf 10805813393) (lf 131949449314376) (lf 10805813393) (lf 10805813393)) (node (lf 16443400341) (lf 118759604551736) (lf 16443400341) (lf 16443400341)) (lf 2105591) (lf 864793393975787578))) (node (node (node (lf 9597689991) (lf 756690504137375772) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 1826884) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925351) (lf 3359035)) (node (node (lf 10403094675) (lf 927833887450136616) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 101164197019656) (lf 68723570860061) (lf 68723570860061)) (lf 1974501) (lf 3506545)) (node (node (lf 14698111123) (lf 13825065032) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 12616957988) (lf 57729259987013) (lf 57729259987013)) (lf 16577781943) (lf 1080971124227833896)) (node (node (lf 88255274378863047984037892) (lf 1004393985495842824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311441748167) (lf 16375513156) (lf 119311441748167) (lf 119311441748167)) (lf 8658067577) (lf 1080969474624847936))) (node (node (node (lf 9731907717) (lf 138548935098396) (lf 9731907717) (lf 9731907717)) (node (lf 31339772796967) (lf 1099000916571226162) (lf 31339772796967) (lf 31339772796967)) (lf 7852564517) (lf 3342661)) (node (node (lf 1220755) (lf 100067101294636) (lf 1220755) (lf 1220755)) (node (lf 1135012671898730668) (lf 8560262102494514708488) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16040943823) (lf 3506559)) (node (node (lf 846764701413228692) (lf 138553498501216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1695823) (lf 127550328897572) (lf 1695823) (lf 1695823)) (lf 2056315) (lf 1080971124496269356)) (node (node (lf 8486322024707295297670) (lf 97862910623756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101272279) (lf 1044938474622844988) (lf 15101272279) (lf 15101272279)) (lf 1157563658807279808) (lf 1008923977362178134)))) (node (node (node (node (lf 1597573) (lf 756683910288834576) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 778276) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 794719) (lf 3178773)) (node (node (lf 5301985295) (lf 774711502937882664) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 122609640030282) (lf 12953526455) (lf 12953526455)) (lf 1908841) (lf 3490135)) (node (node (lf 14563860617) (lf 8265105209906579554348) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231151800) (lf 606220) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986896979) (lf 13087506460)) (node (node (lf 1826967) (lf 1008919572671742024) (lf 1826967) (lf 1826967)) (node (lf 12470512453668972421186) (lf 127554758180906) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 17249050869) (lf 15033720928))) (node (node (node (lf 2483134469) (lf 864770301345923088) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1004418176765280294) (lf 24741897609229) (lf 24741897609229)) (lf 17248821465) (lf 3326245)) (node (node (lf 1224996691971768328) (lf 138549740404776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260109979) (lf 9127100424) (lf 138001260109979) (lf 138001260109979)) (lf 7181262891) (lf 3195235)) (node (node (lf 972878685320429704) (lf 131953610063926) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 47834058006599) (lf 9932668948) (lf 47834058006599) (lf 47834058006599)) (lf 1675405039932162148) (lf 1135014318951071772)) (node (node (lf 1581217) (lf 1008919574282502222) (lf 1581217) (lf 1581217)) (node (lf 134154915823764) (lf 12617023548) (lf 134154915823764) (lf 134154915823764)) (lf 2056439) (lf 963872585778118714))) (node (node (node (lf 11208351879) (lf 756690507358601244) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 14966997074) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990891) (lf 3350935)) (node (node (lf 14161207443) (lf 92367030386728) (lf 14161207443) (lf 14161207443)) (node (lf 68723570745373) (lf 9127411720) (lf 68723570745373) (lf 68723570745373)) (lf 2072805) (lf 3309941)) (node (node (lf 8043618171440365453450) (lf 16107044936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 14093533220) (lf 57729259986953) (lf 57729259986953)) (lf 66528440393785) (lf 11544059948)) (node (node (lf 30239724216359) (lf 1004403881100640264) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804116066455) (lf 127556637229126) (lf 135804116066455) (lf 135804116066455)) (lf 8658034801) (lf 123156241842248))) (node (node (node (lf 1138699) (lf 1008892084880998428) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 1004418177973239864) (lf 135802102669491) (lf 135802102669491)) (lf 2007269) (lf 3342663)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 91262015537164) (lf 532543) (lf 532543)) (lf 16040714415) (lf 756694357259911184)) (node (node (lf 103364831715476) (lf 864791188845625398) (lf 103364831715476) (lf 103364831715476)) (node (lf 12322920488879339945998) (lf 101166210285606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255266907) (lf 11678277678)) (node (node (lf 57727112241189) (lf 6375948300) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794139) (lf 972886377069330500) (lf 1794139) (lf 1794139)) (lf 3285391) (lf 1008926176385433690)))) (node (node (node (node (lf 1597575) (lf 774698305577123856) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 122608834625572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1843423) (lf 3391773)) (node (node (lf 13892722831) (lf 783718698971414568) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 134155384815690) (lf 1531963) (lf 1531963)) (lf 66527500509225) (lf 3178845)) (node (node (lf 14563942549) (lf 105564793733166) (lf 14563942549) (lf 14563942549)) (node (lf 565315) (lf 15570108428) (lf 565315) (lf 565315)) (lf 16443662547) (lf 89620667236380)) (node (node (lf 1318945) (lf 1008923970718318664) (lf 1318945) (lf 1318945)) (node (lf 16309215443) (lf 11945934898) (lf 16309215443) (lf 16309215443)) (lf 1153060609606975676) (lf 1335416))) (node (node (node (lf 4630814725) (lf 1134986279256653840) (lf 4630814725) (lf 4630814725)) (node (lf 12617883818) (lf 1099000915765919782) (lf 12617883818) (lf 12617883818)) (lf 942187) (lf 3326251)) (node (node (lf 1204243) (lf 8855256902879259574312) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 972852292208590856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925291) (lf 3309929)) (node (node (lf 3959644179) (lf 138550948364346) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 134150351650836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 138554908754148) (lf 13087604776)) (node (node (lf 1335331) (lf 1080987063925211232) (lf 1335331) (lf 1335331)) (node (lf 48934106587207) (lf 127555966140476) (lf 48934106587207) (lf 48934106587207)) (lf 2023663) (lf 1080966176089964602))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 15570108479) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990819) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 8855446054063609479208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399599773) (lf 127552476479496) (lf 103916399599773) (lf 103916399599773)) (lf 1957999) (lf 3539321)) (node (node (lf 51129505521677) (lf 13825409102) (lf 51129505521677) (lf 51129505521677)) (node (lf 57730333745161) (lf 16375513124) (lf 57730333745161) (lf 57730333745161)) (lf 66528306077753) (lf 864785697394393132)) (node (node (lf 100616656707719) (lf 122604673908744) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076798002144061472918) (lf 127557845188696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8657969217) (lf 138549404860488))) (node (node (node (lf 11476787339) (lf 7896134290838605381660) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 14965882948) (lf 135801968320663) (lf 135801968320663)) (lf 7986798663) (lf 3195211)) (node (node (lf 1237127) (lf 7084369473998944649260) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 108856349065228) (lf 1564859) (lf 1564859)) (lf 202317723713640) (lf 837759150552727568)) (node (node (lf 86441664369572614215221262) (lf 981884782378696758) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714383) (lf 11140825126) (lf 16040714383) (lf 16040714383)) (lf 16980599003) (lf 13087719478)) (node (node (lf 31338833158153) (lf 1004393986301149204) (lf 31338833158153) (lf 31338833158153)) (node (lf 104576584825608357357961242) (lf 8560262136579375169606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681) (lf 1080987066810892384)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 134155384815652) (lf 129205167055019) (lf 129205167055019)) (lf 1843297) (lf 3440927)) (node (node (lf 13892706439) (lf 105564391079976) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 74769206706184) (lf 103916399648939) (lf 103916399648939)) (lf 1080992019110461608) (lf 3375457)) (node (node (lf 12416458889) (lf 11677925422) (lf 12416458889) (lf 12416458889)) (node (lf 1630403) (lf 9932406804) (lf 1630403) (lf 1630403)) (lf 16846315731) (lf 963859940924637212)) (node (node (lf 4362346513) (lf 1135026961187029064) (lf 4362346513) (lf 4362346513)) (node (lf 16309182611) (lf 12348588088) (lf 16309182611) (lf 16309182611)) (lf 974959) (lf 837769597188259894))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 12819300408) (lf 96218744414351) (lf 96218744414351)) (lf 1925349) (lf 3506479)) (node (node (lf 3422773267) (lf 8265006128515753967656) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026781) (lf 8560036922513145774088) (lf 35738222026781) (lf 35738222026781)) (lf 1974507) (lf 3408241)) (node (node (lf 10537361547) (lf 123158187999296) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 1044926379994693668) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986667575) (lf 107213658587176)) (node (node (lf 417827) (lf 14965882943) (lf 417827) (lf 417827)) (node (lf 65426780905495) (lf 14093533252) (lf 65426780905495) (lf 65426780905495)) (lf 1958079) (lf 927847087293972544))) (node (node (node (lf 79791760605864921497911300) (lf 119857237147676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089973376620322978) (lf 16376389748) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7852597349) (lf 3195205)) (node (node (lf 151734014066692) (lf 95669054717996) (lf 151734014066692) (lf 151734014066692)) (node (lf 139101174472877) (lf 7969840191345168711688) (lf 139101174472877) (lf 139101174472877)) (lf 7449927759) (lf 3416479)) (node (node (lf 51131384569869) (lf 123159932829786) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175256455500754599946) (lf 127550328700964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 113643749955258445950812216) (lf 963864889196724268)) (node (node (lf 6715398561535624495238) (lf 93464864047116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 66526963769431) (lf 7969840217733447778360) (lf 66526963769431) (lf 66526963769431)) (lf 17249050817) (lf 1008919579315667022))) (node (node (node (lf 9887580933094851559428) (lf 94569274638376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 134155384815684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257863) (lf 3359055)) (node (node (lf 14429642899) (lf 8265006130714777223212) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 11140382732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175194345) (lf 981874338628845584)) (node (node (lf 1564833) (lf 1080969471201968192) (lf 1564833) (lf 1564833)) (node (lf 1695889) (lf 97867943788586) (lf 1695889) (lf 1695889)) (lf 16846250203) (lf 13087801408)) (node (node (lf 101716168335497) (lf 1004411578487455764) (lf 101716168335497) (lf 101716168335497)) (lf 137453853434010) (lf 3260685) (lf 1135030264486920288))))))
set_option maxRecDepth 524288 in
private def p20142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a12305c6a90c15001e32780068c5f193c31746038c9e180a2fdc64f0bf5180634e86008d871b1436146838d8a1a0a339c6c50ce518f6362863c8d1b1b5434646718daa19c235dc6df0db91a5636f86948c931b7c32446ad8dc61ab233fc6e30cfd191e37186468d731aec366469b8d761a6a349c6bb0d251a6636886988cf31b4433c45fd8da217f2311c6d90c4517a636c85e88d131b6434445a38dd2168a358c6e70b451abe37285a28d5b1b842d144b18d7212c221dc6af0875188e356843a8c431ac421d41778c4205da30fc62302ed17c630f8176800f17c400345e98bd2001a14dc2f105350a76178829c87ef10441fb43c188260f021e1c41307850f1620983c486db10541b64371882a0dc21afc31b06bd0d8e18d836286bb0c6c1ae4393863a0e4a214c40f0851109e20784269667068c59942b385ee0aca64ac2f519290c560da8314993b070464e4c878836321a64bc2f7192d31860d08c60988317646204c83895e320a62dc52318b530a618b8c28997306ac2184c3f85e230fa61ac3191869311e20c8c4698370bec60d424985f60922127c2fb049d0de620e83788443070c110422583860892111c1c304450fe620c83f8980f0714603427b85f209ea13fc2f904fd0a0617c828085730bdc15c42b185ee0ac20f2c1c103c907860e081e083cf07040f342278386089a12ec1c504b909860e2826087430c841d041df8382077a1a0c31f06810f6620d83d887af106c1eb43d588360f5213cc2f904f109f617c827c98130bdc604425f838a097a131c1c504c508a60e1822886870c7c1a1433f863e0cfa19dc31f06750cf618f833c87a3106c1e843d388360f4a187c2f5061d0c4617a8310861b0bd418643fd88320ff21fdc41907f50ffe20c83fe994b0c7c65c445988b23292634c1a918d1309620d8c24987b071461e4c2d85f230b2321c0b904aa190c070424b83be0794242824a9993064c2e14cc7817632a2309c69d0c26037a662c4490a6d1a3e354868e9833306412a4cc38282059a660c0b9195132fe0d48312997b06bc18946cf98fa1b3a65dc5c3048a065265cc05709160d0a65bc09d0132008a194c31706512cce20785d9085105665998bb502b22c5265ac14b0122065230ec46b094505860ce86ab02c2196c30e4ca78346329a659c1ad024d0ace2bc82b2885b103c2164cb18902128a657c2f901f209e2656c6a30da71b543694cab8902127a654c317006a037c63b8328994f103c2ec842918860c0a652c44b002e079215ac2f70569328e0bc8183024d18de3278636994306040c78126993f326c64ec04b03c9326e24484850b8509560df8254993306940934c978af20ad264ac5df06211ade24d80610d6e17e634e85f8992706b40974c9181f209fa33bc1c10902078231cc6770c71323e043823c856f0bdc15b4c8d85ee15e415b4c8b828205aa126c2fb0499322617a81a906192fde230849a97e30924276c4ed09d2116a5f7cbf717e20d3c5f74bf786aa0d245fb43158bca0c52643c0fb07a932160bc81830251320e0de8075042d199634e8664990305e40c1812e98ff308406f4c7d8d3a184a63dc46f0b2a14da63cc31702b630a461c8c778cce1856327861498eb111c22485829817122c6054c7385ea17940da831098e3136c3528c6f8d8a1b0c27c4c6d8bca06d41894c6b89b60bcc043823a98d30b84633c5df0625319626d84f898c717341804c61881e17542154c5f83660c4a62ec50d0172037c12a86438c1e04c636c8642825b04b40bd813098b703541d045f58bea197a620c2ef18810c9e015832684b7008c07e825b04f903fe20d80ff004604f40ca4c598dc618e262bc6a10c2f1b7c30b4c55835e314e07d812e98a3175420784d906e213ec2bac6770cfd15ce2ba857308b5078e0e081e2981707046054c4f85ea0c52626c1730155312e26d84fa9893136c0e7823c988f15ec1cd83fc988b103c0d18c410856310e32b86a78d521a9a620c1a3060930fe2b8813b053510c620b8430987b148c06a8260987702540b7c1b3016905b60b6817902dd30e605c80e0986f118c0e44c3588f2011419b46db8c4e17d636d85f498670104030461183f62ffa2f7c6630bde184406d4c31854a0652617c5ef0d9a14c2616c549020a09f233ac6750db219720e3c031037a08bc23481c69857044c08381949853119401a832a984f02ec0704c258a9204141ea4c2381c230863158c1f8d76184260ec17d02f609342db827e9837139412640c7822a04240ca40c5818e03140ca4c198c861b643654c1785f6092a602c41d09de0de2319c1c5180917ce2f98632982b168c27d86e10cef1b8c35e46698db219d22f5c5eb0cd118d636c86348cd719ac33b46b581f60652345c5ef0d1517b62f686b48cd717b4335424785f6091a318c6d90c61304e35286098d8a182207fc0ff0206008a07ec10101fa008a608c0f701ea008a189c2f50625303e2bb814307f9303604380ac9817015c0f24c0985a606a4189430385de0c0a603c0c904c13016064851904c1300e0bd818302d530060be818502d52b961a3835506a22b925ffc1b9038d2ff60e0844904b2079a575c5ad0b4a050415a4aab809e014c0ca4a9d852203e40964325862e0c92013c027153a00940148aea953b009c555802f1539009e013802d00662a7a5fdc1a30601) (ReplayFast.packedGroup 6 0x2144b28d2b05da345c4b48d398bc617121fec58107f917160d785c49a2f0aec20385cb1a2d33e60ce807d18c233e435281730c1202aa69bc2bb19ed34d61ee832f0a7e03cc1e24d2b90ca25b40428965080e067469582bb19ee250a699c91f1a630254697c06b1a5b06b405a4d2b85a224d42b584070b96067415d8c4c9a5303e413e4085810a0e0c4b44085815e021469082ec810b25b42e488650576348c4a182e903360e144118d0f0cae1954305864f0d860214693c37b12a2255c26c8d2581120dc41a784fa9a4702bc690c5e5036a171268fc0871a3b0c0c68280aa9a1b136c6864d1b8432305a686cd0f1a131b2427c4ce1829a0ffa2e2c293189d15d609d8571053902be2ba84c9015d15d6684857512ca17144a181a312da02bc45682bb1a0233dc32b84010c1625840a18ce119de208a670c1a719c134262ba89650b8a250c0d1896d05762194683c40719ed33ce0be818b02511afe02581e28b8b15d44b2896d0b9602bc45685c51046068435f886503520df44a8895700ba022405686090d4a10ac64fc40112c203ac0a18168989b319421546bf8aea25940d085cb0576101c21586a10d4a185c30486bf00fa327a35fcc4d02c517161c380ae8aeb0e0c057c8ad057625a405785c51a0e25942ba8cf3128515d62ba8d0712ca02bc2d285c512d222b415d85df05a625b449a856b12a2125427b86bf0d76161c200896119fb050c1ff45759a0e259405785a50b8a25a415d8865033a15d44a18d0f0cae1a9c4a88cf7085a100c1ee8cfd12c115d6683896510ca067405785c512d2177c4b684070aea10aa683c0af0b8a22b415d85e5128625441c2837b1046255c0cf805d1a0d15d615d8d0c815f22b415d89690aea02bc17089431a12175c4b28cf3834633cc1814d1992ca33dc216840312c2344e2bb83f9072a25741ee89509a2316541d940af857625a44568865015e250c6878cf38caa1b0c4a88671892a13da057c865115a25a42ba82bb05be0b5447989350266344c4b285d5033a33cc411807d19f2100c4b0857712a2125402e80af0ce2344267cc19d19f133ce4b488ad0aea344c4b28951033a175466c86c70d4e10ac679840312c1344e4a884951a2a182c36384f68aeb25a445682bb12da344c68c89650aea250c0d18cdf99ce33da2bac8ad12d225b42ba8d131a3225942e482bb05ba0b4c47989350ad61b6448f8951092a13dc36386bd0d7e182c32386bb0b0e10044b0814319be208c0d0805d015a02bc0b9822f0539337e0d48c3b02d2046462746d98ad61b6426d82150d7a31643238cdf042d34662e481ab08620e141bd882312ae254426c849509ea1b1c32783eb19d62572689c96912da172415d88651a2625942038d17833a34342154c9f993e23ca68ac3851046066402e8cda9a2721944b4896d0b9222b41c2882312a2125402e819906f6336c688c9570c16136436384fa8b37049462744fd829a16041ff44f789fa166c27b4d0f8336342a686c6a10d4a1aec36185870b3a13e2685c5d7060533be4a8805d015a02246774cd986fe33644a84d09870a0e0c1bd8951104625a44ab805d033e175c683c089060602b4682c60b0cad340e04a8c169a03176418146718baa0ffc1fc8185072a25741ee842d0d461a9433886c306b213ec19684d706f115d62ba84c9115a15d4267896912a2129c24a8b5499e715dc6798cff87ba33f64ae839507f133ee0ad8b3499f3318462b816299a702546694cf78bb20c0c67acc43085533ce1c3837f12d2255c24a85d509b2333c27d4cf188da128a677c37d12ad33b62bb83fe99d70dec1c1895712d20224674c4d9065e0dc2364c6590d91333e66a842c8aeb2d4c667896d0aea2594673c40112c233960a18ce3834a338607581688aeb333c4a8896d115a06ac21883eb12ba0e0c1c2837b12d2208c4ab85c9092a1364044832f09f615d41b84cdf82e60a7266ec04900d9333e4b68865199e2d4a66dc0ad01120dec4ab40858cb602b448f80850112086460b84ef12ad33664ab849509b213ea66bc42b19ab1a9c3634cd389ca305a668c4ef182d333e2038965199b0fb4665c1b1086132ee1f68430996b138411e4c9f8d421aec15d82d1126a32462b585868c33182430c468b8d16198a1fbc56907ed323e07583b298f3062c0974c658b0e318e35d86a08c6f07d45aa431585ea0c52310c6370c413176356869e988b06a46274049808e01240ca4c3988d6127a61bc1af189d30760bb86b08c1b02ac27c860d0d912fee04480ac97e32d242328b568dd31394124464d8c9a1aaa373c0d50a46098a372c2fb1975096e17c825a8497070412546e385f23242370c2fb17e11b7e0e08c9e8dbb06fc62e46d98b92319236ac2ef18891b4620c8cb48d9b0bcc64746c585de318a193c317064d1aa601a8c788d3b05fc60e4685837230da182c035187108ee1778304842f0bcc11d41bd837a085a1b2c31b06c9196e0cf8c0c8857103c215433786320cda0e8c1bb03a108f6179823c86c30c6c1b041c9837207220e5c1b90395095e0df825687230bbc5fd430185de0c0217fc2ef05fd0c8e18b832286570c5c195431d863a0e42199c31906650cd618c8334871f0c741c7436f882a0dba30fc65b0c3d196632d86588c9b196c32646418cb61902306c65b0c1905de35481768c371aa430d464f8d52)) (q (ReplayFast.packedGroup 6 0x8a6b5c13f027a258603389609a0b341411d4d698a8e0a026b3c5cb080210aa479c1a111e535960d0842c9ac7093427485a91811358620381629abf2f3c1a48bc49abb07dc5aa4d5b958e2eac0fd8b448b3f1a8c35286d30d86158c27ac59f09e9356624888d69aaf04141ec4d558ad23132069c53b0abd033e06980cf0329354e1ca83d09aa30bdc0a08194856f050415b4d4f81d604a26a6c22f14192e0e5a38b09045e2e0a680c2bd0aeb08542ba429d842a0af42b8813b1a020a7432486529a9712dc1124d498346340269dc19f18d6175c62c8651047531be2b88c6e894f1ab469d44a5894a10f42534d479a26304c0554d4181ce03b40114d3f872a0f52695c46f0a6d33fe2778cfe9a3712ec11345878ad2161a341c6830d490b5e16b8c8a9a2f04141eb4d1581f60f5a65cc3ed197131362e58c4c9a0f0c841fd4cff81420932637c21518d631bc14e4cf78306338a673c14b07fd18362e4819900fa1832340cce70d011a1e30f868699c3051c0ca4cd9851a313c2d385a919b131be324863a8b3b172c6308c650d4a16746374cd183a6092412385b719a133660e9824d19a3062c13f4c9f8916015c1a0429b826e0a6a631c2d11a35314610c896d814233424b4c6030ccd197e2f6865e809300e4024802292cb318c214495d890e0d024abc61702c525460d18cf692873384110461b8606058c30d865691e7022405548238bc632f2042c823070e0212456c5e318bd02164118385010921960998cfe884f18e427c4197827a04fc011408592ca25a44798171032e06740d188651286208c1bf895712a217540428c8918d20c4c149896d0b4e22b464f849519b23144363832d065e1a9c4ae842701f60f6c1eb48f391e6259267fc2c71a5523ce68388f292c3018c01148f392d221944118951010a34544798d1712da319c4a182c919ee100c67f896098cf06cc6334d17880e0b3c5da4d1592d221940428d151286345c20382cd1769345641188650baa021462f81b30bbe0c344b68d130d4a1b0c66c8d149a771af427c4d378a82170a699c4e106dd147628e85c29a4f178c189421789c2085a68ac2931159208e4118d07810a33be075816c99d7195c353842c99b7021c26d860c923f021c05548239046219468388ad123e336c4a889430bca06d468a86050cfe33ac4ae83eb0861247e4b288651a0e208c0cc891f19de18243528d13099225b2689c4070b9610aa677ccef1159247e4b288651a0e208c0428969123e25b449a8d27128524d62ef8cbc923f17544568199010a101c689842b12862ed416782c711e624d4699891f1a3732f410c85a50b520adc0c28d1a9a671a9436186090d3e316404384db18961b340fa80ac9a0f208c0428d0719b631b44a14cdb870625a40cc85d719b6342c16482cd11e6345e269896c9a270b3468b4d0792ca208c68989431a0e25b42648d279a4e0b2426988f29a4f208c4b489650bb2066467b8d0b0806195c4b086a71a4e10b2683c199059a341a689c1af1a2534be2d882b69a5715ac14e4d13810a0a4c18640af896e088a042c085070e02ba35ac41b0d6902be68980ae9a470c0c2c386bb0ca5344e1c180848ce719cc3524cfd81d2039401140af904602bc4b24797842a0a72057c0af128617640d082bb0f2e3402057c0851a7202ba673c68d0789337e1f58c52810b337c4b48085057633f417083851286208c2eb819f19cd33f666f8cfd070a208a67eccdf015e33f40cf8d21128533f64b4896d0b92337c15d8cfd1a46337a67ec94319cf342c66dc6550d86195c327860b19b5337e4b489650baa021466f82e11286068c15d8d0b0f2f195c353879708591e662bb8cfc8f2f0f6c04280af0f321e5c0758ce3027a04fc642806900ca008a66fc96d12ca25a466f80851a26339c4a181a31a6d344e04282dd11e60b4c49a80af05761b646994ccf999e13e266fc96d12d2259404282bb104606846898cdf1285349e4a883db12ca34ac1ee85af12ba0e546434d13810a02bc15d82d3126a15ac632840112c2050c2e28d0f8b4a0ffa632c5d518ca318267cc07d1a81021667c8d3f010a25a41c38cf889d3091c12684e9044d0216432819d010a0aec689894319ee100c68789609a27351c432819d010a0aec2ef894319ee100c697896099f3344c4b48cf91a75344e4118cf912ca0aec6898d271285344e0428cf912ca17746a34cf9904633e44b4837d12ae02240428cf912d2176c4328d1311e601f40cc80af057602ac30486551a0217144a14cf990ca344c4798085057633e420189610aee352467082e49a93219415d8d1311e633e420189611a5e351e2e280ae9a8b11a401b83230392350e31786669a83021c10a80ab18d631643024d2f810a219415d85df1a1e250a68cc06b035a34bc0c581269a2734646898d3b87062592689c08505be250c2ec886503360aec6808cf70cae100c35389611a2610b268ccd191a7634fe1c289649a77219404282df12d234ec201896112860aec687c95119ff175c0cd8d0f0cae1a9c67f842c9a7b023c1b84d3b9286066c69b4d1992d2021416f89430576208c68c8d2790ca343c32a86c30cae193c30585d70336336e6938cda9a330aec4b48865010a0b7c4a18d0f0cae1a9c2eb819b1a3133fe2bb8cfe9a5733fc4b24d0d8bae343268bc19b1a0d02164b68865015e) (q (ReplayFast.packedGroup 6 0x197433386890c06099c4df8a970842275c1aa80710726001400180bd018205c426e807f0152029c02f81fb143502a6343836e80ff00c40ab80a900fd05c620c841d131901c61aa803108c20cac32e85eb083610740388dbb1506329451681f51ae101c62b78355137e00c4230832b0cba199c21c831707b610340b88423071a0da404580710775108e20b841b132d0da620d841d071a0da40038a83007e3294516417189ba15bc01884610656198c35c8437080214b42a685510d5a1ac434f842302e210b2211c64f06dd108608d81ba87771374258431d886e10cc18e4369871a0cc42f4426794aa252c0dd8a470062296c230832b0cba1a2421b83f10726000c1338a1f06d2046c4ee43698cce17ec018836884cf10dc52a81bb148e00c452d84610656197434483f10726000c33186b904ce046c29784610656199c2fd8557023a273c1b4c35503f60182133c1bb023629540dd8a4714b60fc420c89c506aa26742ab811d142506ee52a894b14b6106c20e843514ee29fc53d855507760da4514826707e206ec53c834b1b8e29cc224833a84cf28a40c7841b0b7210643f883ab18b6298c140811912ee099c53441bb88ea06ec2aa845f06360fc453c8dc710f2142421d85ed093607bc50a436994fe29ec2aa89bd083610746528a730696105c20d840d083210741b443bb94b629fc53d8555137a105c20d840d083210744e8802506ae1adc5148ca514e60da64c889a3133a26641b58369084610841fa83f307760ee460e46b794f60d5c53f855508be11d435b44359296295452d8a67086a15545294435886a26ba533ca5b14e211d42398a6694e3296c54d83510062118419586670bf626bc2ad8a710756371c2248a8b143e04644ee81fb18652a2e20d841d06762a2a21ac461086a11d42398a6700620cac6d7866294cf106c20e8a37194a2a2a4d7c03108c20c5c20d84191bba2a5c54d8351065619743348a9907560c8462d8a67037e188c4ce8879882e10741ad89af080603ac43c4dc7883610646e34a998836106421b85090cd6371c54c4ddd8062118419586630d720eac230841b0832032c1d085090a5d1ade01f81f50d6d376e25b84d489630dbc32784b09297252c4fc40c387e2030a6ecc03106561974334866b149d293606482629297296c1d383a90832291c5278a4d14a629541a883f1129536862348da09baf011423c83349bab32b42b1408d883610746e1408b811602342f44dd3883610646e24a89806e2a226e8c1ed1ae11b3e3678530842f023c10b4dcf9b8a0ec26e6c4c90711261662789849b9702d41c44dc999aa13ea6e3c0cb074137161908c5a9b87013419e4d238b9a15a4691465f8382082224cc65f0931370621b83928bff307c2ff431d863a000c19b41cb8466072a6dfc57707f136f60918111032936ee239834f00820cd26dcc26d03c936de239834f093536d613682609aaf15246ab4da1806e072a554c02f00522aa2345c68b0655199631686651b2f00dc234832a949304a4102812a8cef290c506867708d2292233bca0d148611a401b867705f20bd40e481e905290956233850d0392095409886248c37066c30d40c3818614441c94bf78cee072a36bc6590dad29265248a21806e2882524ca490be92a2633b8bfe950b11ac6414a4983d628fa510c67703910c9e1aa83268cef365c316466b80e60fc41b145f58bea2784510822b1b3a28341178a388beb19ac50685f508c6072c3358a0d0bea118c5108da10c5a199433b8a42938736d4316467786520d1c524466b941a00bc4f045f58bea29622fcc66b06c117d617c8a2105f619dc101818d02fe080409382f914420bec33b8203139217d4506846705f2288417d867703d200a40e48a0d0052288417c82fb0902079c01e867703d2368431685f91b6e290a2faca4314420be417d8677040627245108da10bea0d241a98a8507522a222faca0d08d20be451082fb0cee080c2fa848103ce00f40f48bf68beb00dc01589c280bf00ac19485f500bd36de03083491491320e282849c8c4312bc3108c828c6b17ec61941bd8c6a06f26cec2f705f20bec1118d9d044136d62fc8c329b67079c02582109b63198c2868daf8d7214ba313c0370c4e07226d6c557010936ae22785369b4f01045fbcda70651189e31385ed17ed36a612f825d0892004c0f3408180e202026d3c6670bf601826d2c4af06c1365622f8d949b47119c0e446db8db60182610c0b9184136562868d949b430be417d8d9f8916015c0f34d9d888e00440f3460180e618026cdc04d0681366603a84af06c5365e332832a9b2b155429746018c5a18040414d938c82168a6c8c2f705f602ba309c50d0172184c14480df0d9e14ba49bc2bf126d18a603880828bfb17f43144d8f90b6216416088669843037c610868498ff00cc63f4bf7868e11cc5fb4d8d88fe0d026c5c51101860c7263fcc7f039119160e5852f0d7218aa309c2550c2619126c4c50d0a5d361e17c82fb1b0b012c0ef4d8385e215ac356493392720b044994d818bae34760cf8d1c9aff00dc1918d4317fd35f60e181c104911476290851c8437305c126821b03aa116a6bdc1b101f610c42d383d69af314ec1f0855c9a67023c6994d7781f604a26bac1a702d535ce0d7830c9ae300fc01580611adf17d419243fd829a0ff26b6c0910126) (ReplayFast.packedGroup 6 0x78a54bc149044924462d885b704b20a040c182b887370e6c1fc476b896613522b2c1c1038a09ea23dc47b09391086275842087a30fa42b2410387ce040a1cbc76b08b5040e1cb83d507a2040c19f476b86420c7c1e8469d838a0c84291845a851b0a3466c81d30d391da63b4876b08b5243e487891307ba2442487c3e307c2243a446c491092e22322ccc1c3038226622b2c397190d15862b285990ac1259603b822486e3023c079c0f306e114fe4b28c9086e30cbc29f8370951f0a7c1114a8b8ba210b2215c105050105860b0842a8d03315c21443718d020dc24ebc407059a275a1c8c5d919ea0e42541c5d5085929de0ba837094372fbc50d4a7193f60652534c0370655299e068819494cb041413f41c9806e0722505c0d114151a560cd82cd0d8917f634a8652810300bc04085fd17fd293e1f68392946f0f9c1c94a35867e027412348b791820a1c45b4a338dce0a02518c13f02920baa516c5d11379289e0a682b8944b015c0f1427180a609c236bc5a90b890c0618086d70ac5286e5738ae515c527ee0c289fb048d284e0a6814305d50f2e02a83cb0681282e150826294130a4c252427184e20792501ca0314122acc1a28ab494130d341a98b5a939f068c4e74a0786e6015c19f4a0587d63452501cab716ba0d245b146738ce610b24fdc2a500f213a24fbc32f078927960d183e3139d27760c580b493af2ccc6218390939f17646758390939306cc62749bf8ae231724dec3e31377375421649af995a10b2360c6d30d81266604a82469297252c446499182f2061405a42578262095a4c6c50d12ef02e412b449989320ca24b4c8c5059e21124a5c88f0922221a43cc011044921de12082228c430c6c310421b89da086a12dc45504b51fc62008d548dbf11a46bf46d98066308236ac19d1ac11ade16286d88d5f067c68f46919b0e1b7a21cc0d1087110ce0ce843286d3100c1b4468f80660722343c031065519ae1798c48817b11a405e456f840615ba319c5e3189d075e08081d6811b00a40464627806e2aa2311c3eb1af5187e0ce8d128c2306c466f43918bb20e422f6c419181d000e0018a348bd3050415c432788c20c9a1c6c469071915ce2a48d168adf11b4658455188f611f42e1454d880e3192297c1a51a9d14b622584430939144602a833c89cf060c0bd816889bb01440ca41d783ae09fa258c1fd1ab9126e05c80be88e717d40f689c88877326c55581e4887306240c3851d04c510de20e8097032910d60e0831f091615ca219c4030851034e1ef80d2884b136404486570caa182c32786c31a4a02b2211c2df18cd1086273845a8787176436a43bb811213641b84393836a1794218438d806e2fda1b7c1ad0da2258420c8ce0862306a41884369826a0da21b5c1a11acd0da60ce816281a717440694363882e10644cd886d080e267a1adc59505d901c62478157148e11840388267015232a405b80bb063a293a198c0bb0172299218ec41b08320c6628b83a081e3146429b40bf8066308c0e44071948e02fc08e89f904ce00d41a384610652199c2fd8a11024a03c403840bf817e29040fc8a10817f099c1a38461017e27e401a83290cce18bc0e48a10817f0d1c23080bf0646199c2fd811b138a00ac61940bf868e118401b83290cce17ec08d80719866272a001c31900e2000c05f8a308633000c518807113f2282c2318267146e047451381f90aae189c51440c187e23704335407184ce28a4230834714520d8c65440039452099c1a583db037611841ad800313f2282c0dc80c1145e0e9c519833100e1030618c83b7065219742f58689063a0cdc31180410a1614444e38a3701822892001c00314650d8e20d8419017602e45178dc51449000e1ad82670696118419486670c2a19742f581bb082e106c20c8363132a265c19b84030006036a1b1c2670696118420d8419076e28bc1908c5b198228921adc03714150cd605c850d18323652198ca370aaa28c2133c41b083a292c6528a22837711cc23881ba837f04744fc40df8066037a0ddca4b0836107419d417183fe32720abc03f13c903c60fd89ca8183063c2dc8633023209fa05fc3a913f102f601b832881530d2c1a38a7a814f25a4041408d88c6184202fc4b7044d010e2798388807f296c20d841d1296017c5018a0908be27f4018832b0cce17ec1d9804313fe329404689f7138200fc1aa81f500c1010e5048a0713fa117c018832b0cba19a40398181031205a41ed804306c612b42558439086e0d7c18d841b08320d1c1b580a9132a117c018832b0cba0cc405385e881530e2c1d840a781e2117c018832b0cc61a6c35c89bb0836103420c8a050642316c4fd80bf014e14ec29740a787861a44346861f0d5e055c212840a8087029c22f80310656198c35c865d0bd60c6c4dd841b081a10641f883f3140a0c8462d89fb037e14346c4854d0aa2188c255835b0d621a3c05483c107860d1c02183348153105c20d841d1356100c43b40a78836107423a847313ee32944ff407f90e6100c4d14071882e10644ce89a3080603ac439405f94aa252c52d81bb074a291c18b84610062017c0388a8f152e142c195865d00fe188c0dc8a1a80ff106c20e847508e628b46528a8280e3296c23083a51bb1017e0dd805f074a293a02fc43714aa252c0dd8a470062296c230840d0656)))) (q (q (ReplayFast.packedGroup 6 0x15ee2bd83fe828f051c011457b8af615fc22d4d4388ca1a1a69ec47d0a82116a33dc15b0cf6349634d840a86cb19d41944075882a104403a84af06c9142e20a84111a490e3e20884130a160e3a692c07306bd346e0ad840a8d2f0d7c33486968197032c011430f8bbe0c3a649c06319250e460d183909a0b015c6824aab9556079a682c48b067d333e2a283d6854f0a9c68d451589ca306c28a82489973147412f4acd868a2b32322c4670c89147e28f851b0b85145604c82268a27145428985c2996b0804658416383320b3c03e8162873715ec1cd4c5d8af20ae2625c08f19692fbe27081cf0d9919ae235849c8c73068c5f7455d833e341405644f58baa359209fc4930b9e021c62586390cd504f62e78d650d461a9436986c309ea157207fcc1915a62f5c1aa8bc081d306ac67d813d01f60fac3118ce3030e04fc1bd88e901d203fc2974c1998320d5c1a88aca81ff0c7c026806901fd03a60d5813d07d610c42d38393082e33ec07d8d510c460e1465c8a33052a184409580e9199d234e62e81f391a607e40f98b3a9a3f04941a547d186761f4468bc4870b85344e2a8849c9a170504671413d827a0fb40d580eb1a1104f667d8d0b027a050c1f680eb0631342e0d5841702d230ac08d85ad08613426642816899f706146714cf5993e093427787d081cb03a407282fb196e065409f8cfc99d7235439e4cb99972293c0758ce30b5217740b681850282305c11a82e699c31244455424f8382093a66fc19f13110c661d9831907590c0e0cf8302884b067c2eb8425060508f620a82f309c2364c11e4207840e3366240849c91d3113447449f791da24e416589528eb714ec1f089f68eb31d643ad802299af112453b4cd5887a111c26a4c5d975631745a24ccf809a01b2656cbc306aa2b5262fc2dd18bd2a0e2e78a82946704142b98c2512e628ca654c5d3034631041f18cea994b03e414042ff80e2296a071c5d71a120bfa06ec0bb18fd0006071800101b92cb610084a482bf056c0af8b2c992333ec58b4c6597b62f341a38bc297432c5c1178b8e853b068c14e49878b9e261a532c4e11a7921de25c887687a315041e84a258a9229924b9c48b144925be5d58b9f068e2e82469cb7903d62d52458c8b112e60a24145896e9193234c464497392e60a144c04c5d83de2dba62dcbd90ab2156c5ee4c31821a065259ccb5117ae07bc5ba4699809630c2330c4090d321982577caef04622ce262bcb1703de2bfa4bccbb7168e07bc5b8497192e20a1414589789893025405a4485890a0782467c5d519ae13e2458c8bb119e0a1c4584c438d9208ea0fac1f5158d2fde47e83c3120d2df6442888f050e22023fdc25b192513c6241837309e11fae3fd87ea96d3096c0944b599176221c164884693131b24685497193120a244b84b3f917e22d414388d895fb068c57e4b3d917e066c4254afd833a211256dcbab173e0d545634abf97ce25f2364c6c917ed2af603a8da4957708cc1168afc954308b45504ab988ca2da2558c28b051223da556c1f7157502f66d08d43017907f60fe8abd15722ab40f98ab0957b2af40fc81eb157d2af655e8ada83fb07d40fe81f103ee2cfa0facb7d167a07d45ac4b7d83f607b45be4c31890a078a55ec1ef15792fc65f8846708d22f1a610c63715ae30845574637986218dc59d4c3183f607b45bc4c2395ae07e45574c2183f607bc55d4c1d83da2d425e7cbcb17820d2456948db978a0e345aa48d591aa2b5c5668347159523566af834f06aa2eea45bc8b711b5232646788cb07be2322469c8d507c20f8c469434b983a0d2c5e7834517890d2e1a58351177530765e58bc1068e2f5a60ccad706a62f12325c19b15c118f6325863d042d2a0e54184911b9102065898bd716a22e2c23180808477175c11d4c0f97821b7c5a84bf9962e155c58c4255817209525fbc5d709f12fce66a84f697df33ac6204bd9974e2f5c2ab8bd897cf17546674be5834617642168c431a912a5e3648d0a810308bc040486585662a5c64b43c18a760f02326c61f0c9a21925aec069042126be23780f0872f0f441f4839681a717441ef89af01a52d6e0c1818b00f63042599c1c3046d011602281d095d3068c2164ae78422082403281e69377174429d83df13752b8629e8287060128b60d08a2c904b2094166880295bf13fc5724a6781960eaa29fc4070a7d19ce2df85bd019a299a1acc67306b12b76226845309e1277628c8260930f17442e989868603174c1804059812601624bac53b0a7a25d242fc85f10c2100443347fb8ff60d441ab8adc8ff72f9c1a98ae08fd72fa45f2835515bd1f560d380b48fa3120c19d425b82f627720ebc1d704b51f363ea87d10fd60f7c3e647d58faa1fea3f5c3e30fa11f563f583dd0fa91f463f383e10fa12b96235847a92d725ac16688629243215c1668920956b16fc2d885bd0b522ad2538c49115d22fe41a48bf2848316fc2de8241048629c2571c5bf0b7a2a6c4b28c3094ef014419f43c58a760cbc53b83c491ab23641ee88d4956f01e40ca4ab59936079a554c3ad0766145c29b49bf838607143e18a270f4d1b5607782808867103c4df84328d03101c34086d4953712e41114a998eb61d6422d4a078906281a341c32f085a1a0c69e48e9802a0cfa15fc1c1040d09ee42982bf11d1040613e827b0202) (q (ReplayFast.packedGroup 6 0xc840b881b502360ec20dac321075505c60b8877f036a0c7c46a8782889703ac19083b0836b110c22584a31a7212720b8c455088614dc2af81711c0a18643c8870f080e329a0b8c455088614dc190861b02e206d230dc619194e1e422afc32107da0eaa2a6c4e10d0514a61f4854c8a1f143c294855e8c330f6c2a687cd06420f6c1d58455088606c46ea85368bcb13644c445c9830604aa27dc5d709f516f61478260837b01cc0178469045e12bc19581bd0cb90bbe17782f301de1dc22a6c31f0642382a274c07d0c3511e65a88b8b045e2c4a0c4c1890b850a363bb8d570f11030e01b84690d16030a0e4c4690391005e0a082b0801f2f040078783002e0a3423c806d03d213a4296c469151113a6225831f16c60d1c5428b6483a3098413281d088f31e0c1468443089601ac251831f06950f4e70089368627172c340428d863e2f3c569828d03d22f040158bcb1ade30ca146c4430e7e2d4460e81fb16ea32c45eb404588f20112138c0fb07a506ce0e98cd1195e0864131417181d60ec2077c0ef02e209c43bf8455004206cc6318263012a005c221844b0642145429b8d3103ca09342d489c91876049408c83ae836706cc69c829300d614b410841b38626340c04a824d051a06cc00b844b03ca0eee1478515053e0c320dac7ef036a1cba189c1b30b52272418983bb0482043461d43bb8b52272404a82fb002e112c12386d7049636e428a428d8366007422882eb044e379c189427182e203bc3bf8e0918ce0b5400e84510846089c68185bd012a13a42ef89c903660bec010844b029e06542e2827082e303bc3bf8455004200742288c6902e20a34130854d044e334c68185a9077632fa146c17118d20074228828d0b920b4c1138cd30775172604a801d02e2358c0d3801708a2112c189830d0b5236e4681854d044d05c62258c89051e025462f87d5191216a40b8824c8a9b0b4c5754515835e0a3c07c8ded04f90f4e1f483d286d318641b444598bbe30da1dfc2d5126903be37a877f01de31a422c8293077d11661df8e0505f6115400b801d08a2112c22c84e50bc6357c60482270b06145460b81e504e6332222cce0708b20b7470744598886114426a43bf83520c340d486330777110c22882dd09a906d63fa87fe81df03bc3bf41338b4a0fe2077c01708861144007831f16fe2c44077872f02661354282806d11aa1c62099ce070e3a105418f8c63099a1c4c39584d90b9213e436386bd0d4e193c6c183bb0a7204cc39481a106d62f9c39283db0772354c3904133899a1c1c00b84430896003c18a828f00da128422c8c2081df2c445bf80170886112c007819901de1d340da8c63099a1cec3a382c70ad615343a2806d09421cfc18f8c6d046a04cc3a0840514e21d220dac74d0886114419084d50e660e0c16787450fe231343a0856707f103be5bf80170896003c077850500da30846ff81e481df06645888b7f1c0e11540108443003a114426a8c630c9a08d40998583029e06d43ca87ad01dd06d600b84430896003c20b8315036a179403684a11842079413886e482670c8468383f9030a16c460b40ef83320c7c19087df0ffe1ed420a808909b21724178813309f21b1c35e864f02ee360c1dd80ef0a720efc3f3464d98da384432647ad954e1eb43f187db058e1fc2326c199046e084c3264e118642341c1fc81790b4a0c4a326c7910c9a1e54553c4d9154d19363d6864d0fc52a9e46784070feb100c3fa4aa1954e2a8454f4b1189a63824387875100fa0c845878b1516220fc43c64e0f98da0e22372c2730dc938362b58c4c96ff383469c844308a22dfa706ce0d099a1e52706ce0709e634841c44b7f89aa177c2e24b0596fe2c141178b428fdf383420284070fdd383639484010e49382e07d83d295070f8c5414e09864236fa703c4ef063e02841bc47e787b21f9a702c1431a0d30160508c0495d72bac65f4e03834a3542700c2cd1b1d24de49b8d8e9bff06bc2f1828f189d31d61be8d049427284c1548c749bfb37e413f4dfb93ae211a6fcc4870a92366a6fbc125167137d61478cae86b3175424883e306b105860ce840302c137ce1f48c86989b101c0ce8c4c9be312cc25a85c29bdf1344261845a9bdb169c62744ed89da116c25b8c169bd716942924dab887e36aa6f4c2a70612170a644c2dd1911379e2d48d029bcb00c41944b23896e2c8a6f1c2351a953786018846108ea1262403c809050e201a45ac8bf050e22d2591c05f044601dc1264afb95f6056c5914ddf8dce30b26eec09504993766144892895170684545442b8a9210aa6eac5dd0861270e22484410939023604681fb138537262f58dba9b8f0a4c6b9459b835e166a6e0c2ff0a2534de20d8d369abf06a46af41cb88ce072a14ccb81172a0a645ce40cb8072032a6d7c2df061d318666a8c3897e7178c4e44ab797e63182110c22100ee2ada563c1eb03da2b1a556caad16dd13d626d85d51b9213d2638c5d518e213d267cc19919f136962db869904fd3686226844509392ae62308ab8893f1134222849e9b27111c21f849c849f070c1274d89832e059a6bfc2351b2135ee07c82f90b860a04157843886e313841b8415f82be2bb40ae8b089ac3106c20e8d609acf06c40954d6188fe0cea0a3c14b028d357e16e8d269abb080c2524d5583660c326a7c5a7190d) (ReplayFast.packedGroup 6 0x2dac5bd80330a1a02e46ca855507ba1b2c10a82568a83005c1b6c59506d914fe58f81ef166914ae00b82d905c61c4227dc03307bb143432242b385661f4c3e783df0f950ace15983e307ba1fa2159c7f907c21f92080c24f047207140e0844d038609e408081830b5e0ae20c4c187031106760ce82b28627067418943d389b613ea010c53d00410bf617e83d2877706bc1dd42418bea370211dc2410475075e22b81d689f30f741b841038a82040a25cc5d915d111ce2398a0c839700bc0e544a788d22ae21ecc0f719250ade0078239049e32da159c5cb0a7d09a61418c5a847712e457141d78a86075a116c3dd0a99040e224810283e30adc59d8b4503e22aba0d9c24f0ef204ee10a874e802f2ccc00b874e811f04ec63740178a562ccc2de81b3038a070c00b82b30eaa171c11d8d7502861d842b883850ec61754207816d1806093c26d82f308ae1114229844d06fe1d744748a99011e13e425386c70a72193c674875f07b20e941eb41b38366093c10a81c3045a08cc581422d83862d020d9c24f0b7a136c11d85c7038a070c00b82b305e607041c28d7503661ecc0a1837f081e17543d887ab0f5213e404786c70d7a193c62c8d3319d2085c3d7822d046210ac5798af90f3e0fcc13484a68b7b2ccc11d81c50386005c159864d18ce16f2326c3870477005c264823a8c732c0c1168af08477171c00b8c690efa093c0e281c10de61e4c0cf84db0d9208ec1418621195e1dd2310c28701090c462ea83108c37174c3fc45c79666171c3a74177881e093c17981c5038217646a486570ca205dc31086ac8b8f07140e180170566186c295442789b617542138c6a803b171c203801c8b8f1c8c2008726803b10143f64017802e14ac31c40178f3618e4115801d038a070c16582cf0b8e005c38a426b8ca2316432b82f3010e067c366826b02ed18e6599874e8c4314e436a413f806218a200ec44508a600744568b3309a900766e3801d099a0b1439a86f3049e1e4c042813f0ee900762228453003a1352162c1c5038237d200ec457088a114c226801d0c9a0b14398805d15310b16006801500da11142268621058a1cf2310c639003a193402e86210a551936006801500da111422686ef058b128c30c401d98da1e3c31c85cb001a005403681c503861934162801d15421a0415881791a4d1a06388807d0ded19361278457088a114c22686f11532021c0d080ad0c121a946b283e30ed100760e281c3003a003400a806d0ef20b1612781c3058a08545614639801a0054036824f18da1e3c0e281c30e061db40af81a1181a181462c8639003a1eec10a821706fa1f8231cc76d0e06070c396807d154118860e281c30e620b3c1628739003a1c12127c76f0382070c4cc824e8c371d3c3bc82c30e1918660e08c208abb0ee437e424f8ede093c2ae83890382070c37445ef98ba0b922f4c1c5038617a22f2c0890a1d171e3ab87c9058a1e9a2dec7650f8e0af43db455f833e1792127c0a109de093a079c0f30ebd15763b78d7d03860704123817d0ab903ce22b844508a611343ae875301e62a622aec5a9197514ae0e18b8285b307140e182d9056514a62bb859686db115c2228536829b05341b6450f8ba61572101c4810406327226fc3c7193d136628085070a2511564d2886f080a266a228cdf90dc5112e2728da4888711a42308b54885300d4214443383de1b62216c035017610a62f78328878b25341e1893882bf1d2c381805d0fad05660af815887830b1c4a24381833a066c0cc882c86db07140e1858105710c86007818b0136027c09780cb02550c7e23283288623068466d42f18bb218e2177c50511a90b061bc8388856f2b1c556428d8b62165a0dac5af0b2d06ce55d8aee834706940b3400f810a14a400787888043125c1448a2c801f003c07787910ba2008400780ef0c32068c0d981a11aca1a9430481b509920e24703828d00fa247c3b8428d8c321cac638870a836b003c30c85d10f0606cc6b286a30da6112c2938d79092213243ca41b380421bd20d1c0210dea18642e887831aca1a94361800f09a613243b3849109ed0086010800f0f2203be2ee8ccc80431e0c01086190ba22ba434f867f0d461a3407787711c0e1e1c1e284d9070e1e52077c1a30ba21864146854d0f0e0e045418794804317440d6853b001e382430c80ef0efe108c01081b318d21e34387877b0ee20a34219402188aa008422882d510ca16f464a41b385e20bcc3b941758bbe2722069c347165d00761698016801f1e7430c801d0456003c22a84430a6e008404285c70a520fb43c487910f060c443b88e0701de1e1c0d1842d0d461a3469a877701a60a0c14581b30e6d034e7038787065e03bc0d186190b8e10b434f867f0d461a343ad817506da34d43bb81b508260adc17786ad09be0f0435586590da61bac115831f0d8a034c4de850f058214ac24b877b0c421cdc10c829117250c4611585290f12104c30c800f0f060fb43c882b7036a171c177844b0e1e101c0ce854d08521e1c34f86ad09b60df43ca42b7864215ac2b4877b07fa1e32146c4db09c21e541c08786836b0c7c190853b0a7a0a320b8cb81168a08bc583401d82e2007422881b501de08943bf82bb08aa00843a882c5059e1dec3878141056e0ac42d28261051e0c420dac2cb0ea105c622a84430a6e))) (q (ReplayFast.packedGroup 6 0x1c9c38d87090e22105c04782150e4631ac2bb863f0b860e4c1fc864f07921c7c6748716803b093c00d800709b6005c15d801d19be1efa00ec01b000e003400b82bb003a1c542128716803b1614127800709b6005c15d8cdf07e9006e00686bd0dd900363798007003a011409b801b049e021c26d8015089a003419f80ab0ec60e4c1ed82c50c4603ca055c199049e021c03e8cf9123e1ecc3d586050cfe33a451b87ae8037093c3ab8cf90f4d00360cc824f010e04e4055860518b231ac127800d042a1ea2006c01f002a006c00687588273007c00a801b001a01f43ac4137849e021c00b82bb003e005400d800d0bae1a3409b875c808b005c02282df000e02b407787c4815b093c26d80170576337a022c007008a02b4690878e815b13cc0568a4f0e8502b624f81ce808b00740a882e9002d007600380170576007402280ad05a20b643e487e1084a1f5a056c007003a011400b82bb003e005400d800d015a1d743b682d50eae04de2128758815b001c00e8045049e021c00b82bb00fa360405687fd149e1f22056c01705aa1df2022c0170576093c38182d51a1a1be200ec6f30b0a0544127800709b6021c306874f002e0b4436340078d8a1e4c00380450de602b43c78017003a04dc09c82d10ef104e63d382d90d8d04de00b82bb12a2101c201813709961eea09bc14d05b21fca00ec01705761c44295814d05a21cb438a801d12a102b612786f3010e011400386c5002e0aec09c8163034204dc38d871517ca352432b860b0c9e02b4532834d0e2d04de0d080170576093c09b813b00fa247c30486a50caa187c6a487c90f4e15e44df4137802e0aec201813712a21d5a0b1c24f010e005c15d87630e4e1f1430d868c82731bcc02280070d8a005c12781390ec61ecc393807d029a0b540cc891f0fda1ff43038135003a057e30b81628273001c37980450f26005c15d81a102721c440a682d50e461fc439641398342093c09c813b00fa247c30486a50c3e057c26487ba82bf005c0a682d50fe504ee3aa814d0ec104e63a781378342005c15d824f00fa0da448f4045808a13343c94045800e1e4c00b829709920baa003c7930d8a005c127813905ba0b4c17080070e061db43dd87e10ffa08540d082170c7e182c5fd8d3902bd001e09c87930d8a006c1278239002a028c379878f002e0b4c16e81a905ea05440e281c1000e1eac09b87af08561e7c09d80450a7a1ee209dc5690f62050c35a4137802e0b4c16e8151000e1eac2e5824f034208b43d44045849e13842e581a1081e0bcc35685a30d621a7c30286410c9e0dac6b288f317f6009402240078f0a093c003863f0276085a003c24f09c215ac2e581a1081e021c17986a70c16193c1b58d6511e62fec6998a65004a01041a68007026e0ee42d18641008904de61a833708ee08f2003c31b00e6005c15d824f036e19bc3368603000e19e404181371b3218f43cb41398f261b1400b82bb049e04e437d87010df2105427085d917ca35244a886570ca2193c53281770e06100437f8143029a0fec37b83950aba360a0bbc017049e0b6c17187990dee1bc414e86fe8273005c127832f07ea04e43fe87dd05b60b8c3d98763042a085c31d87990c9234043f64139827213243f04139849e005c15d85d90d5e352432b860b0cb600943288c590c9e25445f284e11a66299410b8c4b00e604e41f980458c6a011209cc34d00820c6c00b82bb1a9219642ec81a1081e093c04382f3036e168c1dc8c350cde19b400386791b3204e40bb826b0f450fd600b82bb049e1efc3e482db05c61e9c3ab8215042e18ec3cc86490aea1f0a197c24f038a07041fa832f0342172c2c387bf0f4210ac3e0822d0f79161e00b82bb049e35244a886570ca21004305864f18b2196c3658045849e07046998a65042e312c6cc867d0be601142828636865f005c15d824f038a07043e287dd0f4a173421583030fca195c3278a65065e1f3a1fac0170576093c17986c90f8a1f742e6841509c20c0c32b86510ca6193c35d8d330d9a1ecc2f4814d0ace1fb4356858707ea09aa366cd830a7a1fe2364c24f002e0aec2e586c917ca35244a886af0cae1944200860b0c9e316432d80250c6a1b2e67287d88c6b34cc532821717de0d346cc86350cf91b260d0801705761b243d3814d0fe21f0a364c2970b0a005c26682e68d8b1b143c946c78e1a06643cd801705760ba43be814d0f16101469146c58bc2333235ec0e90e011ade07487c48d571adc3d9469588d6135226ec05509b91a3603e8d1c8d17069c0cb81688d07073464d848105fd17f6164895087ef04d41fb85fd0d290aa615482e88d03245c49c893b12520dc449e44ed87d2314a241c4831a2d0e7e1cf851901ad003e00784ec8c9b003c6f740cb801e032a2bdc00f0af517560078d3c828f003c0a345c7801e36220cbc00f032d039600780e48b7b003c5ad4421801e10821b7c00f06dd15c600789608a9b003c6b54541801e35b210dc00f043514fe0078cfc88b7003c6a04049801e01221eec00f0dc103f600780fc866b003c6084023801e008a12bc00f08b5073e0e781c11842234c12b81190a7d095e0e08c2111a6046459241cf838230844698df70a82093c0e28257039e0cd401981ef17321b745ee4335838a2d545a1833516ad095e12781c50382070c59d8b7916da) (q (ReplayFast.packedGroup 6 0x128a19bc577029d0cc61c184a481bf037c04240bb89fa0ba2054c0bb02b600b4054860f01c10cbe37384fd1b89037e06f83e307c22562191c90f1216240c1ef8906863b101c200886c863705240a28022862f0f3c4ae4305834a018c2a68153012214fc0b4430385f203e40a942ff813602441c44177834e05da179c21d029234bc60b405380a6013c0a940d581aa148c6da40dd86aa0372170c2ab02a50b7e1828c77063d0b662bc82d50b2d0b4e03c8152858b2d5c5ee81fb15b109ae11a8a8e84cf226c0428287113d000e00184dc849f000c241408f8006023a11ec00309b108e60018cb88443000c6f842178006380a101c0031bd107e60018dbc83ef000c11041d1800635ea0e4c0031a25039600180e4837f000c28f41bb8006144a0dcc0030fa106de0018aaa8367000c66e4195800630aa0c9c0030875063e00185508303000c28e417780063542067c003019d0126001804882c3000c64d415780061a42063c003018d031600180c482ab000c2e141538006065209bc4b1184504d600181c10b12163c2608c9b04ad037e4a683df129103760fd8d44818304d40b0407188ca3302001c00314a900fe23781b28007000c06f8a1100e2296c06082ff03de00fc36c8a6108c6106420d8dc501ba29ba01fc0df000601c401f89e881bf01c406082ff14b628440f780df13f20ea40a9855b0109037e00185b9031e01c406082ff039a09fc52d8a1103de118c3478c7f0c5a02dc63e831d0662146406f40c180e2296c508813703f2118c5108dad14fd02a63348689018101c6523815702aa060405481e902ee1294264807106922712054c1570152046c0c08193138a11940aa83490056369a0c9c1810152055c1d48a1e830311a4510813703ee272c0bbc0a90236055a06fc0df016e098419841578006328420b841d0a0a0e2403584a482ab358450b8d6114e611a4510800301523584535818f083616e420c81eb03ee28ac4e9856f040609f408d8dce81531414054413780062902054c0a9094a01ac09b415382c629ea054c1770007000c06c80a902ad01c60758192800701c400181cd02a60bfc1d94153876611b465a4071824a000c0e680a914b6099c0a981550152000c03881bf01b20ec46e98a3d14b6118452f83230cc61ae433386150a1a0c1429881510b0a064a0aac0a914b6000c0e6826702a627440208a1514b607ec01486db0d09054e1a7834713a102a600182010117120430e4071839a17042d985ab0d060bfc1008cf080072844001807114b63584054808b02a605541d483a313fa28a453989d114f200cc05d81ed186617dc60f80de82ab05540458a7a82a7054c0aac08b015201c452d8d6100060f6c0aa83db031e105c20d8181083204a429783a714f229cc1db8995132e100c435408b8152000c0388a5b08da063c0c08469064600dc32e86670bd617ec0e4808b07b6055409483a7036e01046198dd103d228bc25183b708e20cda0aac41b0832081408c84a50632002c009838700d9022e0458153824a294a045c1c90152000c038828314a6149c1d483a3144611a419186670c2a19742f58037062e06e420b840d083230d46eb8dd1137227044ec81bb01760ef40a8815302aa022c2f886d30ac201fa0e4c0a900e2296c6b08a2b03922a1c09281d0839311a419186670c2a0f6c0e4811903a337444e941c98836106418c89ff016e037a054c07114b635840548a47068a292a054ca4700e2296c52981251ac202a45158349138d02a652981250152058a0ddc9c1184e2762054c1ed139501c611c80d9000601c405481bb075a374c10b81ef1a8906ee054800300e207bc09281c9148d02a611c8463000601c40f780a90746049421981bb01ba29e20ddc46300e207bc0dd841b083a0d1c53483550cba274c4e68631067a146401e801303a102a62318a210152106c20e8a7b14e60d5c6e189d08473000c24789f9075201c40f784170836294c4648119041501fe03f899c845b10044244217942a10cc53141c99ae2272a0dbc9db138e27641db8c34836712dc2ca823509a9064e20b841908aa0d8c201840110e904de20b841d0711000e00181190325000e00181370765064e5118a11139607b45f88a111442291a09bc193082e060420e81250a0a372a001c00314b604dc5088a4703de28820d4c491092a213a0bbc18f030204ba0b1c665039105363348d9882770044036413788be118c50f40f39a3e25ba056c4bf098e095a047c079023e30c2022c9730ae5007604d809f08b5001e3798007002e070c00e874f0f3601143be82d505c206cc386807d1605011602285d3010901163a7824f010e005c15d83030ca2191c022868d0e1901163a7824f002e0b6c3bc8d010f321e2a00ec0070f3603cc3c9801705be02b43be4007800e0df41bd86f30b0a04dc0d0819f0332011400e808e826f04dc3c9413980fa351a09bc78f049e136c3c08a83010903ce1be800681571a943048c0c811f068435b4045834206643934043834a338c07585c8803b023c3fb401b880a0fda006cc2104161cf2003c00d000e107c021400d849e001c26d80170576006c006804519be1f12006c01d001a001c022808f802e093c3fe872705ba0b4c3558762808b0034074870c803b093c00d8087000e003411c84f315ba005c15d801d05ea0b8416f82d50bbe) (ReplayFast.packedGroup 6 0x53e155814e86d3198c2aa83688de3136c5f346ef8d22098a35ec44f0d791bb64c0849312fd1b2e6ac88d889cb24cc4a9448d89ca0e1c00384bf015a11dc0ee848c803721844af893f0036259a2f4c58f0b1215120b3c18302cd13ee27d86cb071a17a20cbc1c5032d1bae13480848dd310f466246cd839e1cd2348c0cd0d21069e0a181a6833b22740ce88a88d5f1abc36646e585ba05b2370c8871216124c48446dd88de08842c484d48db7227c17888a88db3253417889388daf092c4cc46d5810a1b544508493129d1b5624b8ce08d9f2d1c36f8bae8d6f165418740358d6e00d40188aec833b22bc0ce883e81032ce404042cf859e0b244a246cb97e21b2a357c4970d5e262a366c6af1181196e32d88fc8a8b0be42a246b1806e1ac2365c4fb071a0cac5ab8db116851b260c28c168d8f17c418b82308d8b2ddc5ed81ef16a51af622084d48d571aac5e246bb8d7620ea0d4c1a910fa125c426426984d22f645d5855517591aee4458891033a220a35bcb0b005a2cba358c03115e11abe24a849111851ab65a380bd175d1aae5b981ef16911a3616f8b428c532d5c57886a91685092e6c3804b1b0a025412545c782820aa2041c629010601cc5c4416782f6059a09ac4cf02691666164868c864305f4190400f8b32003a15ec0170b8d03960d280e484f70af413d41b7847e06da16fc03505bd086e2cc821a87bb16641ee41eb83d628fa179c09905e50b662ef82d8815b1aac0564425846a1092355c387000d16662cc80068b9f131425e8387000e095a0b0c1cd02c1167e2e7859e84070bd410144e9859213a2353c54914651a960d28d088d3f2c7c593822f15d9159661681dd0d3914fe03b8079032913ee5e38b97169213ec597413b801204ea166c967127e0b34430427d85fa1a7a07ec27d0aca03f20d1c0170a7e068a34fc9331305175e2eb81c104f11a660df83d48d2303440a943918ca6232c1c888ba83d717d40f58a0c8c97211c46882cd117514ee13388a9139e227a180c93f125a021432588608337066c57083010a7622ca1e0c3c112611a3e03c8228819f0eb406783188d0b217449c82cd12a51a0e48588fd050e23e2059c0b30162054a251c4a302a9161e47a858711d50676163819c8ce719cc12e467f920e0bc447e467d89ca121233ccbc1017a2d42337cb1f03de2c92336cbc1071a2d420a0c143028105de176817705cd0746181847703a1199614580848b0f0b34429418985e2244a0a0c187031205042c3465b921a0b3442a4145828a15c22f7c5ef05d919665588901050a23ea327c2f70c9d195e0e681e102c317d40b044558a2225cc6b4833a808b01142154403970a0d5456041ed83da2dc218ec455063a21d4201899e8ca723444658407108d193e18d83f2872b061c1ca464995fa2cf2165c85b0596219a161c2c310b5190646882cb11750af615e82c910b104de09b8d5a8c7f0f6c62988c88c7b139434c40c3973e2e8c5d48b95174a030c5a2463b963218e65ab822f172118de62b8af08c6b2c2c5a4822f170918ce4278841050e2112318c03708ea07bc20040c5866a008c062812a8c5b12ec111462391762f94465461d91760bc4465461b975e0d4c56444f9914a226c44988a909f2228a170c2f9020a0b84616426784ce02141458dd88c2f22e4462828711b9183e1f48d768c1b2edc5648355175d182e5a38bb703f62b22304cb1716160d1c586460796aa2d2c1a38b4884632e0c31c823304622d02302c0a9163d17c61158d910be117de5ce8b0704662d12069cb3501a62cc22f9cccf03cd17c651c8d4d13c117a601a8b1e8baf11dc13e45d3835e18ca2e8c4771a51172e0c7861c893306ec24c45c982820b9a2e1c079044d170639c874b0e86067438245b98b9e158a1b8c91d125e25541b8895a8b6b11ac3358cd50b2616340e445b38b020e822d5c47f199d107e20f81f68b471654237858b844213522c0c581144d161e11085828afb11bc6d584d48aeb133c26084768adf06ec695445388a6111426a456b87f6160a2b4cc2d193d0646091811d02d105fe0bf8191016915866ef8c248abb000c1a0405380a6077a0d3c1a702d115462d782a3050106de6ce817d12ca111c0db4547897a176c262858d0a8b11dc0aa452b85f6092460b804f0969147e04e851d88b604a2289c0030679138646488bb11a237ec46544dd9176273c46544d98682286a265c15711a512d60b081e4896312d42be8256894734dc2a28256893306fc1d844839a0616a44e4433f849e0cfa23bc5470a86095a238c58b02a911a62e785d1134110ee5918248886712dc12b4241848231ea212c2a500f2017a20fc2a502a50c5e2c6859302a9015602a8316883b01dc051441b883610745f6855917d110762ab855b17d5038636780e0822f01f4434410b8216045c0a9441b97c62f842aa8bde84eb07342fa818104ea088412b440588361014434441b85960b2443a441992d20b241658850882f11ac66c440d8b1e06ea202c2cf13051006230849887ef352c047c077011d0fd608f810d02a50fce090810f02a50f7e0cb8152879f032401143c991ce188447540a9969a2d4c5a780a915e10ef666a849c87732fcc25243b787da0e221cac5b507fd0dae233868e84d712dc13543698d260f921b1c5e30b350d5e5a58b87045e2c321a7c6e308fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25d42b14109801a2824269800d0212179c235822b094a127456f844908fa05ac0c7827d046a171c0c8828305d20a8c15c427d83d208ac27041ed968e2b240f686ce82130424252800c8213134c00682d702110596094809108b5042613e81090d4a05946714109852208ac26981e904fa08d417483ab021230f42c0831c85af11ac374849c84fb33bc0f484d304561442122c5890b1e0722109ca67076505ae52184730dbe2832006c00d149e05aa0cecda904720914339416b801a0bd40b58307051e0a4c1098c3b1322014c0ce4213801a0a4c14788a11842068e60583890962013a0b7c83f115222bc706889c82d700340b5816f012602541478dc703be067661088a082d70034269881d19de371c4a68953129e1b5442e8407156d045630b8c630339023604c8972801b00341c2808d05061c1a046c08d046a0aec4b68484811b00341c2800d09a605ac0d1822b0506045404b808c8347003407484d3045608dc10c827c82d70034269822b03d2025c3674115846e3084109851e812f1a1427281ab05ad00a60b58c8b0d1d0036006823507ba264469681ad00ee024c04b81a309a608ac14181151a0a0f0401445118d0a1b3a1eec00d046a084c1ee851109a60a0c28f8c21045633bc342808c8a3f22ec466880b1a76225a270c4e10d9d1446115800d046a07a436784d309c333bc34244d999fe0e22258cc0507110f76269800d043208d411584e50d590f163788940875f12dc0e1848b1b3e12c42a2439196922f140fd8aca822b082c08a427d84fa1ab2046c97300532d1c564802901190c4e10582911b3d02365a38bb7159202345d842b788ee1c2a123c953127225344eb885c813325b468283dd19ae091a006c00d046e0aec1ed8312801b003411b8c8509a60a0c04c8291056e338c15cc2e90b020c741e242b7935e30f41d74099846e0034269822b19e63214141829501f214bc1748115052a09b415c85b1182e011406f8678801b02640e0800c8133039c07682af013104566108390813303ac04c81e909a608ac11b82e909fa0c74084cb530dbe2f0a04cc4d30bce03ac0848115052a08dc15d82e901320adc610855109a2130c2a289110842136215bc295050609b42c0804509c20c740edcb5317b607ec56a409981ce03b404c82b703b60c0c0a4845a89ef321c2dd8632855f15046964099848e05f40c580990a3d06e624884f70d8216e2028c2f9067611540dc8511067a112402882ae890b251c40e89390abe253a027c97303be121402783788783139416b868485fb0bf41e08d8e827b124409e4221844213c40aa470d8122024c22d428d8b520a3237cc2f112c61be448d41b58b4e06d2385cca505291c1e48c894f103a1c1c49c470989b6038a383c19f0df10abe0a982af0ddd1c16253846708c62fd2319c0fb07aa169c31946f989b6310a379c14307f518ce2d785b7094518c6603826101ea04a230bc8ab1152201463888928beb16bc2db85bb094503960ed80e489e71be443f40e581f2039464c433783c205842bc8336883310f42238449149a174219bc1cd0bea07840ef805302c200440098336862725345f2893883eb190426481f4841f004402f41f5899a0e0c0fa8505041e022c1ed85d3070e001c56d84c7097e196c2c181fd0c661064189861683eb13340fa43918c960e420fac387000e131c25f865b0a0a07d4282820f0ba60e1c27981fd0c662bfc5858b170c622bc220cc4190b0518ce2c1866500fa18ca09cc1a10271045e08b89510de50d6e1ad8886862718cc3328b3f070204e40b983128a7732bc29d46f597862b541a48bcc8d332c341a48aa28c830694320465b88ee1b8a169c07705a50a1e042892b050e24e232cc965083d19060758cf7024d18fe3208886880b101432d4117822e20aa097c2ad025d184644582f1110916ae58b8355154510066a28af083eb07d427985ab080117de40489cf10191786412881a8b572e7c5b78de1175510062008b1c88eb2054178881888032a9458d802b160211d458e8401163516762068589049e173a29ac83d042a210a1f0c88517ca222a116c40704590d3e299853504ad0cc62d582570baa1a620f8ccb1069d04b60f888a0811704b41988137110e022c18a8885111e184464086fb03620c0c444888107c20a1c5d345838cb22df2218c495122904b6045812d05760c5437e86fb036234b409b84310bc20dec07f84d9901622ec463855f11990cc6198808a86b7202c03e8846825f12ec2c1412d811631cc64086fb03620c0c13385f681ef341437a408b81ee022c43f40f7825e03dc09680eb06b61bf4375441b91922e9a097c12d01d603dc37e808b0836005c09780f70b1e162423785330bee099c260825708ee0584371441b810a20fc44f82c9083504be09680eb01ee1bf404582ed083204bc20d8084825f03dc09680eb05da005c37e808b1b5611bc4d78d2b0ba20f443f5826709c103de09680eb0ff606bc07b85df189d03de2e98d73057606bc09780f718aa1bf4045863f19aa13642ce405580aa0de2381cb590c451c061a08cf510f11bfe23f83788dfb141425246fb82fa31e2332c807101d022e045813683e3199449c408b811607c237cc66511d51bde0c782568deb289419d8511090e09fa2cec8cd1016232c329859d11a11bce418807d10dd0aae0aa824f0a95) (ReplayFast.packedGroup 6 0x34668882ec812b0e6400ac095002a039c0768293070e0abc24f86190e69025600a80e701da0252060c8551216241c4828469018102561c38991055e070c0e28017000617ba046c289064d00ee1648860802b06b45b48015070e000a00ac3e9070e00ec22680151b420d0404682930c3233aa046c03b002e07140e189910bdd00ee08883ed07d20f6c01d81ad070e03541d18095094a05fc4c882af011a0e7c06b80d1051e09b461088d50e05034614a857d18f624d204ac0d50746044401d81ad070e0a4405a8991055e024404a839f01ae15f46a58c7b01a1066e2d785a50db903561bf80d502fe04440d683e91322023405a809501260e1c25283ed07b60a0c0cd828f11aa1b620cdc1df1842121206ac3ed07d20a0c0d6838705260a4406a8d93016a26440488095044a0ec461e85ef04620ac415b832281ab0a44149837f07da0fa41ed8283035a02d44c8820b012a06dc0cd80d50761066e2f7868104620ac413d83f6829f0be41818691029d0296133819a810306b405282e505ee054c0a282a503820acc040420d8892110424e820c8937232436d414f80f2053a1fec3fd044e15fc1fc42a983d20aa41788438833713740cd8afd139e22f446186af1375066e0cd88ca88731abc37642a9892a10e41544495892e124c4d0419b91b2212c45f88d70922066a242c4f9114111ce17886ca88c7223c44583e307c10e660358294829301ac03381ad073215cc2a085710d6a052403c81090d4d0e760e28dc5035a0e74368857088ab168c66a854a845b22a411688ae828b05240a24439892a268a219c4431692118c5e242cf97422d520e9c1d319fd08861678941127e08845f342cf85e2038c4b142cb859e0b2a20cc4c1094510062008b0a87bb0f745a48b2f09362e5a1eecd4507ba2d5a12ac255178d0aae0df82aa864723ac19183f7939e23ba12acb2f172e09545a443dd9a8a1a3458f43cf881e104c20a89aa875f0ebc32d41bd960e2d145c08ba3037a2e7a1e2c6bf083236121e0c4cd0005079e0b081e68443088449f43af84ea17421cbc53f08b5029e0538de4871708a41cb41b7830a06da1b8c1c5079d0d4e0e18432869b36441fb4275838a09d2079c0f311a90cf62b28a24862725c459f42d9815e0b646ed42fd85fa2d22180c4fd0aee339c02f428d851a1daa17ecbaf04662c2a161c8e105e22392007ccd50d7a003a15cc4b710ca02ba068c26104be034464642b784f624c416188ea855b177429442a9936e0bc44c542899b921972140c6f9122e0f1449f42298b4e17d2053c031014d08860d0881a841b079c10641ed85160a24413404f9816301402741d1941605a20d5c55508be36da0d1cbb70aaa2ee20c8c2b7052905ae6da84491b71059621785e680b31c142538b6108be2d7a001c003024a0162091cb530a5a2f0a05ec679024602142aa8bc7017a2d5a091cbc5166a2f740388b9880ef0ba417b807681331b5446d405980061344269802982322aa200dca4314a20d4452c400380520e1400184d300b2006a046c4370a2500362d58b0a8007003407f8111005206b407f88d502fe2644001843707d20cf202cc0291322096c0bf82bb001a11ac046848f0506129424e847f00b202641ed81230392159c50482910322021418089e5128a313442d41238612179a04ccda104b606b40b28d2c8037005c235808d091e00a414184a51b26127456f847f1bba08dc1c2837f02fe096c4c880591aea06b45048d2d0522179c04881c904520ab427e809907b6047401d8541010a035c4c3838b00360fa4340816b0971026600b851c810704246cf4051979e048c1a98acc80530144006846b093a11fc014823504561bd404c81a3023a009c04b815b000217fc04141a394062f3c1c6812395960d345dd40998d322c2a04bcb1f071a2cba046c2011955014600688d509a2014203bc15305520552028c07709a600a411a82bb000e003414184c309e2025c0468c2100a20b4418482dd02de0dec1c983db01320fac44d83710346021204cc5450132148437384390ad50146278829501fe048c0d5837b085e0fac02841ab800e0e242f38375035502662158454812f0c4c03bc029046a0034268809911a900a604b84a509a6025c03b8c6d08d600346c9849d089211fc23e86e9005228141f68bcf0c360bf427e81b18756084c1d04077812e12940068097046e0e2426184d3040233fc2358007093a2b7c23f837900ee300411484fd0dea06c408e815910bd06c60c5817d003a29220d5c1d10529025e04b83ed01fe00320d1c53d037104264b68108813b33d404e80a10679025e006809702da047407f4097812e08da08accad17b5042604c8d05087a28d204bc00d09a6025c0d584d10212068c6108c190229068e14781a2821312dc00385e711aa042414a860d05f203e423b828105fa0ab411041ab812e1344269800d04160a4c084c8d50bce042425b84f1075d025e0d581b1051e025a0d8c29303570864269800d02130bf430640978712068c67f400d801a0fb4084400d821203a40064029835608dc600821b00510036084838509a604240068097046a11ac24e8449072634ac6c9846b093a11fc22484a5000e0ba410983ab03620a4415186310b65025e006846b0212134c65a8c6d0456025c0f642a38baa345213ecabd158105ae35186d30b3e)) (q (ReplayFast.packedGroup 6 0x5f40c5812a837b03ac35241b78a06172a082c105010506b62528cb103e906a62ca857c832b005441a402f82b600ba058c4a3016105d6212852a81bb07440b6402f805e18040ba405583160152059c43f0882111423784c7002a06a405980dd07260e242778c0507660eac0d684fd032a06c41e6896d043a080a0d6c0a105f625b42e180c6832b13f40d8833907660bcc22d40dd83520654237846b099e0bb405a83b302322ebc5a38bb701ba2b220d1c23102b2214a059c0b308de0eca059c01503520654263846b087a04640598119051e0a4c0f080939842024a059c46f08d603fc26782ed016a2ecc0d18b0902a602ca0d4c08508de11ac13441a7834230320cbc215084d06562378c8e831b084404541898bb611b42c484bd09fe103437b418788b633ca070c50d017203820c0ca9707a505fe5cf852d168905de5e3852d16ad01b600a806c82eb00bc5ff4153906a01f443940f586ee13bc27584e3096616fc2d885b7038608d4212803f06a6352c13580110a4a03d406383a5032a1744106808a81eb08d40a9842519da164c2c68595096e35fc0e183b101ea138c0df81750b9e0064127817e81eb08d40a98595076216140e180f5084213bc54d81770a12148c14b86b117e20cac32e866302621ae42988b9b12ee2cda07ac23502a6109467685930b1a12dc6bf81c301ea15140ba82ab003205fe6028d4a82ef08d40a98d1107b616541d881c30576135c21084ef0a460b641bf837b04422f0c5858bc717e22cbc01a8b971692056c05c8613017d05d60df84a30741054e1be8dda8017002c009806c8293058c3148b528147011c051414782c618120a2c05911aa0f72097cb99158a07ec5a141278b4e37aa080c4bb044900ee01d893e81eb164c2c6841881b3062448040d799da33542bd40d589fa0c72067c181025e0552060c3cd090e146c2a5406b855201ac30e40b390aa24244718d0d11f902c61278340814b10ac6b4834280d71abc154847280cf06a44238873092621c2031c59108e1007e4bf8be51341006e341867e802b00540598043070e029403584a5021e0fb41ed80150036018c0d680eb00ce0af416e82bb016602c400f854d032e07040e7853a803f0c0c0a98267147d006e0528063035a00540758067057a069c059801b070e030400f845707420ec42ca845281830294031801501d6019c34540b3870e000c05980a5021a049400a80eb05ea31a41828445155102ce00a80a5021a02c403181ad01d6019c15e812502ee03ac68882bc814b00544c88ce2812703fc450405180a2363407f4091826e228203bc621125d006e1f480fb0255005600a801b002e01dc0c580910126116c0588cb280ef006c00b8015035a02941ec8d2d00ce01dc05982f90606031403c82368167005400d8d731a5a00540358387016501de69680a50036005c03b80c105f2033a060c015003635cc0528015035a01dc07d812b07a2301c696806b07b2006c00b80c1074e37cc2dd8267072e0a640de40c1814a34b40358015070e020625286ea80ef34b400a801b00ee06b400b8303028a35cc0404077802a006c6b980a5070a34b4035801507b2006c00b81ad070e01dc0608d85094a099c469841a80ef04ac1d980f5030627742be8c9700ed033e0a48c24810301ac1c38080818301ac17d83970dad02ee15c8dda816b0b2c2c340a5814a34b400d801700d6043c00a81ad070e355411b84b701660be41b7814f09a21742059c267094a1b545d540a59a5a01ac033801b002e018c3278015070e3554040c4a50daa0adc5db407784ce129436a82b717c1006e1c280b50162006c11a80b500d6020415d8015035a0e1c181824b00ee108c16883b901ad01de18180a5016616ec2d685bf031a134c03b40b3832a1ad468880bb019d029615d83e907e60bd40f580a4803702d40338081002a0e1c00d80b30182062c0838d1108a60ecc19a803f00f5030617a8063035a0e1c0a9812b0122116c0ba84528167006c17a80b50102043c059401b816a020400d82f901f202ca00dc0d5070e02d404082bb002a006c0c680f501f6041c18c83b31a22311c687845480370e1c03584a5035a04ac05980d9003617c41ca80c081ab02d4040810f01660bdc17240b5802a02d41f687fa816b06b400a84ed01020e1c62480d504b602d40bf8127086e024404980ed08b60dc425281c103fa32bc24240a591920292073c8cb092a268a06ac1ad1a3202d415f870c81030e14040409592961b844468430810302044c882bb002a10940ba809505a227242d3817500d60ee42418183035a0dfc06a812b01ce070447488d31a2a0acc2e040e780d6039a06ac17500d60ee424180d50dd21afc06b40e7878a035e469816e81ab01ac1dc8483030e060c1f4811b07620e7428a824b11a6121204ac38708a60352040c99100d60e1c252899100d60054212808109a60ba414b81450202099c0de408180d60b943668144802b0e1c0018081002a025449a83870af9005604a836d01020bd400a810d0232049405981451a220baa06ac14505d5025600a8119024a0eca040c385002a043404a82f90166020400b8095002a049408c806700c606140a382f9035a0eb40a480ce810300540358387094a0054092811905da0ecc2c88015024a025417682e50af20be4031810d01620dfc040833f0ae5) (q (ReplayFast.packedGroup 6 0x2694418886f12fa241c03e85cd1a3a02241be898e810f10141c3885d080e243441b898300fa176468e808906fa264a03ac9a5106221bc4be89070b9a16640b984e8808315a4041402193c601d428586690cba00845228d97008227d203ac021148a278c208840f152628040ad840b0d36198c6cb8a1880df11bc2c784c1037e095a010c07500de00842d08413081e0e9c1d484fd1b7e0fe41fd86f30b5e16940bc81831a7e0f3c43d89b512f60dfc1be82c7107226cc0cd8cdf0782261203ac06f004210542088413081e1fb41d389b1135a11bc6f9827107a214dc2db833900b901be01084150822104c1bd8075074e26a41f5806e80eb00841d38133199901be6a78ccc808328740208a1880bb11bc2c784c10b1202c2020c073082a104434b8074804329140108a5d08ca098c4f140218082017452e89ef14ea28045498d430cba17ac0378a810042275408c811b01b101be1378a191a861974344838f151a199c317858500620e940598a91010e2a54282847f0942376c0f481c71475010602e8a5d0822103c03780410535021e209840f010d010652e805d0082117c0378263054901d6208840f1a3501be20a8411081e27b44f78c2913e2197433181310cd21a6c03a835f06ba102c4ef806f0952057411389eb052e0a7c4c689e680830a644f689ef13e611ac2828c2913e2197433186690d3601d402089df0b0a376a14cc411081e0a6414dca7518522a4c14d866285330a64152c411081e142c33d8a7c8537056c692429988ca098a137c411081e19846a142638a1619d434340d98826103c23280310656197433186690d26142c5368a91150215641a283e4810f0d441b4831e80bb08ac507838d14890106208840f0811008620a841300820d24199401b8b06006c23a86110586036402e80870a1e23dc01088fe84bf07f46e6408f802a001c0348065011d06262ca80170311093e59b85571669093633b83f4831319dc0c442438cee0b4a058c677016106de33b81b6819f19dc067423d8cee151a11dc6770661071633b81c4847319dc2c5419b8cee066a10fc677062d031633b80c4843319dc2ae41f98cee12620fbc6770add042e33b810a83e719dc1f941ef8cee16d20e4c6770969014e33b8052837f19dc12741bb8cee08f20d9c6770471063e33b81f882ab19dc0fb413f8cee072209ac677037d043633b81ba821319dc0d940dd8cee1ad2068c677031d012633b8048818f19dc06340c18cee055205ecbaf02c62d1a05cc677026902de21c86af1175029633b82d30189023e33b81a507bd00ce0848572805b11bc0e08519135e095c2c4858f02c100160028bc50d8a110c61088d3053200145aa80330656199c301802d171e046431b82cf192204fa002cc2111a6049459c8299005a18dc355843306a2023c08f81190d8a056c002842d085208ac1178231169e02e45a18c3d0a460a3c06e80d0811f2dac0f78b4080c7248448b402d805a0a64362897902ba18dc35584330d0e00060008666805b08d433b88d31842023c6f18c2111a6047c08680b719fe00b410f80a500c60b92052c1851842234c08f811902d100b633b88d303d230840478227053e00b405e85a706121c2a016c67703d23084469808f044e0a7c67f811f021a02dc02381f305aa0a5405280f3005902f633b8c2111a6043408f823b011e0a9c0aa80b7024a04640f983ad017a0bb4147802d018203ca05ec18502d102de33b823b049a107a016ccff005a018e610802911a6049400a8393071100b6016806303d2234c14a870b0a8631ea031c6771842234c08f8519053e097c3778263051e09bc12180b700c60a6429b82e908ba054421486aa805b33fc0f48c2111a607cc00a805b001600b414f825d051e00544a3881d010a179449c402d8c6e00b410c822b1842234c08c81250179086661088d3021a047c11d8b22805b005410c82a511da338c01642999842234c08c866f166909060148294800b056c002415391da24e4164885c81ab19dc06a4067812a019c03e835b0482054a144c06500d20c6a13dc0150711008e03280690045000630a800084d314343214241892620ca0edc4d306010406080894280ab16dc02a41cd898e12320e2c5db0b39067623785e882eb03dc2b940d585a60892014c505005214042e984c901aa0d8c08c8174832700b4476417585ea178c2b783b2805334e445085050992174c0ba84c7005203fa0bac5d3023a0d8c69c8dff035e235430783ed013a0df424240d59a72178c4118dff035e0bd4610867d01aa1634634833702ea064a06ac5e31bfe34e46108c0b0ba60a0c1c180f3033a302406a81da833b37fc69c8c211816178c33e8823099a174c14180f3039a09041628391035e0bd40ce82eb02a204bc0de82df0222047447681c50d3d096e5728d910bba02bc20b866b031e15e421d4253805a1002057cd91015e15e40c7866a849701ac5d54207840e084206dcbfd04ae076413040a7896e08d46bf8658805b207403e885c800b00b419486670c2a029c00280da848b18d4167834706ad0886104816115cd087623c82cf0aaa18ea10acafb16cd068e0b681a2841b2f0c0b18b52840730b413a8a2483e311ac0f841fd88f61bfc24e41eb9b3e17ca0efc56d04a60a6a0e8c1d90cb5062623781890489073e23583bc838b12dc169822682fb) (ReplayFast.packedGroup 6 0x68c0f9814105d90006023804d024a005c08d805d002a004c02f808502be00045d5849700cd0006127828b016e2f145ee8bdb19220004614405f802602140af80e1041a093c0ad883e80bb0054087811b024a005c02e86e304f228946fe85af0b6e0fb416083b1030a0ffc6e2405d808e335409280150276048435f83ed19aa0e24277896d0142017c25b82e10e020b02026c04707b6049401483151ae6166c00a859318c2169c66a813b0712013437186bf025225b2026c015062a00a41c4805b193a234c67f8805010a224c4548a8b1826069a023c4cd094a08ac04c4017802e0f6c08d80150dfa04ec02e8047009a141c60d80050b36036c2668d4b0746051a06dc383009b0fb402e8047009a005423783890582036c0ab876a81b711bc00a805d009a011c16085a90dfa049400b852707b6036a02ec0170236049437e805d085e141c2c785e701fa1af437280051ae60aec168816e81fb01742c78d2a80bb05cc00a800701fa04f4269815706e6017209ec0fd06f605cc37e8125002a005c237852707b615f406dc007045630dc261865b000a02140bf88b711620c4c09e80da81fb03f40b9c4c9037634aa0a3c1a305760f840a38634802f063c237804b024a05cc00b8d2a831f134c237804b024a34ac0b9c1c1089205cc0f240178096046c2c4858f039205842ca801708de04940b98353034505ce22785190ba1057e5fc8b06827304e430f817302be1a820c6c2e700260b9203bc0771281060e5a48aaf06aa2d520c0c46b035901260c2804902f900ae01586271566009457a416b944a0cba07ec015076d03ee02680fc815702ac04240cb81f6032c1eb401d803a05f20b3c47f1509057604e89650e01055e2998c050b1e00241bd8595099e001c2108379013e0bfc003845b0345043608680b8820b041464f4151888e10fc641406382ae05442f08063059a13d44b5415197ca05444308199103d055e40d8941122e13d449f415197ca246c0c08962828b216c42b8863033e0602037c19b0b1e0434037413f88d6084206dc66503da036a095cb57071a2f1a085cbb306a22eba06dc80f105e0a1441440d18bf236ea063c015000d02be00a881681270054003843d088e0742029c69d0bad00de01b8c0b180900de01b8013066d00de0f080531426195a015c031005600dc54f406d944a0764101401987b602ca008c5dd1995002600884b71a9601e44b2810b0032024c25b82230af20022008c019096e088c2bc8d4b002201b40688005015e004c0ac883e815f00646a58011096e088c2bc806d01a20014049801300f2259400a85950dd620fc402887f03e6228403e800c80db352c00c8093096e088c2bc807912ca070c1088209044207641a7859703e6344200cc505015d00266a580090032004425b8223038602cc0c6806d0412088406d85d0815f11ac25b8965002a02bc2ee825e8127352c25b896500f2031c0c780930b1e0eca049c4b712ca352c03c818f0166024c12680c7153a088c2bc801103ce04cc095813e812712dc11185791a9601e400c801112ca070c1a6818f01660efc049826b0b2603440c840938af20ad40b586fd012504ce6a58079096e2594104824d041504ae282820a825312dc1dd8226822f005426c40cb802a001c07d8c53190e04ac026813b0195044e1d58135036103f60238378814b044c05240f987d20272070cb9f02c62d12028c051181d02ae40988ef11be06841f180ab15150366232832a81a305840f140138026165467740218042305205fc11d0163046c108403386e203f2009c0330026023e07581a502d2139c0c2808f194500ce26480eb0026005463480e9006614e404280b1017e139c0d2812902d2061404740bf85060f6c36c81b9050225040cf8820816300cc2db80eb19de139c17181a502d20574364403399de087c56f84c919de005410f80eb05b6004c0f480e902a20e241b98d1107621b9c0928144804f00540038574802703ac00981170b2616340688c390026045c2c681b68027045c2c980270026045c16d84d3034a03e406c40278162004c099811705b603a431d82cf004e36b40b8812508f2232401986a6804f04cc34f863b04ca009c08b82db057631a4074858502a2227c454889d1a92194432380e104d202fa058c01304ca04cc08b82db09a6054400280b110ee18ec167869f02ae009c134813704da04ba0abc63d0da902c60998013000a045c269815704e609dc04281a50162057616d80d882af087c08b40bf97362ca45a1846706d602fc31581df185d038616d889d057609443738c3f0bda229a009c4d3022e05742d8813305b616140a8816702ae072443b8027002618ec167869f04ba117c0708b0482cf04cc08b82db09a631a40748005034a05a40a189fb03050576099811705b6134c00a800718d203a40ae81668307227c454889d114e0a7444941678b1a087c0b38005087622a440288ab113a065c44941678cae12240f2820f0a5505762c6821f097a13141148267052a126c26581368267134c63480e9010a13cc47788eb026332a4476411789a631a408b84f3022e134c63480e911d621fc4778c410caa1b0c26488f10ce223b208bc4d3034a059c1188cc301b312dc1218226816305c416785570c722fe2044c381022e17f44c1882b0c3e04e4350817312ad021e2028387010e)))) (q (q (ReplayFast.packedGroup 6 0xc00a83890782001c00d81e900120804235803b19fe043426081fd02ce028c23d818b05fe027c4b283d70d8e013402840098056002200cc3fd02960fea004c003002a0f041c48023003607a40048ad915962a8c03580310cce18bc6d18aae8013005400183c100120e2400c80a1180a027400783e9016500660048003002a0e241b383c1050600dc3348025161e003455e89f71606007c00c8dda804b00dc334801500060f0400486bd19aa0e240118367003607a4141802500be011433385fb010227dc00f83db0166179c11c8055052214bc6b880610a960bb45b8803d03d5007e00f80890e12136c4be882b034201c2044c92305e22492040c8d501fe04541aa8bd300e62af41b0835f171e12a41f8815d078e2f5202fc01500060f040048cd507120d9c5de8bc3010201cc55e836106be235407f8b8509520fc40ae83c7177d00de00a80030782002466a83890046006c0f482830c4a19743598037008a2f1c02f8375010203fc1e58089175e072c5a4408985da085c0c64081878200244fb8baf05da342c0c6405f978a23545dd81ab0db101161938d4317b900de58b832716150026001801507820e240118367005600dc602801311aa054c02285930012020458b8b0b1546017c32e8326810323540408b8f17ba2f4c56b8bc5157a009423283648103017c32e806b064e2ef45c28bbb00e612bc068406b95b2350c565405f8bd619a402f8dbb04fa2b3a02fcbc9157a2e1a022cbb715922ebc0468bb0806f006c10580150982133c0038c9f09160e2a011c015000e008c2be4003802a0f04077857d07da03bc0018045006e02cc1d9810d1bb608c4476811901fd011600180ef0d7900de001803707ce0e4c07480ef05d900de001800707da02cc1c981b109fa035c0a182e480570a4c00dc02b01de006a015c3c1003603a40158c6107da293c05982ed016a376c5db8231012900ae1c1801b8782006c01b8015000e0e24027804512da30140ee84b7193e00ac059838a8057006c00a8037071201146028c9f076a013c4b684b7000e13bc049826d0dfa000426f802b00be0e4409782c501b219743448d8b169e2b440fd8bd480bf0f6c01b80150712006c0278283051e1b6a022c037002a0e2400d804f0dfa25cc03a804507b60a0c14786d8808b005401b86fd00360e24027826d0506002c02280df00d62f5a00dc0370dfa00541c483c119fe0014455805f001602140408119069a022400d88870576118a044c23103520872040c0ff037a232c405889706b60c4202fc0370dfa00541e0800511560e2467f828307b6000402f861d0c2200340c182330bee02041788c711129017e00a8037071233fc02f83090616022408e801a81130f0425b811101a9017e08880010dfa005401b83c1000a0e2467f8cbd060e029c45080fd10fd0126400880d080e204201bc029099a1bf400a8037024a046408f84c90506012405a82ed00be042c5db4081917e1c2444c407591aa00041a54071803e038c55f4037899200dc0148283002a0e0c282805f05da02d4306405f880a021c03a8bf701120f0c4344037899a069401b802909920122025c1a5009305a42e4816c806f133401b8501002a14140758029000e054c024805f0096090202fcb090c160d6a025c23d05d9012601b801501d600a40f484c902a60bb412986ce806f047402f4033859e0d4431a400b8052002a011c15706e601ba005c00b002a00cc2ef84d307260a4c49a828f035e28240d48389006e001467f80850012008a019c00b0782002c00a8393021a15f4149828f071202cc0278ddb000a0214011c21d10fd002e22c807106fa06bc62785a7061a002c087808100e2008c025876b01f60dfc6ed896d0d7a2a1432f839300d200cc09480c51b3628c406e403382fa026c0198ae6801702041c980ed0116005401481af000e002c09d8c4f0b4e16a4065812100920b02076c08100e20e4c266837f035e313c2d385a90196048416081850df605f407681088243366c6408218814b25cc6058c9f067a3092040c121014a1334040412988420b02040c6e90101048601180a580523352038c015072601c2025c0b3004713341c9827b1ae608d44b6837f021e008c104804b0cbe13341c98c37035e2d742de85a70b5200740528c9f0581008e26884cd1386043c0b38da1020e130c61b82a30b4a084c0118ce70361043e09f85c50bc6081a086c505039d041e282818905ad03f6167800d030608bc20140f7880e04e2032c007021e0484034806502aa0c6c20e81f281cb0a0c06dc8eb010a04c447740b7838a07da052c015000e34546f981eb0082341419083030542158201cc039020e0292051c47d1509024e237819d09a901c6014838880bf141407f403b807614140f7403b8a0a2cb400a8adf039e00ec67f824904b60e2201dc1cf00be00541ed811d002611ac24781590036200c429885710c6096c16c84f50076051202fc189039d01762c7810c80b30a44049404d87b6061a023c03504a9006e11b81a2802f0704072400187da0fa437e8001002a04ec08d804d024a011c00b83db00ba01644b7809d1a9605c400d4059973e2eb4595805900e2331c5ca8c3d17490176000804d04cd000609281f1008e005409d8007021e046c02681250002112c26484bf098e11dc1be850701ee07e40e68d4b0146) (q (ReplayFast.packedGroup 6 0x9ec60283670012001c0098bdb162a2f445e68bc300e6118401883290cba17ac3348dbb157a0d8456a8b8d0952376c1128965016601e40f940138012001c00d8015002609ec60286bd19aa000c18e803d07de007c059801d000204dc329401d83d202c400e401f8036024c0c2805e803b00d431a832502c619745a6814d1681005600d801304f63014004800719aa000c1a588d500ea046c0f48209005a0134122826505fa00fc13580468027002442980130012006c4788007121a02bc483827b0342101c60288cf09b6238a009c00910a60d2c63288d50c12056c08d80d2800f002400d80030982001c0f78a850146059c56f830f0902045c04a818b12ca09fc36383c901b5001e00180150412007426084cf0012006c13d8007180a009402d8013051a06d404a89650d8e02344764013800600541048025003609ec0038c050982133c004858d0b2608840b0806b00a60ddc07a801302f2008c03481d68027313c0c680870605001e00d827b00060054104801d0982133c0098009193e122c21a808100a6007c0608007024e137c37540078982133c00180150412007400d827b09161a741ba82110982133c64f808100ae000c1d8811b000e00ea012c0030422005200fc0030412122c0298057193e006c2d4828d013e30b412c8c3705c9007626780090036000c2ca80b900ba146413d84ef005202ec02040158036002426084cf04f6004c00184a5002a00140278027003a01d41b980a5091610d4060821f0002019402985df04b20adc306401d803612940048013003a024458b401d803600244a7801504f6004c012849300ce065458a831100fe249c0ed896c802b006c252800904f6004c00188ab010a005403d8b0702be2c5c2ad86b70e0500561b380030036008403a8bab14ae2f145e98b1706e601cc0378bdd1a8619743348361095612b400f4009802a11bc00180091b5e36ac4d7806500361ba429b8107191208ac13d839b005e0074016402f800a08241168122805b000c6d9804e803b007407c8042802b134400e822b005a2fc401b84d1003a08ac04b8015000207a409183b1187a05240288b0b005e2ef201bc01b09a2130c001801d0456019401b812b002a00040f480e11b5a236c1d88d5d02d5005600d8003002900de115802d8036000c08d8015840e060404c40098036134c2f384d104f601840f4801d0456000c0168117001230144b684ef03a6137c0d98167042200540fb80c300b205dc2ab88da805b006c26884c304f6018400e8003006e11ec275820900960194016869d017e0ec2025c00300c2006c268803708f616c426985e7044100de00d84d30bce13442618061003a0f6c0018037010a023c031848f00da01c4025828680e303cc123406d800608240368d9e80c30074000801b094a000c13d84c309a2134c2f38061025a099c46a807100ca0dcc245827480c3006c252801d07b6000c12540598a120074115811b006a05dc04b84fb0c8a148c05440438036022200ec0590036007425284d3010a00ae00d8061000a22ac00580030086192401580ff00ea124402d832d17560d6445a40618036013c13d401d89a2000c030820902ce006c4e1827b0036000c00e809280c3016400d800309a6002c2f380610136301404185b108f60882041c01b09a6002c2f3805900c2000c00e809480c3130c6828c9f00ae122c041809f026a018204fc4ef15690166268800309860194269805901e21baa036c003041201b464f405980362a1402c84a48137006c13d405580aa0de200ac23f0435001e00a8006806f031c01b4095802a0b02004c0150011024e00a80c70251012600a8048812300540c9401d818e0072046c0150155018e00a806280df031c0374089802a12c2033c01500cd021e06382888107031c27b4081818e08a203dc01506b501de063823a80e3031c32d406b818e1512032c0c70ba10186063864c80bf031c2bd4055818e1082029c0c704ad01465a18af1163e2d243548b568097124403b4045802a202c42388cb01ee221a01ec31d007313f4080862d19cd00ae46588bb0ca6192c4a84007800e00e2014c01502ad006e1be801b00061324021801b0a0e332c01484cd005600f200dc00300360004266802b011e141c26483830b3600f6202808705da2ed2015c03d005614141a5403d803613340228387023614140018001041207a4015804b03aa00f431a80d30c1231945de8433005e2d22022c505000600041048387023600ac02581d5007a0914022404b8a0e14040fc80ac808b000408d804b008901360b18606809707a4282802b0006023c429804b0a5a0d1c57b815b1641012e429852d04290116282802b18c900f60328000803700f400d85050006024201ec02b05dd00de0018059075d00ae015803700020df40018d0503e9006e282801a8077327c24581050106014c1ea402b98ea00aa01bc5070a0202dc282803380061baa015c0030a0a0822012c02101cd008e17f807a80431244042401f8a9e154c2ab80208037000c108400998a20e22001c3c10006004c00d829301d6012a001c003099a000c264801b052602d4176801b03d202f2001c01b05260024092801b0012000c00a838903fe33fc10283c1004604cc10281e90506007c072821d046200cc4c089a7124e0aec384401f97822d4423c852c8013) (ReplayFast.packedGroup 3 0xdd453b400180260024003801b0002001400585e70006082400d8a070166003c03640058012001c00980030002082426f800502360ec4006c01b0af9001600182110003004c00480070036000c13d8005022e25b404e84ef001e013c2a48c2d001a000426f8019019e059400b81af029d003600480b2800b00240098007000625cc04280050116114401540058012001c00d801312e60014455800307b60004320801500420454006822d009200e427e8b8f0d7601f429a4015808a2342009c009000e006c35e8003002609ec00a807519f6025402a85a9016631141ed8001026e18fc31140158006023c009c0150036))) (q (ReplayFast.packedGroup 2 0x14dc28b800b050e030a005c46f003614dc4e1800106f6040c374833b06950026003800308de00342618064800f001c0048261089227740018a850dd5002606480cd0006359c00040078002004400089af00060dec0ba832f0755001600d8dd50d290006004801b000e335454280130002002400d800719aa) (q (ReplayFast.packedGroup 1 0xab40bd80770225000e00480070036000c11584a503d202140bf866d0ab204aa004c033000f001c5278000800f001c0088000800f11bc00380030012) (ReplayFast.packedGroup 0 0x83ed0002000c004846b000e006c542847b02a207bc66a80050bba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20142 : (runProg 6 (evenMask 217) (s20142,get4 s20142 0) p20142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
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
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h100 h102 h104 h106 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20142 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4751,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R Z6139 u101 101),Z1005,Z1005⟩,Z2351,Z3378⟩,⟨⟨(R Z270 u38 38),Z5195,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,(R Z6571 u101 101),Z1393,Z1393⟩,(R u113 Z2624 113),Z3683⟩,⟨⟨(R u79 Z555 79),(R Z5371 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z6920 u70 70),Z1629,Z1629⟩,(R u118 (R u104 Z2888 104) 118),Z4034⟩,⟨⟨(R u79 Z746 79),(R (R Z5715 u100 100) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2066 104),(R (R Z7399 u24 24) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3166 127),(R (R (R Z4382 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4823 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z6238 u24 24) u88 88),Z1070,Z1070⟩,Z2466,Z3465⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,(R Z6716 u70 70),Z1479,Z1479⟩,(R Z2696 u100 100),Z3759⟩,⟨⟨(R u76 Z609 76),(R (R Z5430 u26 26) u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7044 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2956 113),Z4168⟩,⟨⟨(R u15 Z767 15),(R Z5783 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2135,(R (R Z7503 u24 24) u88 88),Z2135,Z2135⟩,(R u63 Z3244 63),Z4426⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5060,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R (R Z6356 u24 24) u88 88),Z1168,Z1168⟩,(R u113 Z2527 113),Z3543⟩,⟨⟨(R u1 Z424 1),Z5265,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1504,(R (R Z6779 u24 24) u88 88),Z1504,Z1504⟩,(R u118 (R u102 Z2787 102) 118),Z3828⟩,⟨⟨(R u79 Z647 79),(R (R Z5539 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3056 127),Z4236⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5960,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2210,(R (R (R Z7526 u24 24) u88 88) u98 98),Z2210,Z2210⟩,(R u127 Z3262 127),Z4530⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5111 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1285 u90 90),Z6404,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2544 49),Z3635⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5316,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1542,Z6836,Z1542,Z1542⟩,(R u63 Z2826 63),Z3880⟩,⟨⟨Z694,(R (R (R Z5579 u26 26) u90 90) u124 124),Z694,Z694⟩,⟨(R Z1894 u38 38),(R (R Z7256 u82 82) u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3095,Z4294⟩,⟨⟨Z965,(R (R (R Z6046 u24 24) u70 70) u88 88),Z965,Z965⟩,⟨Z2250,Z7640,Z2250,Z2250⟩,(R u127 Z3298 127),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6168,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R (R Z2369 u38 38) u42 42),Z3395⟩,⟨⟨(R u15 Z309 15),Z5202,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,Z6598,Z1403,Z1403⟩,(R u113 Z2635 113),Z3697⟩,⟨⟨(R u76 Z594 76),(R Z5379 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1645,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1645,Z1645⟩,Z2912,Z4126⟩,⟨⟨(R u79 Z750 79),(R Z5748 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z7403 u24 24) u88 88) u101 101),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u118 Z3208 118),(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4836 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z6256 u98 98),Z1075,Z1075⟩,Z2477,Z3491⟩,⟨⟨Z364,(R (R Z5231 u26 26) u90 90),Z364,Z364⟩,⟨Z1483,(R (R Z6721 u70 70) u98 98),Z1483,Z1483⟩,Z2700,Z3763⟩,⟨⟨(R u76 Z613 76),(R (R Z5510 u26 26) u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1736 u42 42),(R (R Z7082 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2966,Z4176⟩,⟨⟨(R u79 Z787 79),Z5823,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2178 106),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3250 127),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5068,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1177 u88 88),(R (R Z6366 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2531 113),Z3591⟩,⟨⟨(R u65 Z440 65),(R Z5271 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1514,(R (R Z6795 u24 24) u88 88),Z1514,Z1514⟩,(R u118 (R u102 Z2793 102) 118),Z3832⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z1822,Z1822⟩,(R u127 Z3063 127),(R Z4248 u124 124)⟩,⟨⟨(R Z888 u26 26),(R (R Z5974 u24 24) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2218,(R (R (R Z7531 u24 24) u88 88) u101 101),Z2218,Z2218⟩,(R u63 Z3266 63),Z4550⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5138 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1356,(R Z6456 u98 98),Z1356,Z1356⟩,(R u49 Z2551 49),Z3642⟩,⟨⟨(R u76 Z496 76),(R (R Z5328 u26 26) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1549 u90 90),(R Z6878 u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2847 127),Z3886⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z5584 u26 26) u90 90) u124 124),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1989,(R Z7291 u82 82),Z1989,Z1989⟩,(R u63 Z3127 63),(R Z4306 u124 124)⟩,⟨⟨Z970,(R Z6056 u70 70),Z970,Z970⟩,⟨(R u106 (R u76 Z2272 76) 106),Z7724,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3317,(R Z4686 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3417⟩,⟨⟨(R u79 Z328 79),Z5207,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1428 76),(R Z6611 u101 101),(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2664,Z3724⟩,⟨⟨(R u76 Z601 76),(R Z5406 u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1655,(R (R (R Z6953 u24 24) u70 70) u88 88),Z1655,Z1655⟩,(R u49 Z2932 49),Z4142⟩,⟨⟨(R u79 Z754 79),(R (R Z5766 u100 100) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2107 u42 42),(R (R Z7410 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3216,(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4864 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,Z6276,Z1084,Z1084⟩,(R Z2503 u110 110),Z3498⟩,⟨⟨(R u104 Z386 104),(R Z5237 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1494,(R Z6752 u82 82),Z1494,Z1494⟩,(R Z2724 u54 54),Z3774⟩,⟨⟨(R u76 Z617 76),(R (R Z5521 u26 26) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1783,(R (R Z7086 u24 24) u88 88),Z1783,Z1783⟩,(R (R Z2990 u26 26) u42 42),Z4190⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5853,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R Z7513 u24 24) u88 88),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,(R u127 Z3254 127),Z4494⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z6382 u24 24) u88 88),Z1235,Z1235⟩,(R u113 Z2535 113),Z3614⟩,⟨⟨(R u65 Z449 65),(R Z5276 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,(R (R Z6800 u24 24) u88 88),Z1528,Z1528⟩,(R u118 (R u102 Z2798 102) 118),Z3854⟩,⟨⟨Z671,(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),Z671,Z671⟩,⟨Z1832,(R (R (R Z7210 u24 24) u82 82) u88 88),Z1832,Z1832⟩,Z3082,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z941,(R Z5992 u98 98),Z941,Z941⟩,⟨Z2236,(R (R (R (R Z7542 u24 24) u88 88) u101 101) u110 110),Z2236,Z2236⟩,(R u63 Z3270 63),(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5154 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,Z6492,Z1375,Z1375⟩,Z2594,Z3654⟩,⟨⟨(R u15 Z525 15),(R (R Z5337 u26 26) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2855,Z3986⟩,⟨⟨(R u15 Z728 15),Z5604,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),(R (R Z7309 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3140 63),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨Z978,(R (R Z6087 u70 70) u110 110),Z978,Z978⟩,⟨Z2300,(R Z7760 u98 98),Z2300,Z2300⟩,Z3327,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z6203 u82 82) u101 101),Z1051,Z1051⟩,(R u127 (R u79 Z2443 79) 127),Z3455⟩,⟨⟨(R u79 Z340 79),Z5218,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,Z6672,Z1452,Z1452⟩,Z2670,Z3745⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2947 113),(R Z4152 u100 100)⟩,⟨⟨(R u15 Z760 15),(R (R Z5777 u100 100) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2113 106),(R (R Z7498 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3233 63),(R (R (R Z4416 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4890,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z6294 u24 24) u88 88),Z1129,Z1129⟩,(R u49 Z2520 49),Z3536⟩,⟨⟨(R u1 Z414 1),Z5246,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z6761 u82 82),Z1499,Z1499⟩,(R u113 Z2739 113),Z3808⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1809,(R Z7173 u82 82),Z1809,Z1809⟩,Z3018,Z4206⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5874,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2197,(R (R Z7521 u24 24) u88 88),Z2197,Z2197⟩,(R u127 Z3258 127),(R Z4506 u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5103 u26 26) u90 90),Z139,Z139⟩,⟨Z1274,(R (R Z6390 u24 24) u88 88),Z1274,Z1274⟩,(R u113 Z2539 113),Z3619⟩,⟨⟨Z459,(R Z5308 u124 124),Z459,Z459⟩,⟨Z1535,(R (R Z6805 u24 24) u88 88),Z1535,Z1535⟩,(R u63 Z2814 63),Z3866⟩,⟨⟨Z688,(R (R Z5573 u26 26) u90 90),Z688,Z688⟩,⟨(R Z1843 u40 40),(R Z7235 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3087,(R Z4274 u100 100)⟩,⟨⟨Z952,Z6008,Z952,Z952⟩,⟨Z2241,(R (R Z7560 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3274 63),Z4630⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5170 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z6548 u98 98),Z1388,Z1388⟩,(R u49 Z2610 49),Z3665⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5342 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),Z4006⟩,⟨⟨(R u79 Z742 79),(R Z5648 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2029 u101 101),(R (R Z7317 u24 24) u88 88),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u127 Z3154 127),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨Z985,(R (R Z6116 u24 24) u88 88),Z985,Z985⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7791 u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3357,(R Z4714 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4754 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1006,(R Z6140 u101 101),Z1006,Z1006⟩,Z2352,Z3380⟩,⟨⟨(R Z272 u38 38),Z5196,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1394,(R Z6572 u101 101),Z1394,Z1394⟩,(R u113 Z2632 113),Z3684⟩,⟨⟨(R u79 Z556 79),(R Z5376 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u118 Z2896 118),Z4046⟩,⟨⟨(R u79 Z747 79),(R Z5716 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z7400 u24 24) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,Z3175,(R (R (R Z4384 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,(R (R Z6240 u24 24) u88 88),Z1071,Z1071⟩,Z2467,Z3467⟩,⟨⟨Z349,(R (R Z5227 u26 26) u90 90),Z349,Z349⟩,⟨Z1480,(R (R (R Z6717 u24 24) u70 70) u88 88),Z1480,Z1480⟩,(R (R Z2697 u100 100) u124 124),Z3760⟩,⟨⟨(R u76 Z610 76),(R Z5454 u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z7050 u82 82),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u113 Z2958 113),Z4170⟩,⟨⟨(R u15 Z768 15),(R (R Z5784 u100 100) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2165 106),(R (R (R Z7504 u24 24) u88 88) u101 101),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u63 Z3247 63),(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5061,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1171,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1171,Z1171⟩,(R u113 Z2528 113),Z3553⟩,⟨⟨(R u1 Z426 1),(R Z5266 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1508,Z6782,Z1508,Z1508⟩,(R u118 (R u102 Z2789 102) 118),Z3829⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1817,Z1817⟩,(R u127 Z3057 127),Z4238⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2212,(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),Z2212,Z2212⟩,(R u127 Z3263 127),Z4534⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5112 u26 26) u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1286 u90 90),(R Z6412 u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2545 49),Z3637⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z5317 u100 100),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1546,(R Z6843 u98 98),Z1546,Z1546⟩,(R u127 Z2840 127),Z3881⟩,⟨⟨Z695,(R (R Z5581 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1896 u38 38),(R Z7260 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3096,Z4298⟩,⟨⟨Z966,(R (R (R Z6047 u24 24) u70 70) u88 88),Z966,Z966⟩,⟨Z2259,Z7642,Z2259,Z2259⟩,(R u127 Z3299 127),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6172 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R (R Z2370 u38 38) u42 42),Z3397⟩,⟨⟨(R u15 Z315 15),Z5204,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1412,Z6600,Z1412,Z1412⟩,(R u113 Z2636 113),Z3703⟩,⟨⟨(R u76 Z595 76),(R (R Z5380 u100 100) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1651,(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),Z1651,Z1651⟩,(R u49 Z2920 49),Z4132⟩,⟨⟨(R u79 Z751 79),(R Z5750 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,(R (R Z7406 u24 24) u88 88),Z2083,Z2083⟩,Z3210,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4849 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6260,Z1076,Z1076⟩,(R Z2478 u40 40),Z3493⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5232 u26 26) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1490,(R Z6731 u82 82),Z1490,Z1490⟩,(R u49 Z2712 49),Z3764⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7083 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2976,Z4180⟩,⟨⟨(R u79 Z788 79),Z5824,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R Z7509 u24 24) u88 88),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,(R u127 Z3251 127),Z4482⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5069,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),(R (R Z6368 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2532 113),Z3594⟩,⟨⟨(R u65 Z441 65),(R Z5273 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1515,(R (R (R Z6796 u24 24) u88 88) u98 98),Z1515,Z1515⟩,(R u118 Z2794 118),Z3842⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1826,Z1826⟩,(R Z3068 u124 124),Z4250⟩,⟨⟨(R Z889 u26 26),(R (R Z5976 u24 24) u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2224,(R (R Z7534 u24 24) u88 88),Z2224,Z2224⟩,(R u63 Z3267 63),(R Z4566 u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5151 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1361,Z6460,Z1361,Z1361⟩,(R u118 (R u113 Z2568 113) 118),Z3644⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z5329 u26 26) u90 90),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1551 u90 90),(R (R Z6884 u70 70) u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u127 Z2849 127),(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5585 u26 26) u90 90),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1990,(R (R Z7293 u24 24) u88 88),Z1990,Z1990⟩,(R u63 Z3128 63),(R Z4308 u124 124)⟩,⟨⟨Z972,(R Z6059 u70 70),Z972,Z972⟩,⟨(R u76 Z2275 76),Z7726,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3318,(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4785 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6188 u82 82),Z1023,Z1023⟩,(R u63 (R u15 Z2420 15) 63),Z3418⟩,⟨⟨(R u79 Z331 79),(R (R Z5208 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1437 76),(R (R Z6615 u101 101) u110 110),(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2665,Z3729⟩,⟨⟨(R u76 Z602 76),(R Z5413 u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1656 u88 88),(R (R (R Z6954 u24 24) u70 70) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2940 113),Z4144⟩,⟨⟨(R u79 Z755 79),(R Z5767 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2108 u42 42),Z7425,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u118 Z3218 118),(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4865 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,(R Z6280 u110 110),Z1093,Z1093⟩,(R u49 Z2514 49),Z3506⟩,⟨⟨(R u104 Z397 104),Z5241,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1495,(R (R Z6754 u82 82) u98 98),Z1495,Z1495⟩,(R u118 (R u113 Z2727 113) 118),Z3793⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1787,(R (R (R Z7091 u24 24) u88 88) u110 110),Z1787,Z1787⟩,(R u106 Z2997 106),Z4192⟩,⟨⟨(R u79 Z792 79),Z5857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R Z7517 u24 24) u88 88),(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,(R u127 Z3255 127),Z4498⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5074 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z6384 u24 24) u88 88),Z1254,Z1254⟩,(R u113 Z2536 113),Z3615⟩,⟨⟨(R u65 Z450 65),Z5299,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1529,(R (R Z6801 u24 24) u88 88),Z1529,Z1529⟩,(R u118 (R u102 Z2799 102) 118),Z3860⟩,⟨⟨Z678,(R (R (R Z5550 u26 26) u90 90) u100 100),Z678,Z678⟩,⟨Z1833,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z1833,Z1833⟩,Z3084,Z4262⟩,⟨⟨Z948,Z5996,Z948,Z948⟩,⟨Z2237,(R (R (R Z7543 u24 24) u88 88) u101 101),Z2237,Z2237⟩,(R u63 Z3271 63),(R (R Z4582 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5155 u100 100) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R Z6536 u98 98),Z1376,Z1376⟩,(R u49 Z2597 49),Z3656⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6904 u70 70) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2859,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u15 Z732 15),(R (R Z5615 u100 100) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2009 104),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3151 127),Z4324⟩,⟨⟨Z979,(R Z6091 u70 70),Z979,Z979⟩,⟨Z2303,(R (R Z7763 u98 98) u110 110),Z2303,Z2303⟩,Z3328,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4815 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,(R (R Z6204 u82 82) u101 101),Z1053,Z1053⟩,(R u127 (R u79 Z2446 79) 127),Z3456⟩,⟨⟨(R u79 Z341 79),(R (R Z5222 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,Z6688,Z1470,Z1470⟩,Z2671,Z3746⟩,⟨⟨(R u76 Z606 76),(R (R Z5427 u26 26) u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6972 u70 70) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2952 113),Z4158⟩,⟨⟨(R u15 Z761 15),(R Z5779 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2115 106),(R (R Z7500 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3234 63),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z5057,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R Z1153 u24 24),(R Z6319 u101 101),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2524 49),Z3538⟩,⟨⟨(R u1 Z415 1),(R Z5258 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R (R Z6765 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2744 113),Z3823⟩,⟨⟨(R u15 Z634 15),(R (R Z5534 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3024 63),Z4208⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5882,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2198,(R (R (R Z7522 u24 24) u88 88) u98 98),Z2198,Z2198⟩,(R u127 Z3259 127),Z4510⟩⟩,⟨⟨⟨Z141,(R (R Z5104 u26 26) u90 90),Z141,Z141⟩,⟨Z1277,(R (R Z6392 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2540 113),Z3620⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5310 u124 124),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1536,Z6826,Z1536,Z1536⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨Z689,(R (R Z5574 u26 26) u90 90),Z689,Z689⟩,⟨Z1885,(R (R Z7248 u82 82) u98 98),Z1885,Z1885⟩,Z3091,(R Z4276 u100 100)⟩,⟨⟨Z960,Z6012,Z960,Z960⟩,⟨Z2242,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2242,Z2242⟩,(R u127 Z3292 127),Z4632⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5179,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1389,(R Z6552 u98 98),Z1389,Z1389⟩,(R u113 Z2621 113),Z3666⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5350 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6914 u70 70) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2884 u24 24) u40 40),Z4018⟩,⟨⟨(R u79 Z743 79),Z5694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z7319 u24 24) u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u127 Z3162 127),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨Z986,Z6120,Z986,Z986⟩,(R (R Z2343 u101 101) u110 110),Z3359,(R Z4716 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1016,Z6148,Z1016,Z1016⟩,Z2358,Z3392⟩,⟨⟨Z300,Z5197,Z300,Z300⟩,⟨Z1399,Z6582,Z1399,Z1399⟩,(R u113 Z2633 113),Z3686⟩,⟨⟨(R u79 Z557 79),(R Z5377 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u118 (R u104 Z2897 104) 118),Z4122⟩,⟨⟨(R u79 Z748 79),Z5739,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z3177,(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4825 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z6244,Z1072,Z1072⟩,Z2470,Z3488⟩,⟨⟨Z353,(R (R Z5229 u26 26) u90 90),Z353,Z353⟩,⟨Z1481,(R Z6719 u70 70),Z1481,Z1481⟩,(R (R Z2698 u100 100) u124 124),Z3761⟩,⟨⟨(R u76 Z611 76),(R Z5469 u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7054 u24 24) u88 88),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2961,Z4172⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5785 u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z2166 106),(R (R Z7506 u24 24) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3248 127),Z4454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1174,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1174,Z1174⟩,(R u113 Z2529 113),Z3560⟩,⟨⟨(R u65 Z434 65),Z5267,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,(R (R Z6793 u24 24) u88 88),Z1509,Z1509⟩,(R u118 Z2790 118),Z3830⟩,⟨⟨(R u79 Z656 79),(R (R Z5541 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1820,Z1820⟩,(R u127 Z3061 127),Z4240⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2214,(R (R (R Z7528 u24 24) u88 88) u98 98),Z2214,Z2214⟩,Z3264,Z4538⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1341,Z6428,Z1341,Z1341⟩,(R u49 Z2549 49),Z3639⟩,⟨⟨(R u76 Z486 76),Z5323,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1547 u90 90),Z6851,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2841 127),Z3883⟩,⟨⟨Z703,(R (R (R Z5582 u26 26) u90 90) u124 124),Z703,Z703⟩,⟨Z1897,(R Z7284 u82 82),Z1897,Z1897⟩,Z3097,Z4302⟩,⟨⟨Z967,(R (R (R Z6048 u24 24) u70 70) u88 88),Z967,Z967⟩,⟨(R Z2263 u42 42),(R Z7692 u98 98),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3300 127),Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1020 u82 82),(R Z1020 u82 82)⟩,Z2401,Z3399⟩,⟨⟨(R u15 Z318 15),Z5205,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1425,(R Z6607 u101 101),Z1425,Z1425⟩,Z2645,Z3719⟩,⟨⟨(R u76 Z599 76),(R Z5381 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1653 u88 88),(R (R (R Z6950 u24 24) u70 70) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u49 Z2921 49),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z5763 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2096,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2096,Z2096⟩,(R u118 Z3212 118),(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4855,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1081,(R Z6264 u101 101),Z1081,Z1081⟩,(R Z2479 u40 40),Z3495⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5233 u26 26) u90 90) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1491,(R Z6748 u82 82),Z1491,Z1491⟩,(R u49 Z2717 49),Z3765⟩,⟨⟨(R u76 Z615 76),(R (R Z5517 u26 26) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1765,(R (R Z7084 u24 24) u88 88),Z1765,Z1765⟩,(R Z2986 u42 42),Z4186⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5828,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R Z7511 u24 24) u88 88),(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,(R u127 Z3252 127),Z4484⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z6372 u24 24) u88 88) u101 101),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2533 113),Z3596⟩,⟨⟨(R u65 Z446 65),(R Z5274 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R (R Z6797 u24 24) u88 88),Z1516,Z1516⟩,(R u118 (R u102 Z2795 102) 118),Z3847⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R (R (R (R Z7207 u24 24) u82 82) u88 88) u101 101),Z1827,Z1827⟩,Z3073,Z4252⟩,⟨⟨Z917,Z5980,Z917,Z917⟩,⟨Z2229,(R (R (R Z7535 u24 24) u88 88) u110 110),Z2229,Z2229⟩,(R u63 Z3268 63),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5152 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1369,(R Z6463 u101 101),Z1369,Z1369⟩,(R u113 Z2569 113),Z3645⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R Z1552 u90 90),(R (R (R Z6887 u24 24) u70 70) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u127 Z2850 127),Z3978⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z5586 u26 26) u90 90) u124 124),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1999 u40 40),(R (R Z7307 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3137 63),Z4310⟩,⟨⟨Z973,(R (R Z6063 u70 70) u98 98),Z973,Z973⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7731,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3320,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4788,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z6196 u82 82) u98 98),Z1025,Z1025⟩,(R u63 (R u15 Z2421 15) 63),Z3420⟩,⟨⟨(R u79 Z334 79),Z5211,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6619 u101 101),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,Z2666,Z3735⟩,⟨⟨(R u76 Z603 76),(R Z5415 u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1657 u88 88),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2943 113),Z4146⟩,⟨⟨(R u79 Z757 79),(R Z5774 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2110 106),(R (R Z7489 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u118 Z3221 118),(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4866 u100 100) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u118 Z1111 118),Z6284,(R u118 Z1111 118),(R u118 Z1111 118)⟩,(R u49 Z2515 49),Z3517⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5243,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1496,(R Z6755 u82 82),Z1496,Z1496⟩,(R u118 (R u113 Z2731 113) 118),Z3794⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,(R (R Z7092 u24 24) u88 88),Z1788,Z1788⟩,(R u106 Z3008 106),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u79 Z794 79),Z5859,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2189,(R (R (R Z7518 u24 24) u88 88) u110 110),Z2189,Z2189⟩,(R u127 Z3256 127),Z4500⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5078 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2537 113),Z3617⟩,⟨⟨(R u65 Z452 65),(R Z5301 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1530,(R (R (R Z6802 u24 24) u88 88) u110 110),Z1530,Z1530⟩,(R u118 Z2801 118),Z3861⟩,⟨⟨Z684,(R (R Z5563 u26 26) u90 90),Z684,Z684⟩,⟨Z1834,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1834,Z1834⟩,Z3085,Z4266⟩,⟨⟨Z950,(R Z5999 u101 101),Z950,Z950⟩,⟨Z2238,(R (R Z7554 u24 24) u88 88),Z2238,Z2238⟩,(R u63 Z3272 63),(R (R Z4584 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5156 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z6539 u98 98) u101 101),Z1382,Z1382⟩,(R u49 Z2598 49),Z3661⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5339 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2880 u40 40) u54 54),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),Z5640,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2010 104),(R (R Z7315 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3152 127),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨Z980,(R Z6103 u82 82),Z980,Z980⟩,⟨Z2304,(R Z7767 u98 98),Z2304,Z2304⟩,Z3352,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z6219 u82 82) u110 110),Z1063,Z1063⟩,(R u127 (R u79 Z2447 79) 127),Z3458⟩,⟨⟨(R u79 Z343 79),(R (R Z5223 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R Z6713 u70 70),Z1471,Z1471⟩,(R (R Z2694 u100 100) u124 124),Z3756⟩,⟨⟨(R u76 Z607 76),(R (R Z5428 u26 26) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6979 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2953 113),Z4160⟩,⟨⟨(R u15 Z762 15),(R (R Z5781 u100 100) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2116 106),(R (R Z7501 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3238 63),(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z5058,Z88,Z88⟩,⟨(R Z1154 u24 24),(R (R Z6352 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2525 113),Z3540⟩,⟨⟨(R u1 Z421 1),Z5262,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1502,Z6767,Z1502,Z1502⟩,(R u118 Z2781 118),Z3826⟩,⟨⟨(R u79 Z645 79),(R (R Z5536 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R Z7176 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3025 63),(R Z4214 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5914 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2204,(R (R (R (R Z7523 u24 24) u88 88) u98 98) u101 101),Z2204,Z2204⟩,(R u127 Z3260 127),(R Z4514 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5105 u26 26) u90 90) u100 100),Z160,Z160⟩,⟨(R Z1282 u90 90),(R (R Z6399 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2541,Z3632⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z5312 u124 124),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1540,(R Z6829 u98 98),Z1540,Z1540⟩,(R u63 Z2820 63),Z3874⟩,⟨⟨Z690,(R (R (R Z5575 u26 26) u90 90) u124 124),Z690,Z690⟩,⟨(R Z1892 u38 38),(R (R Z7252 u82 82) u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3092,Z4282⟩,⟨⟨Z961,Z6028,Z961,Z961⟩,⟨Z2247,(R (R Z7565 u24 24) u88 88),Z2247,Z2247⟩,(R u127 Z3293 127),Z4634⟩⟩,⟨⟨⟨Z261,(R Z5190 u124 124),Z261,Z261⟩,⟨Z1390,(R (R Z6555 u98 98) u110 110),Z1390,Z1390⟩,(R u113 Z2622 113),Z3670⟩,⟨⟨(R u79 Z550 79),(R Z5363 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R Z6917 u70 70),Z1606,Z1606⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),Z4026⟩,⟨⟨(R u79 Z744 79),(R Z5713 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z7340,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3163 127),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨Z990,(R Z6132 u98 98),Z990,Z990⟩,(R Z2344 u110 110),Z3375,Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6156 u110 110),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2364,Z3393⟩,⟨⟨(R u15 Z308 15),(R Z5198 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,Z6584,Z1401,Z1401⟩,(R u113 Z2634 113),Z3688⟩,⟨⟨(R u76 Z593 76),(R Z5378 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1644,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1644,Z1644⟩,(R u118 (R u104 Z2899 104) 118),Z4124⟩,⟨⟨(R u79 Z749 79),Z5747,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7402 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R Z3201 u54 54),(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,Z6248,Z1074,Z1074⟩,(R Z2475 u40 40),Z3489⟩,⟨⟨Z354,(R (R Z5230 u26 26) u90 90),Z354,Z354⟩,⟨Z1482,(R Z6720 u70 70),Z1482,Z1482⟩,(R (R Z2699 u100 100) u124 124),Z3762⟩,⟨⟨(R u76 Z612 76),(R (R Z5471 u100 100) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1735 u38 38),(R (R Z7068 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2965,Z4174⟩,⟨⟨(R u79 Z786 79),(R (R Z5786 u100 100) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2172 106),(R (R Z7507 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3249 127),Z4470⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5063 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2530 113),Z3589⟩,⟨⟨(R u65 Z437 65),(R Z5269 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R (R Z6794 u24 24) u88 88),Z1510,Z1510⟩,(R u118 (R u102 Z2791 102) 118),Z3831⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1821,Z1821⟩,(R u127 Z3062 127),Z4244⟩,⟨⟨Z887,Z5968,Z887,Z887⟩,⟨Z2217,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2217,Z2217⟩,(R u63 Z3265 63),Z4542⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5114 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1343,Z6448,Z1343,Z1343⟩,(R u49 Z2550 49),Z3641⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z5327 u26 26) u90 90),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1548 u90 90),Z6875,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u127 Z2846 127),Z3885⟩,⟨⟨(R Z718 u70 70),(R (R Z5583 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1977,(R (R Z7287 u82 82) u110 110),Z1977,Z1977⟩,Z3124,Z4304⟩,⟨⟨Z969,(R Z6051 u70 70),Z969,Z969⟩,⟨(R u106 Z2269 106),(R Z7694 u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3316 u124 124),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4782 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3412⟩,⟨⟨(R u15 Z320 15),(R Z5206 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1426 76),(R Z6608 u101 101),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2647,Z3722⟩,⟨⟨(R u76 Z600 76),Z5404,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1654 u88 88),(R (R (R (R Z6951 u24 24) u70 70) u88 88) u101 101),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2926 49),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5764 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2104 u42 42),(R (R Z7408 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u118 Z3214 118),(R (R Z4406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4857 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z6272,Z1082,Z1082⟩,(R u104 Z2497 104),Z3496⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5234 u26 26) u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1492,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1492,Z1492⟩,(R u49 Z2719 49),Z3767⟩,⟨⟨(R u76 Z616 76),(R (R Z5518 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1770,(R (R (R Z7085 u24 24) u88 88) u98 98),Z1770,Z1770⟩,(R (R Z2989 u26 26) u42 42),Z4188⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5833 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,(R u127 Z3253 127),Z4490⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5071 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R (R Z6380 u24 24) u88 88),Z1181,Z1181⟩,(R u113 Z2534 113),Z3613⟩,⟨⟨(R u65 Z447 65),(R (R Z5275 u100 100) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1520,(R (R (R Z6798 u24 24) u88 88) u101 101),Z1520,Z1520⟩,(R u118 (R u102 Z2796 102) 118),Z3848⟩,⟨⟨Z669,(R (R (R Z5548 u26 26) u90 90) u100 100),Z669,Z669⟩,⟨Z1828,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1828,Z1828⟩,Z3075,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z922,Z5984,Z922,Z922⟩,⟨Z2235,(R (R Z7536 u24 24) u88 88),Z2235,Z2235⟩,(R u63 Z3269 63),(R Z4574 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5153 u100 100),Z194,Z194⟩,⟨Z1371,Z6472,Z1371,Z1371⟩,(R u118 (R u113 Z2572 113) 118),Z3651⟩,⟨⟨Z512,(R (R Z5336 u26 26) u90 90),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6901 u70 70) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2852 127),Z3982⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z5598 u100 100),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z2001 u40 40),(R (R Z7308 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3138 63),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z6071 u70 70) u101 101),Z974,Z974⟩,⟨Z2295,(R Z7736 u98 98),Z2295,Z2295⟩,Z3324,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4789 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R Z6200 u82 82),Z1048,Z1048⟩,(R u127 (R u79 Z2437 79) 127),Z3452⟩,⟨⟨(R u79 Z335 79),(R Z5212 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R Z6628 u101 101),Z1447,Z1447⟩,Z2667,Z3742⟩,⟨⟨(R u76 Z604 76),(R (R Z5420 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2946 113),(R Z4150 u100 100)⟩,⟨⟨Z758,(R Z5775 u100 100),Z758,Z758⟩,⟨(R u106 Z2112 106),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z3226 u110 110),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4867 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z6292,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u49 Z2518 49),Z3525⟩,⟨⟨Z406,Z5244,Z406,Z406⟩,⟨Z1497,(R Z6759 u82 82),Z1497,Z1497⟩,(R u118 (R u113 Z2733 113) 118),Z3799⟩,⟨⟨(R u15 Z630 15),(R (R Z5531 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,(R (R Z7094 u24 24) u88 88),Z1789,Z1789⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨Z811,(R Z5869 u124 124),Z811,Z811⟩,⟨Z2191,(R (R Z7519 u24 24) u88 88),Z2191,Z2191⟩,(R u127 Z3257 127),Z4502⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5088 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),(R (R Z6389 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2538 113),Z3618⟩,⟨⟨Z455,Z5307,Z455,Z455⟩,⟨Z1534,(R (R Z6803 u24 24) u88 88),Z1534,Z1534⟩,Z2806,Z3864⟩,⟨⟨Z686,(R (R (R Z5564 u26 26) u90 90) u124 124),Z686,Z686⟩,⟨Z1838,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1838,Z1838⟩,Z3086,Z4270⟩,⟨⟨Z951,(R Z6000 u101 101),Z951,Z951⟩,⟨Z2240,(R (R Z7558 u24 24) u88 88),Z2240,Z2240⟩,(R u63 Z3273 63),(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5166,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,(R (R Z6540 u98 98) u101 101),Z1387,Z1387⟩,(R u49 Z2608 49),Z3663⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5341,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6908 u70 70) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),Z4002⟩,⟨⟨(R u15 Z741 15),(R Z5645 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2013 104),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u127 Z3153 127),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨Z984,Z6108,Z984,Z984⟩,⟨Z2318,Z7788,Z2318,Z2318⟩,Z3355,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4822 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R Z6232 u82 82),Z1064,Z1064⟩,Z2454,Z3463⟩,⟨⟨(R u79 Z344 79),(R (R Z5224 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R (R Z6714 u70 70) u82 82),Z1478,Z1478⟩,(R Z2695 u124 124),Z3758⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2955 113),Z4166⟩,⟨⟨(R u15 Z766 15),(R Z5782 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2119 106),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3241 63),Z4422⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5059 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z6354 u24 24) u88 88),Z1167,Z1167⟩,(R u113 Z2526 113),Z3542⟩,⟨⟨(R u1 Z423 1),Z5264,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1503,Z6776,Z1503,Z1503⟩,(R u118 (R u102 Z2782 102) 118),Z3827⟩,⟨⟨(R u79 Z646 79),(R (R Z5538 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R Z7185 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3037 63),(R Z4216 u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5922 u101 101),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2209,(R (R (R Z7525 u24 24) u88 88) u98 98),Z2209,Z2209⟩,(R u127 Z3261 127),Z4522⟩⟩,⟨⟨⟨Z164,(R (R Z5110 u26 26) u90 90),Z164,Z164⟩,⟨(R Z1283 u90 90),(R (R Z6400 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2543 49),Z3633⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z5313 u26 26) u90 90),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1541,Z6834,Z1541,Z1541⟩,(R u63 Z2823 63),Z3875⟩,⟨⟨Z691,(R (R Z5577 u26 26) u90 90),Z691,Z691⟩,⟨(R Z1893 u38 38),(R (R Z7254 u82 82) u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3094,Z4290⟩,⟨⟨Z964,(R Z6043 u70 70),Z964,Z964⟩,⟨Z2248,Z7638,Z2248,Z2248⟩,(R u127 Z3294 127),Z4636⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5194 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1392,(R Z6568 u98 98),Z1392,Z1392⟩,(R u113 Z2623 113),Z3680⟩,⟨⟨(R u79 Z551 79),Z5369,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z6918 u24 24) u70 70) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u118 Z2886 118),Z4030⟩,⟨⟨(R u79 Z745 79),(R Z5714 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z7398 u24 24) u88 88),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3164 127),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨Z1004,Z6136,Z1004,Z1004⟩,(R (R Z2345 u101 101) u110 110),Z3376,Z4720⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20142 ok20142)
