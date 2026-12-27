import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 119311441748167) (lf 76968364376076) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259417176) (lf 12617318460) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11476770955) (lf 963849490866044944) (lf 11476770955) (lf 11476770955)) (node (lf 12282388631) (lf 1117015860944044116) (lf 12282388631) (lf 12282388631)) (node (lf 138553499271372) (lf 9932423188) (lf 138553499271372) (lf 138553499271372)) (lf 1958111)) (node (node (lf 12013707411) (lf 963870381587218456) (lf 12013707411) (lf 12013707411)) (node (lf 2105537) (lf 1004406082942500914) (lf 2105537) (lf 2105537)) (node (lf 7986798631) (lf 972875381952888868) (lf 7986798631) (lf 7986798631)) (lf 3490077)) (node (node (lf 33537050976269) (lf 105564793733166) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509478091) (lf 945837291111350280) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 1098993765584617510) (lf 1974385) (lf 1974385)) (lf 3391829))) (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 8043645209526441345082) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348761) (lf 1098955282677284876) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 134153572876356) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887797105876965343236) (lf 131951059927056) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916399648923) (lf 122610042732552) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922200) (lf 7231970434992514236436) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 17249050849)) (node (node (lf 83418980732527781374738436) (lf 109956800512024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840344261) (lf 13154115652) (lf 125907840344261) (lf 125907840344261)) (node (lf 8255283307) (lf 909835981346619428) (lf 8255283307) (lf 8255283307)) (lf 3309863)) (node (node (lf 10805813389) (lf 109963645616186) (lf 10805813389) (lf 10805813389)) (node (lf 130305886871693) (lf 846770192460890120) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 118758665027626) (lf 16846332147) (lf 16846332147)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 1335380) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 1080969471202066496) (lf 16174817455) (lf 16174817455)) (node (lf 136904298930391) (lf 9002893890470824935436) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105067245805) (lf 134153707094086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1171471) (lf 10469212184) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 1004406080929234964) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 7969903248337021779988) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 12282159239) (lf 1117010363385823256) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 1564776) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722712141) (lf 129749620686884) (lf 62129722712141) (lf 62129722712141)) (lf 3350935)) (node (node (lf 1319063) (lf 112163608428616) (lf 1319063) (lf 1319063)) (node (lf 1071978770998018190) (lf 891820483057057800) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 108863597101106) (lf 139104933028083) (lf 139104933028083)) (lf 3195245))) (node (node (node (lf 40133315338247) (lf 1008916274136809539) (lf 40133315338247) (lf 40133315338247)) (node (lf 1089973376418857106) (lf 1135017065582329928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14698569931) (lf 81366410887188) (lf 14698569931) (lf 14698569931)) (node (lf 1056887) (lf 134154915053656) (lf 1056887) (lf 1056887))) (node (node (lf 9346855575561) (lf 12482723864) (lf 9346855575561) (lf 9346855575561)) (node (lf 516155) (lf 134155384815652) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 103358119854116) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 3959660571) (lf 123155772080156) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745221) (lf 846753699786227720) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135037413930598604) (lf 1098981670956531750) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227975)) (node (node (lf 4362346521) (lf 13825114190) (lf 4362346521) (lf 4362346521)) (node (lf 64327403610195) (lf 972892974139195400) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 1098976173398753330) (lf 16712130803) (lf 16712130803)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 286744) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 138554572243056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 135804116164807) (lf 882782497342259212) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 9002956967253887303740) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11476885643) (lf 1134986279256260624) (lf 11476885643) (lf 11476885643)) (node (lf 1581239) (lf 14965792806) (lf 1581239) (lf 1581239)) (node (lf 138553096503452) (lf 1062930883167961108) (lf 138553096503452) (lf 138553096503452)) (lf 8658067577)) (node (node (lf 12013756563) (lf 864793387331960856) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 11946156082) (lf 614467) (lf 614467)) (node (lf 135255904018630) (lf 891816085010481188) (lf 135255904018630) (lf 135255904018630)) (lf 3473695)) (node (node (lf 10478020865789331144716) (lf 136351119769646) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8634058123378647646346) (lf 1098959680723648520) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 97867943788586) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3424599))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1135009369000935482) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287332425) (lf 801717706465624076) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315707) (lf 9002956971651933814852) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321394720907) (lf 7084387473004291375120) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816351084699) (lf 122604942049292) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 9002857866071852417044) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249018049)) (node (node (lf 10000416900) (lf 927853678659469336) (lf 10000416900) (lf 10000416900)) (node (lf 1026932878649893058) (lf 1062972120760156228) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040960235) (lf 1062958370958917668) (lf 16040960235) (lf 16040960235)) (lf 3244331)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (node (lf 15906480269) (lf 846774590507466760) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 1098971775352242218) (lf 16577880243) (lf 16577880243)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660560) (lf 8265105220901695832128) (lf 131954281660560) (lf 131954281660560)) (node (lf 123159866687688) (lf 115458116829196) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105067180221) (lf 13556842570) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3154239495) (lf 864776894657298456) (lf 3154239495) (lf 3154239495)) (node (lf 8389140541) (lf 1099000914557960212) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 129752305074196) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 13745439023113) (lf 1117015860944044056) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489772093634) (lf 15838576735) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144652) (lf 882798990016725030) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473729)) (node (node (lf 1269903) (lf 123158724870216) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 972885277557686280) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105330) (lf 909824988243640370) (lf 138555110105330) (lf 138555110105330)) (lf 3375473))) (node (node (node (lf 79791760533807327459983364) (lf 1008923970718318659) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7852236851) (lf 9150593976835685220424) (lf 7852236851) (lf 7852236851)) (node (lf 138003407855819) (lf 882786895388770324) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8707836095766389784658) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956877) (lf 13825064984) (lf 9731956877) (lf 9731956877)) (node (lf 1564859) (lf 122608700391462) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 134148203528228) (lf 7852564549) (lf 7852564549)) (lf 3522833)) (node (node (lf 10537361555) (lf 864776895999770652) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535098123534404) (lf 972854491231649800) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584210991) (lf 972885277557686310) (lf 7584210991) (lf 7584210991)) (lf 3162443)) (node (node (lf 6510092321) (lf 138552290541646) (lf 6510092321) (lf 6510092321)) (node (lf 64327135158293) (lf 1098997064119549960) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 7748515319844572790844) (lf 16577880279) (lf 16577880279)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 102258473984024) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150593962542034059310) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 1062926485121433612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 1098981670956892220) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 16644571318) (lf 14965587976) (lf 16644571318) (lf 16644571318)) (node (lf 778331) (lf 765693307493105684) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 1220629) (lf 927847081589604376) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 1004410481660166204) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 1098981670956531748) (lf 62129454227529) (lf 62129454227529)) (lf 3195173)) (node (node (lf 10537361557) (lf 112162400469046) (lf 10537361557) (lf 10537361557)) (node (lf 42336231399437) (lf 107756703219720) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 7305793452179133595690) (lf 7852679251) (lf 7852679251)) (lf 3178841))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 900825484228100160) (lf 11745452175) (lf 11745452175)) (node (lf 48933972287513) (lf 7969840193544191967244) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727732084797) (lf 1062957271447568452) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 112709673787525) (lf 8043645186436697161744) (lf 112709673787525) (lf 112709673787525)) (node (lf 9224227824150620029098) (lf 12818939916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 7969876226739257507860) (lf 876645) (lf 876645)) (lf 9482761497348356702400)) (node (node (lf 1677910035) (lf 1080977167783411736) (lf 1677910035) (lf 1677910035)) (node (lf 1026932878448541828) (lf 14966931530) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 14093533220) (lf 16040943819) (lf 16040943819)) (lf 3457327)) (node (node (lf 270359) (lf 113262583201856) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 97863514603528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 846774593460338738) (lf 2007157) (lf 2007157)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (node (lf 7717969971) (lf 9150666030031676768320) (lf 7717969971) (lf 7717969971)) (node (lf 136354476007624) (lf 134149814779916) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249050861) (lf 9002983996548232970314) (lf 17249050861) (lf 17249050861))) (node (node (lf 13892722831) (lf 85767544340504) (lf 13892722831) (lf 13892722831)) (node (lf 139101174472891) (lf 516132) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 8707809040083765051412) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 48930482233353) (lf 102265050841116) (lf 48930482233353) (lf 48930482233353)) (node (lf 8486466157489704943750) (lf 16376389748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 882803388063301670) (lf 139104396091627) (lf 139104396091627)) (lf 3178821)) (node (node (lf 1564823) (lf 113263388508236) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222074355730) (lf 972886377069330440) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 11946229810) (lf 2023543) (lf 2023543)) (lf 3482023))) (node (node (node (lf 9740205143287027277828) (lf 9663873040) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4093943829) (lf 1117004865827668044) (lf 4093943829) (lf 4093943829)) (node (lf 15101288605) (lf 945837291111481364) (lf 15101288605) (lf 15101288605)) (node (lf 2105567) (lf 1062968266563846232) (lf 2105567) (lf 2105567))) (node (node (lf 1543675923) (lf 15033171992) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702560) (lf 1826854) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676933) (lf 93465468026916) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 12550627475) (lf 927827290783072284) (lf 12550627475) (lf 12550627475)) (node (lf 14497161414) (lf 81366276538376) (lf 14497161414) (lf 14497161414)) (node (lf 16175194319) (lf 1098987168514752550) (lf 16175194319) (lf 16175194319)) (lf 3408207)) (node (node (lf 15100813457) (lf 16643981396) (lf 15100813457) (lf 15100813457)) (node (lf 64327135043605) (lf 666609713215078412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 9002893916859104002108) (lf 16577650871) (lf 16577650871)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 113254932701208) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 7527172402059630149686) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882133) (lf 882782497342275596) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 9002920942854914785348) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559941) (lf 109960827043856) (lf 15944059559941) (lf 15944059559941)) (node (lf 67624059232299) (lf 122609103093768) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 97866467393556) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 1946361877) (lf 1008911876090232856) (lf 1946361877) (lf 1946361877)) (node (lf 97926090784102505085681668) (lf 1004421476776607804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 972885277557686308) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3326245)) (node (node (lf 88521223348365) (lf 123157516910646) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886871749) (lf 6979616776) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 108863060230186) (lf 8255332403) (lf 8255332403)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 13690830883) (lf 1409392645) (lf 1409392645)) (node (lf 1581231) (lf 7896134310629814681664) (lf 1581231) (lf 1581231)) (node (lf 66526963769369) (lf 107761535320076) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 115462009143366) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 918813498284261508) (lf 9150503874056812068880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1548349) (lf 122604942589964) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 108861583835156) (lf 843811) (lf 843811)) (lf 3219847)) (node (node (lf 3691175955) (lf 136347495596056) (lf 3691175955) (lf 3691175955)) (node (lf 98531217785703672605851654) (lf 1099000918181838922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 16375513124) (lf 15772246187) (lf 15772246187)) (lf 3424567)) (node (node (lf 188431) (lf 123158187999296) (lf 188431) (lf 188431)) (node (lf 131405532684431) (lf 891816085010481160) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389599349) (lf 7969876243231931924530) (lf 8389599349) (lf 8389599349)) (lf 3228009))) (node (node (node (lf 13355835527) (lf 1008911880586788928) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 9150503904843137646664) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696389844703002698) (lf 8707836057283482812428) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139104664527037) (lf 129756465823826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13892706439) (lf 1080949679992307736) (lf 13892706439) (lf 13892706439)) (node (lf 138551351550138) (lf 115455096930340) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876069) (lf 9002983966861419020308) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 10330573015638421454856) (lf 113260167282716) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 40136939708425) (lf 1099000919121363032) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 882808885621522470) (lf 139104396091597) (lf 139104396091597)) (lf 3293509)) (node (node (lf 2214830097) (lf 123158993305676) (lf 2214830097) (lf 2214830097)) (node (lf 1089988771729391762) (lf 14496235528) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 945853785262669874) (lf 7986896983) (lf 7986896983)) (lf 3277173))) (node (node (node (lf 2885902347) (lf 864770297587499024) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 16980385997) (lf 1098959680723779604) (lf 16980385997) (lf 16980385997)) (lf 2056383)) (node (node (lf 5570256915) (lf 864786790262095896) (lf 5570256915) (lf 5570256915)) (node (lf 1441222253865320480) (lf 134155384815654) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449944167) (lf 891810587452260388) (lf 7449944167) (lf 7449944167)) (lf 3522841)) (node (node (lf 14698373275) (lf 1116978477548601372) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385855918146) (lf 846758097832804360) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 14496235558) (lf 16040911055) (lf 16040911055)) (lf 3539279)) (node (node (lf 303139) (lf 136353804124246) (lf 303139) (lf 303139)) (node (lf 1761367) (lf 7748299120674179547148) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 111063291478076) (lf 66528306077785) (lf 66528306077785)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 135804250415315) (lf 765688905285795852) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 129754989428796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13624254603) (lf 981863889643962384) (lf 13624254603) (lf 13624254603)) (node (lf 16577388723) (lf 1135030259721961556) (lf 16577388723) (lf 16577388723)) (node (lf 123159933714588) (lf 945837291111497748) (lf 123159933714588) (lf 123159933714588)) (lf 1958079)) (node (node (lf 14161191059) (lf 981884780365135896) (lf 14161191059) (lf 14161191059)) (node (lf 17248559265) (lf 1004410480989077554) (lf 17248559265) (lf 17248559265)) (node (lf 6912794663) (lf 97863514603556) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 10477894764999764770828) (lf 112161863598126) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634058124478226456770) (lf 972858889278226440) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 1098997064119549990) (lf 62129856946281) (lf 62129856946281)) (lf 3424597))) (node (node (node (lf 1204363) (lf 837759151358033948) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 8265006138411358617658) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882121) (lf 6936777489418304241676) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 7969939303522319876164) (lf 16980599019) (lf 16980599019))) (node (node (lf 9887797112474236461066) (lf 136349106503696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 138001394393267) (lf 129757338238984) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457315872) (lf 103364025614356) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 17249050817)) (node (node (lf 85771907383428) (lf 963880277192015896) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342661) (lf 14966882372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742795) (lf 13288128548) (lf 7315742795) (lf 7315742795)) (lf 3326247)) (node (node (lf 12684894365) (lf 112162668904506) (lf 12684894365) (lf 12684894365)) (node (lf 15906480325) (lf 882798990016725000) (lf 15906480325) (lf 15906480325)) (node (lf 16443662547) (lf 11409358890) (lf 16443662547) (lf 16443662547)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (node (lf 1581201) (lf 1116998268757901376) (lf 1581201) (lf 1581201)) (node (lf 136903762043081) (lf 108861046964236) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599029) (lf 972886378143219782) (lf 16980599029) (lf 16980599029))) (node (node (lf 1140973579) (lf 783712100156669976) (lf 1140973579) (lf 1140973579)) (node (lf 8389107771) (lf 12819005460) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 115458653700116) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 14429642887) (lf 1008926169741606936) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 852063) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 134148204068900) (lf 68727060930637) (lf 68727060930637)) (lf 3375425)) (node (node (lf 1319055) (lf 113263120072776) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 909834881834975240) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 9002902918560800620594) (lf 139104933028069) (lf 139104933028069)) (lf 3244397))) (node (node (node (lf 13745036271621) (lf 112155823800355) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273685835922) (lf 8265105225299742343240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16846119123) (lf 765693303332306964) (lf 16846119123) (lf 16846119123)) (node (lf 1007735) (lf 15838576744) (lf 1007735) (lf 1007735))) (node (node (lf 18143082815497) (lf 12885426200) (lf 18143082815497) (lf 18143082815497)) (node (lf 516151) (lf 122606955348006) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 108856349081636) (lf 7852630117) (lf 7852630117)) (lf 3440913)) (node (node (lf 6107144219) (lf 131951865233436) (lf 6107144219) (lf 6107144219)) (node (lf 48933166948361) (lf 882782497342062600) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135039063399366860) (lf 909834881834975270) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3293511)) (node (node (lf 6509830169) (lf 123159127523406) (lf 6509830169) (lf 6509830169)) (node (lf 48933972369429) (lf 1098993765584617480) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 7305793462074738245692) (lf 16712130791) (lf 16712130791)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 1335320) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 138555109113976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9076798002144061571270) (lf 909804095509135372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018101) (lf 972880880585080892) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 16711688375) (lf 122604941836296) (lf 16711688375) (lf 16711688375)) (node (lf 138553499156636) (lf 1098959680723795988) (lf 138553499156636) (lf 138553499156636)) (lf 8658067569)) (node (node (lf 14161240211) (lf 927843783054671896) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 1004421476105519154) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 12616957988) (lf 66528037642343) (lf 66528037642343)) (lf 3490079)) (node (node (lf 10478020867438799912972) (lf 138550143057966) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8634058124478159274122) (lf 93461307228168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 7231970447087142141994) (lf 16175194349) (lf 16175194349)) (lf 3473751))) (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 9150566947541339553850) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769429) (lf 7231970430594467725324) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 972885278631592004) (lf 16846250171) (lf 16846250171))) (node (node (lf 112709673787531) (lf 7600923328666862616592) (lf 112709673787531) (lf 112709673787531)) (node (lf 138001260109995) (lf 1004400582834143244) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272225) (lf 7305793440084505690132) (lf 15101272225) (lf 15101272225)) (lf 17248952545)) (node (node (lf 85771907383428) (lf 112155823800344) (lf 85771907383428) (lf 85771907383428)) (node (lf 918844288368394372) (lf 1099000917779185732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16846266603) (lf 1098987168514752548) (lf 16846266603) (lf 16846266603)) (lf 3309867)) (node (node (lf 12684861581) (lf 138550948364346) (lf 12684861581) (lf 12684861581)) (node (lf 1062962225558880396) (lf 882803388063301640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315731) (lf 7231970451485188653106) (lf 16846315731) (lf 16846315731)) (lf 3539297))) (node (node (node (lf 107762072780933) (lf 16107462768) (lf 107762072780933) (lf 107762072780933)) (node (lf 1466419) (lf 9150548936441364922432) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 118756651761676) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980598973) (lf 129755928952906) (lf 16980598973) (lf 16980598973))) (node (node (lf 5301985295) (lf 900805692213133336) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 14965588004) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 48929945346069) (lf 1135039055815114776) (lf 48929945346069) (lf 48929945346069)) (node (lf 7896134315035445444742) (lf 15839518828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408012) (lf 11408850982) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506497)) (node (node (lf 1564827) (lf 131954818023496) (lf 1564827) (lf 1564827)) (node (lf 102157552558725185994768402) (lf 1062957271447273480) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136355885498596) (lf 9002920932959310135346) (lf 136355885498596) (lf 136355885498596)) (lf 3408241))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044099) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3422855189) (lf 9298276015816687157320) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 891794094777729044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 9002984000946279481426) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 688152) (lf 10805715085) (lf 10805715085)) (node (lf 1564855) (lf 122608834625574) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 882798990016725028) (lf 7852564517) (lf 7852564517)) (lf 3277077)) (node (node (lf 10537361547) (lf 8265006121918684200988) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125765) (lf 76972793364488) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 1062957271447273510) (lf 7449731119) (lf 7449731119)) (lf 3244363)) (node (node (lf 10805813393) (lf 14362001492) (lf 10805813393) (lf 10805813393)) (node (lf 64327403610181) (lf 129749620686856) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 7969876248729490063420) (lf 16577880247) (lf 16577880247)) (lf 3244411)))) (node (node (node (node (lf 1138821) (lf 105557411520536) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 9298276001523035996206) (lf 58827831894059) (lf 58827831894059)) (node (lf 1777753) (lf 1098955282677268492) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559947) (lf 100065222246416) (lf 15944059559947) (lf 15944059559947)) (node (lf 1531963) (lf 122607492284424) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 6936777493816350752788) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 1677893651) (lf 105558753935384) (lf 1677893651) (lf 1677893651)) (node (lf 1728707) (lf 12819333180) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 909834881834975268) (lf 66528037642313) (lf 66528037642313)) (lf 3227941)) (node (node (lf 103914386186381) (lf 113261912113206) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551710733) (lf 108856349065224) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 107763548586026) (lf 7986896979) (lf 7986896979)) (lf 3211609))) (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 918839882737614912) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 846753702739410956) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732019261) (lf 1098986069003403332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 112710479126669) (lf 8265006115321614434320) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150620029082) (lf 9396019212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 882786897804951572) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 1677910023) (lf 1135020364117164056) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 1004418179181199434) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 14496235556) (lf 16040943787) (lf 16040943787)) (lf 3506479)) (node (node (lf 270351) (lf 12885590080) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 1062947375842476040) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 8707709977384637136946) (lf 68727597867123) (lf 68727597867123)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 2617319431) (lf 2617319431)) (node (lf 7718002739) (lf 918844280784126024) (lf 7718002739) (lf 7718002739)) (node (lf 1794139) (lf 7969939272735994298380) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 9003074068540780544074) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745222795) (lf 963856087935844376) (lf 11745222795) (lf 11745222795)) (node (lf 139100906021021) (lf 1564708) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 9002956945263654748180) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 84628054144109948558278664) (lf 105563585773596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1646665) (lf 1004421478253002834) (lf 1646665) (lf 1646665)) (node (lf 132507057873101) (lf 11945787430) (lf 132507057873101) (lf 132507057873101)) (lf 3195205)) (node (node (lf 1564815) (lf 13690896460) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 13556596744) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 129754318340146) (lf 8121147507) (lf 8121147507)) (lf 3506545))) (node (node (node (lf 1812045835) (lf 783705503086870544) (lf 1812045835) (lf 1812045835)) (node (lf 7852236837) (lf 1135019264605585484) (lf 7852236837) (lf 7852236837)) (node (lf 16980336845) (lf 972858889278357524) (lf 16980336845) (lf 16980336845)) (node (lf 2105535) (lf 1098997064119681112) (lf 2105535) (lf 2105535))) (node (node (lf 1812111379) (lf 16107044888) (lf 1812111379) (lf 1812111379)) (node (lf 1441222253865320508) (lf 122609640030246) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16443547845) (lf 1098971775351734308) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 14698111123) (lf 963856087936303132) (lf 14698111123) (lf 14698111123)) (node (lf 14497161412) (lf 81366410756104) (lf 14497161412) (lf 14497161412)) (node (lf 16175194287) (lf 13556596774) (lf 16175194287) (lf 16175194287)) (lf 3440975)) (node (node (lf 15101075617) (lf 16912449620) (lf 15101075617) (lf 15101075617)) (node (lf 12544308436063486623812) (lf 6936642381429482881036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9150697582724241866934) (lf 108864268189756) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 136350381572120) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 1008906378532257846) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106603545) (lf 909804095509151756) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255332411) (lf 118760409858116) (lf 8255332411) (lf 8255332411))) (node (node (lf 42333143965709) (lf 112159850332176) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949035) (lf 1564680) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 7969795161945964691476) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 46731190542357) (lf 1080969471201902616) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 1004413780731969604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044872) (lf 107759119400996) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162407)) (node (node (lf 103914654638229) (lf 131953610063926) (lf 103914654638229) (lf 103914654638229)) (node (lf 112713566560397) (lf 129749620129800) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 9002902914162754109482) (lf 7718199347) (lf 7718199347)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 13691543628) (lf 2483134469) (lf 2483134469)) (node (lf 1433745) (lf 963875879145603136) (lf 1433745) (lf 1433745)) (node (lf 66526426767385) (lf 7748515293456293724172) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658419772) (lf 118760544075846) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 918820095555379338) (lf 963849490866536464) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4362575931) (lf 1099000914021089292) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 891794097059708948) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 5838921751) (lf 138546787287064) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 14093639762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1098993765584617508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487)) (node (node (lf 516119) (lf 131954281152576) (lf 516119) (lf 516119)) (node (lf 1071978770998051014) (lf 12616957960) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131093) (lf 882803390479368242) (lf 8121131093) (lf 8121131093)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1116998271643877440) (lf 13355901063) (lf 13355901063)) (node (lf 837769598262853778) (lf 963880277192114248) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765570287405265141786) (lf 9002983962463372509196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980549821) (lf 134154512400466) (lf 16980549821) (lf 16980549821))) (node (node (lf 13892968591) (lf 1116978477548142616) (lf 13892968591) (lf 13892968591)) (node (lf 1135012671898730652) (lf 122609640030244) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 1062930883168501780) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 10330573015638421438472) (lf 10469670940) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57730333745223) (lf 666609712007053320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399416036) (lf 12616957990) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 4362346525) (lf 131955086458956) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970752647314) (lf 851976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 972875383026942002) (lf 7986896951) (lf 7986896951)) (lf 3252619))) (node (node (node (lf 5033517067) (lf 918813493921251344) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 9298276018015710412876) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101173917) (lf 765693303332323348) (lf 15101173917) (lf 15101173917)) (lf 2023663)) (node (node (lf 5570453523) (lf 927837185984806936) (lf 5570453523) (lf 5570453523)) (node (lf 1581245) (lf 1004410480452206634) (lf 1581245) (lf 1581245)) (node (lf 7986815079) (lf 909824986230177828) (lf 7986815079) (lf 7986815079)) (lf 3375389)) (node (node (lf 1286173) (lf 9298275991627431346204) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 882786895388639240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 852006) (lf 16040911023) (lf 16040911023)) (lf 3162451)) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 48934106587207) (lf 7969660049559096819724) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024345) (lf 8707773033276978577468) (lf 70926621024345) (lf 70926621024345)) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 1335363) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 138553498501216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804250415303) (lf 801717702841630732) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 134153036005436) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476787339) (lf 1008885487810838544) (lf 11476787339) (lf 11476787339)) (node (lf 16577388695) (lf 9150593984532266614870) (lf 16577388695) (lf 16577388695)) (node (lf 138553499271324) (lf 972858889278373908) (lf 138553499271324) (lf 138553499271324)) (lf 9445859000902036996286)) (node (node (lf 12013723795) (lf 1116992771199516696) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 1004411580500721714) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1098976173398310948) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 10478020867438799962132) (lf 11677630510) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8043708269824413548682) (lf 81370839941128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084186217) (lf 134148204068902) (lf 70926084186217) (lf 70926084186217)) (lf 3359063))) (node (node (node (lf 1335435) (lf 864780749122306076) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 7527172404258653405242) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106505241) (lf 7231925394598193938444) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 945863680867319876) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887797112474035109892) (lf 138548129792016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916399583387) (lf 1004384090159480844) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450662432) (lf 7969840197942238478356) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249018097)) (node (node (lf 85771907383428) (lf 1008916274136809496) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571875973) (lf 1004418178778546244) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742763) (lf 972886377069330468) (lf 7315742763) (lf 7315742763)) (lf 3162411)) (node (node (lf 103914386137229) (lf 113262180548666) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758931085) (lf 11408850952) (lf 13758931085) (lf 13758931085)) (node (lf 16443662515) (lf 129753781469226) (lf 16443662515) (lf 16443662515)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 14631067738) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 1135012667535818816) (lf 1974465) (lf 1974465)) (node (lf 136904298930377) (lf 111060070252556) (lf 136904298930377) (lf 136904298930377)) (node (lf 139105067245757) (lf 115462277578826) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154255887) (lf 819740897712504856) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 9932890132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 118757188632596) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 14429905047) (lf 1080983764853276696) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 1826920) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630988) (lf 1099008059235991588) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408193)) (node (node (lf 1564833) (lf 13422461000) (lf 1564833) (lf 1564833)) (node (lf 50033618231379) (lf 13153894408) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 111062620389426) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 1080976071694614604) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094058533) (lf 9150548940839411433544) (lf 4094058533) (lf 4094058533)) (node (lf 16846119115) (lf 801722100888141844) (lf 16846119115) (lf 16846119115)) (node (lf 1007727) (lf 16375513192) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971784716) (lf 13422362648) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516143) (lf 122607492284454) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 311332) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 3959644179) (lf 136349911810076) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 909804095508938760) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 13153894438) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 4362346513) (lf 131955220676686) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158341) (lf 118754235842568) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 7453367414664683094076) (lf 16712130775) (lf 16712130775)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 548888) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 864786791604420654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571222) (lf 9395535884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114393) (lf 8707836083671761879100) (lf 16712114393) (lf 16712114393))) (node (node (lf 13624500363) (lf 7084252365015470014480) (lf 13624500363) (lf 13624500363)) (node (lf 2039991) (lf 122605478772744) (lf 2039991) (lf 2039991)) (node (lf 1826911) (lf 93468420816916) (lf 1826911) (lf 1826911)) (lf 8658067553)) (node (node (lf 14161436819) (lf 1080966172666970136) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 1062972119552196658) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 972880879511109668) (lf 62129454243913) (lf 62129454243913)) (lf 3522847)) (node (node (lf 86322065875085) (lf 105565330604086) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 97859890610184) (lf 1679437) (lf 1679437)) (node (lf 17248952557) (lf 103365502009386) (lf 17248952557) (lf 17248952557)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 12215148598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 9298167921729048674362) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287332377) (lf 7453331359479384997900) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846119099) (lf 8707836088069808390212) (lf 16846119099) (lf 16846119099))) (node (node (lf 112710479093899) (lf 864770298930003984) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001260109979) (lf 1004406080392364044) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564909216) (lf 107762072190996) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 17248952513)) (node (node (lf 10470203524) (lf 1008918473160097816) (lf 10470203524) (lf 10470203524)) (node (lf 8412634141899923931268) (lf 13288333382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 13556596772) (lf 15906726091) (lf 15906726091)) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 109964048269376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1695823) (lf 11945787400) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 103366038880306) (lf 16846315699) (lf 16846315699)) (lf 3162467))) (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 9298122889031309770816) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221000) (lf 9396092940) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719085) (lf 134153975529546) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956875) (lf 918820090991050776) (lf 9731956875) (lf 9731956875)) (node (lf 8389107741) (lf 122607492284452) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 7969939277134040809492) (lf 1892515) (lf 1892515)) (lf 3227913)) (node (node (lf 18143619751945) (lf 95667980976156) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486430125394151096454) (lf 16376127604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 1098971775351734310) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522881)) (node (node (lf 1826971) (lf 136352864600136) (lf 1826971) (lf 1826971)) (node (lf 102158438002440724053245970) (lf 1098986069003108360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754148) (lf 115460666966066) (lf 138554908754148) (lf 138554908754148)) (lf 3441009))) (node (node (node (lf 9740205143286557491204) (lf 1135030262339436640) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7852154917) (lf 8265069198701746569292) (lf 7852154917) (lf 7852154917)) (node (lf 15101288653) (lf 909808493555646484) (lf 15101288653) (lf 15101288653)) (node (lf 2105591) (lf 1098993765584797778) (lf 2105591) (lf 2105591))) (node (node (lf 87970662170764) (lf 14362001432) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564847) (lf 122609103093798) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 891806189405683748) (lf 6778560549) (lf 6778560549)) (lf 3293461)) (node (node (lf 12550643867) (lf 7527172387765978988572) (lf 12550643867) (lf 12550643867)) (node (lf 13490503876) (lf 1062926485121237000) (lf 13490503876) (lf 13490503876)) (node (lf 16175194347) (lf 1098986069003108390) (lf 16175194347) (lf 16175194347)) (lf 3342667)) (node (node (lf 12953329821) (lf 15033172052) (lf 12953329821) (lf 12953329821)) (node (lf 48933972254741) (lf 134148204068872) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 882808888037507132) (lf 16577781975) (lf 16577781975)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 105557613084696) (lf 1204357) (lf 1204357)) (node (lf 10994736881380318601250) (lf 864791189650931766) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53332287348821) (lf 801717702841647116) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615731) (lf 7969885260326791331908) (lf 8389615731) (lf 8389615731))) (node (node (lf 42332338626571) (lf 102264245534736) (lf 42332338626571) (lf 42332338626571)) (node (lf 33539064487979) (lf 122608163454984) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 7231925398996240449556) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 1946329107) (lf 963875879145439256) (lf 1946329107) (lf 1946329107)) (node (lf 1613893) (lf 12617244732) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 13153894436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260709)) (node (node (lf 10537361549) (lf 12214501430) (lf 10537361549) (lf 10537361549)) (node (lf 59928551661581) (lf 294920) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 7748515309948968140842) (lf 7986896947) (lf 7986896947)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 13423108168) (lf 2483101701) (lf 2483101701)) (node (lf 16040452239) (lf 7896125303430559924288) (lf 16040452239) (lf 16040452239)) (node (lf 66526963769417) (lf 8707709956493916209164) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889558077) (lf 9003074065242245660740) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 112710479093893) (lf 9298023783451228373008) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 1004418175020449804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 8707745989688981749780) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 3691192343) (lf 117653516222488) (lf 3691192343) (lf 3691192343)) (node (lf 47834058006599) (lf 1004421477716131914) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 852004) (lf 16846250187) (lf 16846250187)) (lf 3522863)) (node (node (lf 221207) (lf 117660629778496) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 1098976173398310920) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306159701) (lf 9002857882564526833714) (lf 66528306159701) (lf 66528306159701)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 1135009371618508858) (lf 4764803079) (lf 4764803079)) (node (lf 63225878437907) (lf 7896125307828606435400) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 9002956940865608237068) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050813) (lf 118761349382226) (lf 17249050813) (lf 17249050813))) (node (node (lf 13892706443) (lf 981870486713761816) (lf 13892706443) (lf 13892706443)) (node (lf 139101174472861) (lf 778276) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 972858890352525332) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 10330573015638421454868) (lf 109961632350236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166964805) (lf 1062972121699680338) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091621) (lf 972875381952888870) (lf 139104396091621) (lf 139104396091621)) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 117661435084876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970954113218) (lf 1062960569982205960) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 134152364916786) (lf 8121147479) (lf 8121147479)) (lf 3539313))) (node (node (node (lf 2885787659) (lf 819734300642705424) (lf 2885787659) (lf 2885787659)) (node (lf 7852236821) (lf 8265123241897275113548) (lf 7852236821) (lf 7852236821)) (node (lf 14698520733) (lf 81370840072212) (lf 14698520733) (lf 14698520733)) (node (lf 2056439) (lf 9003074076237361938520) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 16643981336) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601568) (lf 122610042732582) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134156258156740) (lf 846774590507466788) (lf 134156258156740) (lf 134156258156740)) (lf 3473689)) (node (node (lf 12550627467) (lf 1008892084881096732) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 765693303332175880) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1062960569982205990) (lf 16040943823) (lf 16040943823)) (lf 3457359)) (node (node (lf 1008911880453062800) (lf 123159664394326) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12544308436063486623764) (lf 7231790286609372577804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 891816087292264508) (lf 2039929) (lf 2039929)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 7600923351756606799930) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348809) (lf 9395552268) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255135803) (lf 13154189380) (lf 8255135803) (lf 8255135803))) (node (node (lf 42333143932933) (lf 9664364560) (lf 42333143932933) (lf 42333143932933)) (node (lf 94905178124558541550665754) (lf 778248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 801722104512135188) (lf 1827023) (lf 1827023)) (lf 17249050873)) (node (node (lf 5704458261) (lf 1116998268757737496) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115941660810297348) (lf 13153894463) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860028488) (lf 1062957271447273508) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3211559)) (node (node (lf 10805813397) (lf 136351656640566) (lf 10805813397) (lf 10805813397)) (node (lf 15906480331) (lf 134148203511816) (lf 15906480331) (lf 15906480331)) (node (lf 111830139851395719213236274) (lf 111062083518506) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 13690830915) (lf 4630618117) (lf 4630618117)) (node (lf 1974447) (lf 981890277923520576) (lf 1974447) (lf 1974447)) (node (lf 103971162662587912732344344) (lf 7969876222341210996748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020102025499227619388) (lf 13288407110) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 918820095354028164) (lf 1008885487811330064) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35738222026781) (lf 122605478903828) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 9002902902068126203924) (lf 942115) (lf 942115)) (lf 3293443)) (node (node (lf 12282159251) (lf 1008923970718318616) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 14496292952) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 118754235842596) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 86441664369572614215221262) (lf 136352327729216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 999912930287337614) (lf 972880879511109640) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389566549) (lf 8707746006181656166450) (lf 8389566549) (lf 8389566549)) (lf 3342697))) (node (node (node (lf 108861718642823) (lf 1135012670153392192) (lf 108861718642823) (lf 108861718642823)) (node (lf 1089973376620322978) (lf 1008916274136907848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12765696389844703002650) (lf 1098955282677825548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484285) (lf 14496366680) (lf 16980484285) (lf 16980484285))) (node (node (lf 7600842263877932630150) (lf 11677319192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138551351550108) (lf 122610042732580) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852597349) (lf 1098959680724336660) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 76968229961736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994218402152652) (lf 972880879511109670) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162439)) (node (node (lf 6509830173) (lf 136353133035596) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 15838576648) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 9002983983354093436978) (lf 7986798679) (lf 7986798679)) (lf 3375481))) (node (node (node (lf 9597722763) (lf 927820693310210064) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 1008923970718318676) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980385949) (lf 801722100888158228) (lf 16980385949) (lf 16980385949)) (lf 2023647)) (node (node (lf 10134659219) (lf 1080959575597105176) (lf 10134659219) (lf 10134659219)) (node (lf 17248559293) (lf 14966669354) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 11945787428) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 15944730714125) (lf 100067235512366) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 891794094777597960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 15838576678) (lf 16040714415) (lf 16040714415)) (lf 3277139)) (node (node (lf 352291) (lf 131956025983066) (lf 352291) (lf 352291)) (node (lf 103367511432038939215151126) (lf 666609717644263436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 9002920938456868274236) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 136355548954736) (lf 30239724199943) (lf 30239724199943)) (node (lf 119311441649815) (lf 846753699786424332) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130777) (lf 7969939299124273365052) (lf 16712130777) (lf 16712130777))) (node (node (lf 13624270987) (lf 1080943082922508304) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220161174) (lf 9150666047623862812768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266031079580) (lf 81370840088596) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 2105473)) (node (node (lf 14161207443) (lf 1135007169977434136) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 12819251250) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 882808885621522468) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 10478020867438799962124) (lf 123156980039726) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8634004080183119200394) (lf 1062930883167813640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 6936777505910978658346) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408215))) (node (node (node (lf 1597579) (lf 1116982328255512604) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9150503897146556252218) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 97865930522636) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 8707809066472044118084) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887797112474236461060) (lf 7084333429808762830864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 138001394393259) (lf 122604942032908) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922144) (lf 846758100785922068) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249018081)) (node (node (lf 10470203538) (lf 1117002666804314136) (lf 10470203538) (lf 10470203538)) (node (lf 125907840311429) (lf 1004421477313478724) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181262891) (lf 108858631045156) (lf 7181262891) (lf 7181262891)) (lf 3195179)) (node (node (lf 10537312397) (lf 123157785346106) (lf 10537312397) (lf 10537312397)) (node (lf 130305886822541) (lf 1098971775351734280) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 134151828045866) (lf 16577880275) (lf 16577880275)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 1974417) (lf 8043744292016778559552) (lf 1974417) (lf 1974417)) (node (lf 1117015867454570696) (lf 9002920912068589207564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599021) (lf 118760812511306) (lf 16980599021) (lf 16980599021))) (node (node (lf 5301739535) (lf 837755296490422296) (lf 5301739535) (lf 5301739535)) (node (lf 4362575901) (lf 14966489108) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 9932963860) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 963870385950048390) (lf 1080987063388209176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 15838576703) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 846770192460890150) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440961)) (node (node (lf 1269911) (lf 117661166649416) (lf 1269911) (lf 1269911)) (node (lf 63227757748243) (lf 945863679390810120) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 7969903264829696196658) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 1008919572671742019) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094058517) (lf 8265123239698251857992) (lf 4094058517) (lf 4094058517)) (node (lf 14698504347) (lf 846758097832935444) (lf 14698504347) (lf 14698504347)) (node (lf 974959) (lf 134156257230956) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784712) (lf 13690830872) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581247) (lf 122608163455014) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 129749620146212) (lf 7315693605) (lf 7315693605)) (lf 3490065)) (node (node (lf 6107389979) (lf 138548935098396) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745161) (lf 9395339272) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 945863679390810150) (lf 7584211023) (lf 7584211023)) (lf 3490121)) (node (node (lf 6509830161) (lf 136353267253326) (lf 6509830161) (lf 6509830161)) (node (lf 46734814781461) (lf 1062968266563715080) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 107764756545596) (lf 16712130743) (lf 16712130743)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 8265069182209072152622) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061472918) (lf 76972793561100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 9002983988851651575868) (lf 17249018073) (lf 17249018073))) (node (node (lf 7453250302387237781643) (lf 702640712344371216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2040001) (lf 14965571592) (lf 2040001) (lf 2040001)) (node (lf 794719) (lf 7969759133148945661972) (lf 794719) (lf 794719)) (lf 8658067521)) (node (node (lf 7748434236364146507923) (lf 1135009369000722456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 1099000916571226162) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 103361072824356) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)) (node (node (lf 103914386186389) (lf 109963377180726) (lf 103914386186389) (lf 103914386186389)) (node (lf 59928551710789) (lf 103358119837704) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541484) (lf 846770195413827626) (lf 140753663541484) (lf 140753663541484)) (lf 3539287))) (node (node (node (lf 1089541) (lf 12483584058) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 7527172407557188288576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426865737) (lf 103363488743436) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 9002983993249698086980) (lf 2072701) (lf 2072701))) (node (node (lf 86321394720901) (lf 7896071233846752313360) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010609527555859234970) (lf 1004410478438940684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 7748515297854340235284) (lf 843877) (lf 843877)) (lf 17248821441)) (node (node (lf 1237015) (lf 1008919572671741976) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 13556768842) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1062960569982205988) (lf 15906726059) (lf 15906726059)) (lf 3359023)) (node (node (lf 270363) (lf 112163071557696) (lf 270363) (lf 270363)) (node (lf 12322920488879339946054) (lf 972875381952888840) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 7969840214434912895026) (lf 16309182643) (lf 16309182643)) (lf 3228003))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (node (lf 3691405331) (lf 9298167925027583557696) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867454570696) (lf 129751768203276) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249050869) (lf 8707836091368343273546) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956871) (lf 927827290380009496) (lf 9731956871) (lf 9731956871)) (node (lf 106115557187741) (lf 122608163455012) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 945837292588253204) (lf 1990891) (lf 1990891)) (lf 3260681)) (node (node (lf 48929945329673) (lf 100066027552796) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 16375513183) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358860) (lf 846774590507466790) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3547567)) (node (node (lf 1237135) (lf 138551887888456) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 13288128520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105316) (lf 118759201898546) (lf 138555110105316) (lf 138555110105316)) (lf 3457393))) (node (node (node (lf 9740205143287027277830) (lf 702640708586242064) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7852154901) (lf 1008918473160163404) (lf 7852154901) (lf 7852154901)) (node (lf 16980386011) (lf 9932406804) (lf 16980386011) (lf 16980386011)) (node (lf 2105583) (lf 9003074072938827055186) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 14630469656) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1564710) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 11408850980) (lf 16443613413) (lf 16443613413)) (lf 3326229)) (node (node (lf 14698127515) (lf 900805693018800156) (lf 14698127515) (lf 14698127515)) (node (lf 118760746303684) (lf 1098955282677071880) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 13288128550) (lf 16175194343) (lf 16175194343)) (lf 3359055)) (node (node (lf 15100813469) (lf 16107044948) (lf 15100813469) (lf 15100813469)) (node (lf 64327403610133) (lf 666609713080860684) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 8707746011679214305340) (lf 16577781943) (lf 16577781943)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 113254932439064) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 9298023804341949300790) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106603593) (lf 846753699786440716) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615707) (lf 111063828348996) (lf 8389615707) (lf 8389615707))) (node (node (lf 42333143932939) (lf 105562780467216) (lf 42333143932939) (lf 42333143932939)) (node (lf 33539064422427) (lf 122608700391432) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 7305712375291212873748) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 46731190509587) (lf 981890277923356696) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 14966816828) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 945863679390810148) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309861)) (node (node (lf 12684861595) (lf 117659958689846) (lf 12684861595) (lf 12684861595)) (node (lf 13758980293) (lf 118753161674760) (lf 13758980293) (lf 13758980293)) (node (lf 8255332435) (lf 882798992432857130) (lf 8255332435) (lf 8255332435)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 927847081992372288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287234073) (lf 9002857861673805905932) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889492541) (lf 111063962566726) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 702640716170477700) (lf 7527172381168909221904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227823600260169882) (lf 1004421473555382284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 9002893894868871446548) (lf 843843) (lf 843843)) (lf 3195139)) (node (node (lf 5838675991) (lf 123151745450008) (lf 5838675991) (lf 5838675991)) (node (lf 98530627489893313900199942) (lf 1062972121162809418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 15838576676) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 221199) (lf 119859653066816) (lf 221199) (lf 221199)) (node (lf 113813078204559) (lf 882808885621522440) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 107764085456946) (lf 68727597867093) (lf 68727597867093)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 105564055699520) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 8043699260418551283784) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694811) (lf 972854492306014220) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980549869) (lf 14093713490) (lf 16980549869) (lf 16980549869))) (node (node (lf 11745222791) (lf 1008892084880637976) (lf 11745222791) (lf 11745222791)) (node (lf 105565801365660) (lf 1826852) (lf 105565801365660) (lf 105565801365660)) (node (lf 8929278100447367282850) (lf 8707836061681529323540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 112160655638556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259987013) (lf 1062972122102333528) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823949) (lf 1062947375842476070) (lf 132507057823949) (lf 132507057823949)) (lf 3260741)) (node (node (lf 2214830105) (lf 119860458373196) (lf 2214830105) (lf 2214830105)) (node (lf 981902380672499858) (lf 14093533192) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 7969939293626715226162) (lf 8121147447) (lf 8121147447)) (lf 3539315))) (node (node (node (lf 5033271307) (lf 837748699420622864) (lf 5033271307) (lf 5033271307)) (node (lf 7852040213) (lf 9150566957436944203852) (lf 7852040213) (lf 7852040213)) (node (lf 16980336797) (lf 1062930883167944724) (lf 16980336797) (lf 16980336797)) (lf 2056431)) (node (node (lf 5570207763) (lf 16912449560) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601568) (lf 129757338239014) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 882803388063301668) (lf 1892455) (lf 1892455)) (lf 3490073)) (node (node (lf 14698111115) (lf 1080949679992766492) (lf 14698111115) (lf 14698111115)) (node (lf 50033081294923) (lf 801722100888010760) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 1098989367538040870) (lf 16040943791) (lf 16040943791)) (lf 3490127)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (node (lf 12544308436063486509076) (lf 81373255860236) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 70926621122665) (lf 9002902924058358759484) (lf 70926621122665) (lf 70926621122665)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 864793388674187322) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769431) (lf 1062926485121449996) (lf 66526963769431) (lf 66526963769431)) (node (lf 114248065300118170422165562) (lf 129755526299716) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 9887580933094851559428) (lf 123154966773776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648939) (lf 1826824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 9002812830075578630164) (lf 1843297) (lf 1843297)) (lf 17249050865)) (node (node (lf 5704491029) (lf 1135012667535654936) (lf 5704491029) (lf 5704491029)) (node (lf 97926681115943859833552900) (lf 13154902084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1098986069003108388) (lf 1925227) (lf 1925227)) (lf 3227943)) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758980237) (lf 311304) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 115460130095146) (lf 16577896691) (lf 16577896691)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 13825761358) (lf 2483200005) (lf 2483200005)) (node (lf 12953444497) (lf 1008911876090396736) (lf 12953444497) (lf 12953444497)) (node (lf 123709622509769) (lf 882782499758440460) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020102025499227553852) (lf 129755660517446) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 918820095555379332) (lf 1116971880478834704) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 68723839311931) (lf 1004400583371014164) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 111060607123476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 14429642899) (lf 1080981565829988376) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 852031) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 1098997064119549988) (lf 68727060930667) (lf 68727060930667)) (lf 3506491)) (node (node (lf 1319067) (lf 138551351017536) (lf 1319067) (lf 1319067)) (node (lf 1071978770998050958) (lf 103361072824328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389332) (lf 7453376416366379712562) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 109956800512035) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089971177395601554) (lf 1117002666804412488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12765696389844702937114) (lf 9003074034455920082956) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131196) (lf 129756868477016) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1187857) (lf 12214255640) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 129757338239012) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 93461307244580) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 1946378259) (lf 119857237147676) (lf 1946378259) (lf 1946378259)) (node (lf 57729259986953) (lf 801717702841434120) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416012) (lf 1062952873400696870) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211591)) (node (node (lf 2214797329) (lf 138552156323916) (lf 2214797329) (lf 2214797329)) (node (lf 48933972369477) (lf 16375513096) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1062947375842918450) (lf 7986667575) (lf 7986667575)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 79170474541072) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578646) (lf 1117010363385823316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980222109) (lf 882786895388786708) (lf 16980222109) (lf 16980222109)) (lf 2023615)) (node (node (lf 10403094675) (lf 864791188308672536) (lf 10403094675) (lf 10403094675)) (node (lf 1581217) (lf 846774592856358962) (lf 1581217) (lf 1581217)) (node (lf 7047274535) (lf 945853783786012708) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 33537051025421) (lf 102266258800686) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291233316286277107722) (lf 9932275720) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 16375513126) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675)) (node (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (node (lf 103367511432038939215052822) (lf 9002677717688710758412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515480) (lf 118759872987196) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p25789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1e744a1891e1282251c48f0945035e18680d6894b07a42524f4585d23d12256c49709593abe1868eae9e5b0ba47964f3386263cca7a4c1e71e213b6e34d8eda9e37149c78d4ef786223bda1eec5af07b93b8e1888ee29d630c147584ed985c23b62776c3111dd93b361838ecc846f0bb411b421d84020872110c2010441087e100821e9cef0c4473b432d861a0cb2194c30d06510e2e188838a870b0c441c2438386220e0a2e7c2030b9d0ef624e83bc877712741dd43c1893a0f02143c2eb050d0f5618983d4856f0ba415b42b185d20ac2157c2e9055d088e100822284b7080c12d425f8406097a1ebc31307ad0d3e187834e8823126c208440f8936103a206c49b0819098e101826284bb080c12e426184060982112c20104490d461878350869b0c3c1a64349861e0d221a5c30f06950e1e188838687130c441c443db86260f6a205c49b081511ae24c846a9e5f0c4c7974ead89363ab2768c2031da1388e0248e969acf0e8c2b04ccd8352049a645c15519071e8c379c7e10de51cee39d878d8f521e3239cc7e10e711ede6418c8a81af13c43db40d381ae034c016431d860a0c72252c48f0d361292657cccd07c20fbc1f58cae999b33341f483e51961333666683f11c450f6618983d899073d2464183f11acd3d261f483e518fd38961f883e91c491c0e3a787029e6f07a479b4f4782ce18741e2845c9e8b189c158421b84360ac2254c48f09513d0e219842b083224f27a0c56f0ada135a79fc7a30fbf1f843ef4f3d891e07742524c47871e0e546234f3b996e38bc1f18e2887b316bc1ec4d81893617b41a1840e9917322c6c083e71ad93ce66548e0907ce37c21ecc10d07b13cde247869b094a3b7417b4f35808a3a9a757c0471d5d0ace17482b28e5b1d043964331872e0cc2799c10307b53cc624d849708953cbe24c849b07a93cb631382b29dab1a7c76a4f2b86260f62794c4fd00aa1464793c06d1e4b1eec368c79d0da11656062822e8a0314042ca827d1e4712fc10786c30f650ad617482b49e430ba431382b48af7137c28c45778af615dc26b4319860a0c62721c1fd00ea0862256c6ab095938567218e2b06be3852721c36506b2390a78fc43b14c529a62138421084a29a278ec36509be0c7278cc03d1e313c6e0fe807b04313c66272831e8eb31e743ac46ed8f3a1bb278bc4ef0cb2171a78ac65b0b911ebe3ad86ef8e821bba397c11f03091ca621584a48dcb079c34b848f0ad20b9406282930f3e1e943fc87d10e0a1cbc3fb86e50f9e3c4c11780e501ce161c2c4821109fe014c03a80310a4a136c10c872b0e521e743ed86bd0f5e1c7c00784bf041e04e42ed81bd0cd2057430982b49e2715a417280c504591f2e3f787f10f950bd634782f49e23123c34b84a69e1f0c6c2a185169e1b1df43874f0b9dde1a743424f09861e127424d83509e0b1abc7824f0793b2150c5024f05892e07cc2564f0381a203b2780cf011c3e13a47334f0189c6139471043dd821a0f7213fc2e304fd01a601b831b00d23bfe36587529db70b7c76d4efd806e0c6a77dc30f00b2036c1a84ef99c360e546254ef781060e1277ac7f90e5d3bce0e281d301d93bc624784a703061e8437ec7f10df93bbe311862109ad02fe298857e817702ec00980be9ddb020c1c34ee5988a387c7728e16988b31141c8838f189d3116725839518893bae5e28bdd071e2f4a774c1b701c93b9e0b1845e9dcb0e4c1c78c38877f127406d83be9dc7020c1c44ee1978a2f741ca8b669dbf123c0f48edb094e3b763a587a78f521e9a76dc1e905f13b6630e816705393b5e174862b1dab15b43424ed389320ba431686849da316bc086825e9d9f167c26b85e30b953b36281805706753b2e1028ec980d63b1e38886cb8fd21b2a762c17b08a618bc2444ec3808a06940914ec18c4e1a1275fc7c30e251bc63c287f90de13af629185489d7714942a44eb9854a075275bc31b0a9a1d563aa87c38fb61f0a75ac5410a2d1afe3ac86bf1d671c5c10247698ed21f9c3a84eb189d201041f8831e9d5f0e941984ead8be2051420646eb8f8e1baa755c7690fce1b52754c601025b1bdc3d487e2824f04b400a81269d4f020405b4ea5892e12b22a7c3111d49152e2a784b10a953a9629c808d070d3a8e25985169d3b03fc07e81d49d33146438dce9d0e350efe2be83be86570c341954e8184063a02391c49d077d1b0e36187228ec71e743b147259d321c92750c7e70ed11d7618683308d6b1ad43ae4e9f8eba3a763f387b49d2f0c3474b477d8fce1c9235dc6bb0ef93a6e27e83388f6f0e8c19846b98d721eda2dfc519096a16fa3afc6b90ebd0cbe186832e9d331f9c3df471d8fd21c7274bc4f306613a56080812a8e4f1c743f487269d271a442ff4e918fce1c6a747c7db0e513a3627f85189d17040c0954e898f4a3a1e3e886e48ac704fc0a1802c8abf158c261855e9d0b050409e802c8d8f031407342f785be0bda362c5690d2e124406281e7094e1e7c3d286c70d8a1e5437287cf08be03941c985868b9f040412f45c98b9e13142e44e83885a10ac20a89409d0304042d2825e9cff0e546f24bd186ae0d941b08bd0840b07e41024e7d9846301c1368c369cef011c73b4e7b808a04aa73cce791cf600c401a8bee9cf739e45b8803b16b539e60198039007e2d7273bc39b0661) (q (ReplayFast.packedGroup 6 0x3ec1e65029820604a2813c5a31e6540962b485869e3f109c78f4f6f8d3207947b7502387a610422d4c5ad0b51408630c863e9f5b032c7d64fdf83ce031c7ef84a88633014c01b806d1dfe0c6277ec68d1df93ece0f180651f65407e06680cf00593d767ae82f8a03b17bc143501b83e23a9276dc74d1db540660f38fbea02f079c2544f1f826e17541fe4f0789da0c72534cf07140124f6213843314f924965348949124a108c49e4a6994d23c7c54250119406272421d88f0a013402449c8429124d393e7279010a02b06c41fe4e4f886e393a809c145082140468088a650872248a808c41f0842249a727c435083a25024cbc5d50bfd05a609a8137132d042e0b481ac820f042c08381d498b3393c62c83911c59403e2a18a0aa01b23dc2a188f2a01710dc2168a5ea01310d42158920a00f0784802c2c905e9400e174816d03a940060b682b49fff01947dd4f938276177c7c987469ffb15f406d83c09faf04ec7eb4ffb809204a27fcc0811fef14bc1104fb585a63ed27adc1e91eb53fd60b68f2c9fe716942e54ff183ca3c4c34c8ef50e860be27f7c1630e5d1f263d687c89dd3076437387011dd13fb604d81d91fd73e7c7f4ce8901c93ee67dc80e48297079c24780e70dbe3a1c36087a5029612a276ac48f084204dc76a84a89fcf13bc2e34fe580a6083a7f1c06502b13f8629b82229fbf0ec47eec7750f493f6e080825a9fb305142074efd89523bf431e4fd78bbe09fa7eac7070ef13b2e02984ff1d953f4e02280b69ef3059414e472b8432014c35e872a822b04547bc4fd18d721d4a7e7ce0f194a0fc46f54fcd8de61d1c17c4fcb8986133c2e54fc9848e157a78ecf1d07613f1e33b858e9f8b046c0c14fc38f2e1e820c3c2f7030e3f06380874a9f7f031c0724fa38a863e8a7dec7850f3e12a20b5c16902d600b27ddc13502b13ee674387089f6f1e5c3b847c98f92161a7c2cf8501cd3ed60b68f209f6712a4641815a8f8b13cc2e546c582ce187436246dd8dba1f127d8c5e90d093ebe1bb8fad8ad60ec22d4c5a90d093eae2b5822c9f5314647d3c6b90e213e9601e80a49f4703142b48e9a9f430b2c17a4f1d9e3a03927cfc68d094d3e76297821e9f3713cc1974f998d1e3e5e17b863f1f2b1f643a24f938f120ffa7c8c06501cd3e3e35c86d69f1b07ac0598f029f1707a47ab4f4f9e9e161a7c4c1e700ca10dc2548c8302b13db62b48f6c9f0f1ae43e04f6d8d323db27c2c6f30dc53e0e0db8f6e9f033a242544f7f8c3a0ddc22f4f7d81960eca7bdc62d08d53de60af81849eef177c09d83fe9eab159c7aa4f75818e0ecc1af85889ee7131412f4f71818a3dbe17b8f5d01c90966314817104b20ada7b6cf611ed73d442c347f58f2a1bea381c7030fe91bfe0c386ff01c93ba677481869ed313c41944f67826e05627b2c1c901d93d8e75f854c82a7054c37c879a9ec3076c7afc69905ed3d76373874a9eb71a6c17b4f598f4e1cca7abc69b05ee3b742534f55818e0ec27a9c7cf0b113d463a687d49e9f3ca425446f78dee1d2a7a6c1630c2e3d1e1e2845c9e77129c794c7a70fa5200e40180e69e3b1dbc36f4f198ad608ba37fce870dfd3c3e35d87569dfb1f643d04ef19e923b9e74480e68e171d643854edf8e5a1c3276ac6c10f3d3b2e35e870a9d6f06f43d94e9b81ca161c401c6e90fa920062b8858e8fff0cf420747fd818e039a3fdc10d0b5e0982372c2e90dc91fe626d8f0e8fef0c1475b45bf89ba16fa280c1fb0a011fc61af8f288fdf07747784069860a01a23f4c0351d951f9e6578f3a8e531a4c39447e185be3b7a3edc4911e8d086e176821a8fa30e5478c4623806e3c72198c6231da90c4618883308b2b0b942ca42f585be0bd23d4c3051df91e762488ee68f330c1c74d42f985be0be2116c2e5045908560fe8214843307f410c421783fa085a3a7c1e50d8d129e24784a686770c1c19d420f83f6083a105c1fb041508360fd820c841307ec104422f85ca08ba1bec30906f90bce16f82f285e30b7c178431b860a0c6a18fc305063d0f3618583cc866f0c1c19b4339860e0ce21e4c30b07910f4618583d087970c2c1e5445b8922116a22fc49108bd0ec624a83b088b3124422c47078e9e1c1a3a6c74f0e991cd63a787348df31d3c37c46e98e9e1ba20dec7a903791c063d487008eef1ea43bb47678f521e62373c7a90dcd1d063d487668def1ea437b400f8e82003a38cc7410e311b763a086dc8da71d0436946bd8f3a1af236dc79d0db51f3e3e887ce8eeb1f443ba47318fa21cc23c1c7e10f051e263f087888fb31fc43f747978fe21e5a3c0c7f10f011eb63fc87ac8d831fe436047958ff21e523c2c7f90f091dbe3fc876e8e7b1fe439e47378ff21cda3e3c7c70fb1187e3ed861e8ed71f6c3b546d98fb61b623c9c7e90f2512fe3f384be8d671f9c359477b8fce1dea334c7ff0cd11fae40186688faf1fec33447b3900219a23d8c7fd0cd11eb63fb86688c3f1fac30f459d8fae167225fc7ad097d1c363d984be8e171ec425f41bd8e1606f2384c70903791c1e38681bc8e0b1c1c0de46c18e0a06f2007c6c1001d1af635e800e8d6f1adc00746b38d66003a7a5c0490eb90a76170829c88bb124422e43fd89260ff21ffc49307fd0ebe24a83ae876712541d9437b86120dea1bfc30906fd0de61848378879f) (ReplayFast.packedGroup 6 0x1a3c30b8f969bef13948524dcb891e16dc3948da99e7e17fa694c69f1d8134867e885169a1306fc7b24ced80ae08325bbcb7704da09bc5b84b7796ee09dc5c64ce7899e088a671c6db1d652e6e13b8b9a980b012419dc33b16fd300e33d858e96f30bec16c4b738a5e1582561c52f0ab91dfe27082048a8314b41c3433b8efe2f7a193c53907110c967d382048017011c024802f0026004427984f1064e0c941e4800b07d22f7c0088013005e002c19d83e918a10cee0088013005e002c1f48d390022004c017800b07d2399c0088013005e002c1f183e90a8207e407b84d909820c2c102870f0e221ad435c8ac316e613f41af80551ae20cec35985f507f201dc2268e5096e700bc102870f1d420044726885f1c820eb41a64ac3805e1364102870f0d6a130c0098387075a1b0c2618013070e0e241f483e30022130424c8b4d1cc239042338465069e0edc1da8407080a075434284ab0c1e11422a0c0f7098a13641858d4318ba36a45f644bb80ee0e4c050400b8016331a07cc30b01f201cc35943d188a21504352868480172dfc26c8bf70976332c26184d9098231bc0058cbe86071204245816f82de11aa005c389070e081438786b5075a1b0c229877b0b22002c1e883f9069e32e2005c2050e1e1ad41d686c307c2002c1818cb88a8311442f284488607081438b86db09320d3c1db83b5158633142338465080e10140ea86850956150406f830316e6122c0d1827319452dce255847703e9150604f817b09161a7422844bb999231bc1c9852300ee081438787170e263a8436d87c306fe0294762854c879300bc00a8013002241e425d854107922fda529cbf10a1b13fc029820c8793332426184d9098231bc66582050e261f0c38781f9061616441e48cbf0a460e4c25f85490a1a294a3ccc2d304c10f262c882050e1e1dec35a8389070e114c1d683cf0792001c1fc834f0f3232e2431c26d1931217e03b85231b9515061858b8716e22e245ad859103f2131426c826d04e62ddc5bc826105260a7c5b98b7509fe149476f9044897700540098011097615043bfc2771729150626284d91806150413b872d84de33f2361c4fd06be015419c45418982136413b859101ee1314261830b04ea097c13086c30eca1dfc3de83cd079e0fe4229834f07121cb427e835f00aa0ce428b885f14a60ddc38685411a5d1cb61498d091a52348414f839319c633b443184ff21211b0e13c872d0d8635dc1498ce7208a338414f8cde980716441858c031809366e313865e9aef13fc7f24c0384ee09d412f82611822301c13c829f1802300c0fd84ff00a614947914c0584de09dc60244bb897631426b8c4fd06be146225dc4bb1ccd1c7638e86b689772f7c26284c309b2130469c80f7005e004c00881f9040a1c3c38b8ea10ef61b4413582711b36001402980551ae20d341a783ad07f20f341e584bb08a60e246bb8dcb87260df26cdc77b1d221ad401780150026004418586b300ea01dc6e5825f04c209e4871835f1b360d3c1fc83cd079612d4229820f071235da6cdcd9b053e37da871ca53012a01aa6e5c0130022372c1c4838708a60eb41e583f9069e370c3ccc35f0f3141e666390e11cc936a60fc802f002a09ac1388de11c2209846c2829f00a636a483c8204a1c309dc69a4f0d8a4a08147868e42a1bf09dc5cc50dd872a0c6a86dc08b011a0ad2809c5f12025436601d803516c5428e02290a30255435e38e87109e67118479950d5a17e17fa869c6c10e853c563068f14a1a3076c0c350cf89da010c10250cd8d7e0c7a865c657219313bc2e650c7871e148c2a650c5829e01b2861c52d0ac140ee277903aa18318342e450bf8e9a1f9285ec2910bea146285dc6950bfe42e63f290b78e9a0be285ac69505f142ce0228e8aa16306ac16b50af898641ea856c6c30eb5427684e8ad2a1573a4410650a9802a008c05c50a7803602e2852c31f0eaa1522851c0230179428617482eb1fb5420e2629082a13f014c036509d85d20bac7ed8ac305d20bac13b825d0b4a2d3284dc36506353afe75f8548a13301ac7928516a05f139c01a82048ce71a0c339902ea12f13f428b50958b463caa849c037063a3bfc03550918a4e3b7c78d508f89921582846c7390e091e2e1b2857a8eeb1dd43c5508b81f61aca844c4c109921572843c137132e421609681548b8b13bc32b85c52107133c2b0508189de195c2e2507f88c20f5283ec05500d941ee26785c6a0f301d483050778022007409450758cb21732839c541097d41c603a80a0a0df1c641024f1d806e0d7c38b87590f520e541c784fd06be015438787170e221ad436886b90f3201b4035851703be031c2c18f1ca0db14e404682248f671e343d9506b9f4e145a834c525097d419e00a875ca0cb3b1c1025063892a032c0de475f8ebe1ada830c6bd0e2d417e278875c9f833f040c2505d80ee1c5c36d80a4a0b701dc05250598cb60b6a82bc4f31d5d41561d3875ca0a7168c2e25051808e1d72827c7c30a8d410e82180a0865b0e9c196504d8e6a1faa825c5a504b9412636e80a4a08f01d405250458a4a390a821c6d90e2541063068290a07f069c73d503d8cae172281dc5a30cae173281cc2e905ce0b6281bc081043940d62fa8290a06713c41d18328a0630d7c27e8055067540be2c7902d85da0b9c124502b8b36))) (q (q (ReplayFast.packedGroup 6 0x13f48488af3018603dc027814f006612dc25c84f715d63c24837807b15ce013400e86c915521acc1308075053e2b8a03dc4ff21222bcc07b804f029e00cc83a84b7097213dc784906f15ce013400e86c90da61acc130875b053e188c571910700f62cac57640c389fe121c5638fd11551013e27f8b1715f2013c2438ac715522b2c136827315ca0404761404f89fa13fc58b8af915ea2c148838365006e2a2427d84af096a12341f8826f063a1d443ad877b0dde1b4c572909115e6013c07b8704809f13fc58b8af904de2b948488af315ea2c148838365006e12bc1f8831d0ea21dec25a8113079e053427e84ff15ea2c148838b1715f20fc4089804f1512052424684fb096a0d9401b84af063a1d443bd826f15ca424457983cd07fe1e3c38387890ea61ae427c845508ae2bb43d890fb0bee2bdc2c2851c809f0d9401b84af063a1d4425b84b9009e1acc0619092962f13fc5a58af48e0b0f341e7812102c601c403681d900a2013c38283fe960b2c5c27b90cd09fa13fc8718af90c1a13cc2e585a5160a43961358acaa1c709dc5654b1789fe121c5638aa915962d2c57c812704e6069458b50cd893612741b58348a137069c093507589fe41d457c8f2f21362bcc1ef9106a0eb13fc1f083ef20ea2bca84dc4ff1e5e2bcc1f1848720ae2aa283ad0e3158d41be24d849d06923c241a9804d00d93b0e7618ae6a0d33a443644fd1820240fa7c1c08104413cc6277907496b31afc18e4b4b8c1a3cc259bc6d30ec905460a88aae865b13c4023832c9667011c1974b2b893212741cd8ef6964707f426d906895fb055437b82f68fe3008c0098124890f121c56b457b9fa215ea338c0310fe1121e338848716952bde27f8af68a4f014c3f4448795fa149c5998b45090e0e548668b22890f149401d84e1092e126459587170e261b6c3e190470a9a05ec317848696672bf41c6852500ea00ec5a284e1166e081257ec52721da2bf2598c23704912cae01d8b588cfb13bc32c8f168ce3149c7c18399071a00ec5a284e10cfa1d6c338467d807619f45a24527958e149c5958b4509b62ccc59880770a460e4c59b906f15ad2cde24b84990e2e1c4c36d8b36a0df2d145958b3316b3136c1024b3986ca1ea259bc7c3014a15340bd90e4966b05ec2424b3380762b5a595cb2b00622a8a595cb4516661d6c38c8b2a96672a8c59b8b4516662b7c5888077061207e427086b301de04a40248b290722426a599c70f16571dfc56f4b1180a62bda581c1a9092e12648734afb89fe145a54fc1a90cba0bec16e4527958e149c56b4a998a5e088a338ca9f1645149e29390f521c62d1424b849909c200ec3388657090212141c681a915321d6c54f8b0304ca2c4254fc31b06ca2a7a54cc03b0cfb1384837467180762d1427090f50cfa19c4595467d80762d1427090f50cfa19c635f86708cfb149c87a826d160519c657d867116660f9459c4671968a19c424b849b0cfa0e4454c831b0c220d4c2244afba1e22cc2565c4ff1595149e56b8ae921ea149a574c5a52195149e2938b4495330e44574831b220a2cd2293c4e10076081438b87592122149c54c4ae987220d8418d4a9996662c6c54c8b3906160f94311452789c200ec10287170db61c3c74881f921220c245ac8b2b164a441c54b8ae90b2212fc6bb852704f22bec7ed829f04e62c425acc077072243dc05244a583d21a6c17c8edd09492cd65938b3516b22d4c1f290f095db13fc57647b38f663c7a7eacfd5076144263bb83b09f03031c0f38f8101cd441e27f8ae8a20b125c24d8353089d3ca67948586a20700ec1025101852a3c6a87fc5a521fb040413050fb873a3e0a82ac04709e2415287ccf3f0c0124f621c893ca1ef05ec09347058f121c12847c4c1211d43d61d190f389e23d2a878c391063d43be17d82daa1db126424e90eb811a14e41c550e98b4a0982866c3972199439e32d8484a1cb18bc24250cd893212741c283830026130c3ae50a5853e0b62848c49b09320c4a7d5c01b07153e5e02190cc9ea70a1c1484f23820204a278bc5a50b993b7e0658faa8f5f1ebc0904793887a1e4c3a94e9b8d32159c0f28aab05f12aee34b8f4915733ca42c44ab58d320bca555cf530e912a967ca863c8bf7419403841519572137c76f9091156e2a9455a8aab1f2e0c7429e875b0ea61ae436987511d222a2c55c85fb155213fc029820d0a2e01b403580c50ad2054474d4aaba1222adc5528ab515562ae255ac3df21c62ad2555c3051e461eec3ac862315152a968488ab715723b7c26f8aa500820fb418e87530d722aac55d85f91e452aae5528ab921222adc1f68aab0bea010476f84df063a1d4c35c8f2295572a948528aad1e2e1694555826b154d42968738aa4a1232ae476f84df214a2a9402090e52121439e27785cb0b4a099c55550a5957242947cb8edf09be125c24d8499089617d432b8f2309021eec1c68759063542968718ab515723b7c26f849709362aec7cb83e5063a42943a950e3893612648715091a1220c72872c3f107ce2aec55a8f2f8b463cba852c6b9214a3c8a871c10307ad42962fa844a87bb1834225431386260f72848c7530d723c8c2fa8f309f2f010c5534f83893212747b2c52d07053c8e26f8aa909fe146476fc3651515061e04d81d90d160b2c7c181869d8318b40bc82b49d67) (ReplayFast.packedGroup 6 0x75c25487a30f421bcc37e81559a5605523c3c4331e3e0fd43c087868faf124c7a686170f2e1f5a8bec5290ab93b2601a8ec91f411e3e2bc878ea2f7258c1658a089bf71a242db85fe882f23ac20b88ec986b37ec61a8dee99a333441ef8cb4a2f30b344a951779f2a0bda217c42f139a23d421889f0885f10bc21d8433138910be472842f11d545ce0f09172a2eb04742dd9084a2e704641638afca2e3458c21c88ea901f202c40784d6909f213442784d6a2df09d469f516d84de34028b5c61d02ce11728b4d1690846105c4f8516993d610bc4fc5167886e27b28b2cc6b11d6047c4605163886610ac47851618b46172a6d4c6930b7636a28afc29f0e594576169865ea277103c89d840a94d702141104a6194d616ec5304a7b8b7629ea7dbcf7f1f6e3eba8adc61702c61c0e31e87030309452e3ef87d90b72452a6d4cda90941456608d8188a10b42142ff51578d2612a28aac09b12a9454e011801d01b9454621f84ac9917322c251514f9b460d946c9514d95ce2bac1af818aa28f12fc364513f82760ff288cc119023a25da86cc66f0cf644fa635c11921b12b9e5738c6b228e350a396caed1a721cb46374b3780aa40c459b806a8317062c88c514b8c76198c2ff514996ce31341b28c38a28f09bc13b8d02a28b046446d51438d1a12a28a0c3c507f92bde57b8d34a27f1114308513d887e378289dc13f07b52bd657a8e2095ef2bdc68a47ef836a1fba89cc1351b851ade36586b6a26f1bdc55451358baa0ffa899c697095144c634b84a098d72b9c63a4aeb95d631aa70ac1b907652f4670a8bd0a25f2e5468a83651a6944b674e8146887310b421c89f08bf700d42fd512b867a15fa894c10903a9449e0bc817107b5449601a8fa106be0154764412d82b204b42ff50aba1561c3a3a0c7410fa5448e5ee8e6306be38fa35fc0430d7d413e827871299db140c67651218382103a88fcc8504d63552805ccd504d6376a766c10920152dde834850c9053041c1ed46bf8d7e20a20d8c03b19c641c2001c03b19c6000a0d7cb8704d62eca0c5cb77171209ac5da415b82b62e120c4c189035e062a0adc26b1761055e0ad81b102ad34ae0da818499f30e941954c6b9a5631ac1378cf89a5f01fc7664c119a3a30441c88d2ea1c71a4c8714ea98bae3aa47a1511d80a6433288dc4ff0a1a1c6e38d8516a2332ddc5ce5117888a0a425f2c5b9132d2f465f28bd11791402e1508260a013402c804511583c610e42eb81350d2612a43d186f30e721f7c6e1815504de17fa889c11d115944462eb81351d6d443e34981e3087212a2886c8f1083e23b2766c193016d0836393820c8ec71c843b18ecca2170e4c1d8510780662e42882cc8b095143ee2a189bea1f30cd41ff50f7823a0552878c1ab017543b6792806aa1cf27cc2dc89f0a1cb008c05b50e3886a43e425450d9823a256a053c6db0975028e30684508007029c00180a2a19b00dc0358f3f9dfe1ea2689cf3f095126ae68982c9057626aa689c99f058626fa616cc2d071e30aa605cc0b1a260e4c6044c0b872a0e3c6054c35872230d2863c9df13460afc4d74e538b7a16ec5054c5f9c6a394c1c88c5ea123041412f5087a0d201aa83ac1eb03593486690831aa0df1f742ff4fff81120882033c03500cd3ece21390869dab078c76a47f789ca1fda741c5e91d05372e3448dca9e3b139478e4f71886e3eca7a1c1df1ffd2b960f28f7095c72b9457149499e862522382c1e70e0901ee277807a9a530ba4694506389ca431a811c2e520c5402e21c900a9f5f032c7d74f7f82ce3dfa7abc1e71ead1ca62478728905313b44144fa1806a1dfa42ac04321b1214e2f490228c57076c7d0421b8c56086a3e8c3050fa1188e18286229053010c18d482589fa13fc6b74823904a208c42a82bd1051208e15f82cb10452096429885d058a2092833c20304023f7616c8fd985ba05b415b4b3989be2ce27bac0750a4a085a784c36307da0c72761c46107113a0e26a84d30ac600b41a2840e9bc317c47ec4dcb8856372a6e1c5d704fd32f62538fdd0765325e23a83da978314141a64b2b80b2075249dc429086e24ea58bcb17193609946394b1784e2099c6804b0583d6033c0ea4af995f22c14572835f1c392c165718bc495f32be45718bc095f32b947094af786ae348a57ace4106ae3992576caed15e709ac13b8dd495db218c6654aeb95d609b41358cbc95d7325c13b8dc295cf2b9c6f0827719392b9e136826b19b92b961b283591c792b8e5ed8357179d019e8328066959716a41304aa983c20552548c1db03ca0784437448d883e123246dc8db023a25e2489ca91023e04644894a91919204744b44a85972e2ebc1328bbc92933a0c4a48e8308362a12544c539011a11fc3f0c47707111ec62b380c70e961d2437387770f9e3dd4073478f8aea135a382c0c51fd23d22377c69b0fc119660638567076517de0458467071112e60408222896f1a7430844b583ba0612246c693132d115e1eb84c520cd0f3e13b826f15990f362d285c6829b265c3c287dc829305245668271160105261358267159d044e1b684488187008c1c5407b8cb2156a027c4ff152213fc0278ae521ca13dc27f84fd15d63c2400e804f15ca121c5638aa915960994761404f89fe030c02790e315f1013e06185a5009e09c4565404f89fe)) (q (ReplayFast.packedGroup 6 0x2b9c1ad8aea854f0a9c7f04a618b52097252fca610b7a16e452f45a78b56169c3424a7194e616e4538522189fe1c6a43dc1d703b221ea90fc5a10b3e1a1290ec1e5217f1a5485f82f8a437189c15b4f1981963c6290cc6670c01485e37e874505e148562f185e109ad484e17c81b90e8e1bcc7f14f4383ca3f347a14f5d83ca3d723ffc33d0ffe073c1e04eab89763aac42f4f5d9eba039a908c1370baa1a5417c87470de61e243ef8aa91e3e0fa42ff5135826e109c89a513b887e0cf41b84fe383be3f8a37bc6f723ad189631286210cea110c25b85c322760d0c777520f8d2e405a85cc69321721232906c33d1ff917f634890170f461e943ef87cf0bfa103e333858880e3170425b406f8bca103a000c071000201ba905c349234e1f3628386848847108c3e6520989820cba903c0590695481616182c9143d480e0f282f6a09b079434c87b105ed249e34889269c2b1254172856b209a08ba3e6c5670d22144c2c487cd0fa61e2470a52019eba039270ac7771c2941ee277907b0ab547fe2d183d499bb337471951fd935a0b244e751fb8ace477a7b7c5671ed520de0638f6e906b20d441b802ca3f31304264855aa3ef01241954aa585921a3c5529006a3eb14d41c151d18e8e1d0c39c873d23a209fa532c69114c947ce76f8fad0eee1cca8f8c6a71d493dae34c8f6b05e524e618789389e1300cc78451db89da476a859c1a7216547160ef91c49efb15ac7be517f89ce440a7fac6a722fd214e09f88529fab0b4c7fa47f9860a1fe24a4c4951fa924e628284d6926b252449a8939150124d649e8934a2cf23ac8b389c4a3df23ac4f6842113d547b620a842d11d9384e2988382934726bc4d1895686ab0d54709835b1c390d561b083551c7947ae6258e470722386a808cd33189636848088e5ca3d30cf46f04cd38fce32bc1f683df19a539b637b82f09a770fa461d4cdd9cda0f9c66e4c7198e234ec63c4c7187ca0fc463851e79cae38e41af8bd6a3cb005c3ae51e383e23c0a898c11b19453ca634b8f2922613cee34b8f3b0b0d3d467a891d6a16f1a640f090b70fa9105e20b8425086227aa8f0c9ad0dde2722645c11b02a92ef60ee811b1915269e4d389b894b72ef452d51df9ea23d7a8e9c9b3094a27b27a8cf5123a5421e0299086a3bb13c48be44e989d2350a8edc4e509be35025f1c4e109ce13b47184b899a6e0e3c6964b8197c62dec5c083e517112f8e8ed83f107ce2f8a8edcbcd07d22f1a69dc3e71a75345e68b8c6907d2347a8a7d14f174945a65dd8e0106ca379a05fc3b5017d44a61ef83eb17c538d67378e2d1c6a0f847134e6fa2520f7c1f58e6ea25339d41f28e688b5f080c894410d8b5e0432895c03f16f535be02a80531add26864d089ac905345a4414496ba25625aa555c69915563d824d0c955057a268262ccef918b146be0f091d692d746bc4b549a3857a268a8ecc10707ad299689985131571249e2898588924707c407648299246249c52f841b14c91a063418681105112d60b184b4a02313840d85009a01240428ebc69905f13f1627686be9e9f1a5c7a74a7f83ae3f124d3c9a712c124e653f84211271269e15e89a6a21b24f48864935926a24da0bacf4502ea3cb28eac1c1039e03b28dac36d236a0dca8e9c6990b0d44ae8d781e103b6235a689c505225505be0b78480883f1a4c20f8d130919370e6e191d1836a0a7277ec5b708563bf2884d1090e95473e21d8f42a39710ec8e548b5859a22d28e6c057041d472e0328156a2e7109c8b94d819b02135a8e4c33d0821283e06380c5141d2cde0c58ae715d6453459b50058b721a240f29005217f42fc4cb51c784e2332a8e2c1e103ae2232894d1290059448608e85bd07e9043608683da91234484752434785920b1c448405d868e01728e1c1ef1d494196832806ca3830d5c84b51298d061a040829128a37f1a5417b51bd9baa099469c51bb9a1636b41368e04a37310041b651b78a0a0d428dac33d089546ce7488d76a28b169412f48dba28a236a86ac5d521a946c602a87e89c772f6471d835f1cb946be0f481dd03c62322805d00b1a792ef65de836106ce2eda5decded06c62efa52dce0b1bd60d945de49278866109c52d49239242248c20c8926a35b2f6470d83651cb946ae6f08924a3531a5c69551a78a0a0d222bfc4c10afd45168a2811f1271393e65f8cc9071e32b2492ce4f124925ae48c81d712d545ce09b917289a70404269457f898615fa515c16302c228aa269c4d3203d25ee16382c912f5134e269825ea31f14c41c34eb98d061a048c78a6b1d714696008801301b9468e02c834c9c2b175419a8e1507fd46862998220a33f09347eb4da9811207520c6c42b1b5102f60c680bc926b107c49a519d823e235a8cdc5311dd94666008801b01792da61b28b68a32f10cc8c0519580360d32645c42d1915464e1e28786a32304bc143518f8a66087a8c6c78d0e95462e09b85d522eb10cc8ba5189858e3fba8c3c42d085223928c2c7770e95120e7608482a307132c267857e82ab075c0aa82f6a303046c0f082cb05ea05563a3874b0de61c040aa5085826a175c8425171838210328b1c2c7057625427ffc2b11ffe0aca0bac1750441435680385b921a910e68b188f50872280a8b1d16322e227b2397c16105821cba8bfc44520353d36294855a9a57) (ReplayFast.packedGroup 6 0x4a7e3478f5ca53b0cd47be529b8d32162294cc54319a137f61c88dfca52f38241ef8df0a52b104c892529387c60fb46f44fc19f82480a948c09b0e0906160ed8163030918f630b868f0c793ee604d8fb8839b0734342528f9bae30f2946c16d055d3e5e2768f9699b309cc1388cd8841b00ec10651cd8a460e3c2a44f3f9e7e01b2281c503239939ae66c83e71cd50c3e33a865e861b0c3c186836c99a7104c669528b83ce03927f4c1e71fd2129a944cc93193d29960f38f3a8e07047c2de8702886b10d45325287861e0c3457c5285847a0882680c2731a014a0e2db8d0588664212608c5431e75302e6058c1098f331e41398c9e98f3341463c826918c9341613382751a0949ae32886470d0948b670d8e6107e23312915cccb07ce396a810c2bf204147d60f891f08a5314a4295868496b313b45ac51db8b46173264dccd918e609b464d5155a232047c46c51258d4e470a7e7c13f1b7d3cce2d183da9a3b0214043853a97c72f8c8ed8d1d09b6346a75ac5c10b86135a5acc04316b1376648f82c3121132a67e78dd919420fac6544dd987da0fbc6f84d9b8d46366a6ebd26318a60f9462d4dcd8442087429b82b2825706a40954dc78a0e17941a84dc1a4d631326dfc5e5081933fe03b80a099f731d41338d028f8f0344066838687a70c3c1a1813f081a0f4c26b477589be13fc690400b8656002c19447158d4e110480d46ed83ce455a1fec5d5084e04dc2b380c707621dd41fe457b86ca15ec59c45bf88c204321e3c05506161ad435983c72061001e1ca80071b6d14e68aa889889b33c9428c408d811a14e411043c988ca47d2003c007079232641c691f687930f24183800707260e341a98c991b8a3d2c71184d9098a37546e88f3319fa13f46e681f90b222eb47d0922d0e2212fc35c8eb487930e341c980070792374426d8353193237146e08f4b1c460dac2628dd51b9e33f42fc917f0e2a1c443e386b90a3a150c2df83e11e6637321e4d1f71931001e1c68007002a1d7427981110e59001e3768bad071a04441c9853d012236fc003841319f633fc194925706560f246e64cff87262eb43768007082633ec01c8dc6800f36fc5d6912519fe0d4c67e8dcf029e001c6e84dc989e6173267fcbad071a044429e80910652495c19583c91bae33fc6ec814f1b9144963768393245537261b380069b7f1bb45d68393250633ec6e78bad071a00e46df83291b8f37441b58cfd1b9a37040fc8fa1061603dc02a91250e1e02543594dbf89e637541f48dcc99f73cac6df840119f636d46e44dbf9b6a371a67dcf2b07f236d46df8cfaa5071bb41c983e31b9a48ae6da8dc49b7f36fc91590308ddb2eb41c68393099e13143ae832900264a0c37683e31b8a3b0c6e6528387260e346e88cfd1b8a373c7d0838706d61c3c1d68dc10d6a1b0a376cdd1175a053c1c684c506520d4c67e800789b600e47d087170bf61bb4368809b00da001c09051398b4636d623083da992709b413982771925327e64f826b04e236d264fcca904ca327a846c135211a44e2392c54d0e4a3c6a940c4c3099e173293fc353065149f61d28f4a9f63126c7d842638b52098a93dc1450be20a1a834cfd5056618a42e6460180d641a47f2440f8d221d1c3a487df0f9e103c300527985c604d4383478189520fdc3c087a0a4ef1114782527580a6137c939c365212549c626084cb0b991fb616187ec9b5308740428da8a4df10dc2544ab98ad21a5c55c920ea4db118c1ea4a7ba4da3142538ca710b7a29ea78fc3c51e3d3f360f08fcca4db38841ca8e66a4d738741ca8e62a4d314b41c4512da25a0752933c4d1098e1582274c4df09d149961ca8d36a4c70f7c1f58c54a4c3397c72383931895403e8078a069d7f080411b4e6982d606b2713c4e71d7e45fa053c0a70e2d33466688cd71c5a0f9c7344cd199a20fb41f18e26a29707840f28884a15714942a648758dba411a35fc1fd00ea1aca1fdc3fb20610bd634782f50e8e452c3a244b190ea093443b421789da0d8c35f420d80ea42ac25884af041a085a855c2051b861c3c259877d042d3e9e2708fa11f4e35c26e1d0ab04091fb612686190d1216e46e187ed0c793b760f784ac9b871cdc39e8dc28feb483c76e91d68fb73fbc3fa87daa4bf03147dc417785a23cb20b9c17702e545de8bb863aa4a71144225833d24a546fe31e8f95237d49761b59256a4a7494c1e0525b8eba3b9292cc1790c5a0aca92bc4f306511ffe337866d0ffd05ce0b9802ca4ab07ac7815171a3e217948b843bd87760ef433d9253839e10427bdc1791ef549462b88722a49f01241974125802e00a4092524d8802118476184cf07a91da601e837b0ed20c6a925c58b0d094926350901aa48f1a942c752458d4a490e2f28610a4830074092523f80923a5291ec71922fd48ee02280b8a47310fc782437b892a12441bd4791803a3caa21ec493091e053c1f1843d24721dec3c8407d80fa020c3914379892a1244291837886f701dc1bd4f0f9e1e48e6248849301ee0f2a1d3c3a70175360618683211b0148de35a9030a46b1aac400523380aa0cda0b2c77d00f208640b286b2a463148c1bf522f806201aa916c70f1f4148ae3b292298e323e82913c63909c6151a912c5c10b861e3a911c2eb0bce1a12754c43b1d510c9e04683269fc3005c01280b894e7)))) (q (q (q (ReplayFast.packedGroup 6 0x5ae00c816a8c4b00643124c7980324852611c019244916be00c85ae8f1f00643c74bd18032407a2bbc0190aed2ea600c8f4095ff0064785486580323b3a427c0191ddd210e00c8e848ac700642b1402d803200b226bc01909ad20b621690f690570e747b2482787260e546b1406989ca01a2033c067075507360e581cc901f1a2c7d1480b83ca0be23fac68f20411e1615c8c788ed30e443b4473383d21fd22d5c69522e50a6e119829a89d3419c01444d38b5649b2266c4ed09d1117e0f4914a85b711048b840718bc201c2069c019044e0494069429b8a663ae20fbc20309a502760ed918880cf11d41c5402983ee019c04e802908fa211c1228f8b106107de014809d08fa07dc03388311f16211a14bcca51b5e09ac68641f7848607da033c09d005211fc03342139b7a001c612406789a2131c14d85810aba080c10080291e8a20bc10980df013a0494172847d108e123c34b82db052e0a546a98dd319fa08a42738bad00a6019c29381e31daa49bc42187ab24f649e441642db840608046c4826519dd0a6e425824704270b6c15d8831048a07de101820100523d144178029013a209c23b812505ca135426384d1099a0a3c144880710962114427880f105a03142b4849117a102de23e844a813b207c0fb8807042607dc05b8203040200a47a2883119a6076c101820100523d14417816108f220ec0928247109611bc34c8f5f108a1d2c30e876708be43447bf809d1d563db2109c243100e07de09282e509aa080c26384d1099a03140ec821303ee0b6c0b08289051e20b4427880f049a2bfc84641f7853620c41098163092204940ec80c505ca07dc13ec2030e6620b493d827c8e6704d440542db8052080c1008f45105d0a6e05b802908de211213ec843026e202a13dc26518f902de05b8213840608040148f4505b502de423848f103e0774101820100523d1441781610e66049417280b719c233d4115822904fa212c34b827b105a0a24109427d840608040148f45105e33d414d812519c208a4115827d105a2ea4247812505ca080c34d8f5b0e961d0c0de87850f5909f609282290456123c1728c92816f211c40f81dd040608040148f45105e058439980b704fa356a3f6c1dd1e2109f6247812505ca135426384d1099a08a413e882d048620c47ad874b105606f213ec1250452090c109c20324f6210c247812505ca135426384d1099a20c47ad874b037a04dc40740b7908e207c0ee8203040200a47a2882f02c21ccc0928213004a005c40380b70fda1604432827d1846026c41d85591c4e36ca13ec1250456201c062848f05ca0a6c13e882d192709ec34d8ba9848a20c213ec48f024a0b94101927b10860914418869b1eb60a343a1827d109921962c08017004a02dc403881f0052305c04d883b0ab2389c6af47ed824a201c42381dd040608040148f45105e0584113884b04920a244168125018a0b9426a84c709a213343f6882b826a203a3f6c48f0d821e7c7a447338fda04941218245100e211c4258f130e661e9c7a447ed840608040148f450fda20c2413c125100b089c12447ed99a6363214ec24710c9081e3a582f083ef434c1784029805220c442887ed040e207c31587430e7a1d2c38081db03ee20bc01588451fde2102103c02910a21fb4418868f104e20bc17987430e7a07de30c868f100a080c0fb882d24f60a34421884d1016109c86a41f7824a080c0fb8201049a361c67a8d4f1b620a745d48213040e3e8401a81650e1d209e101820125191fb6418820304021fb416582af02da207a40dc53f097d1fb66f088308f0b17448c8427d8baa1eb2091c03d208d00a60148289105900a614784c709aa171c10180290402005c3c28c7902464a8c13e478590a20a3c26384d50b8e080c1008785254621343f6882e8f0b080c014801702461e142dc8c93104e206c08c8c6685b720bc160881e84fb2144161882e824b04944158239106104960928f8b057620ac0928f8b05720b6c4174125824a211a13dc29b04f609f475b50f98856450a7dcd21b05ad3afe0638f5c9cd7159c7a84de1857e20ba3d8c1e50d321ec2669c81f057a20ba64fc1e523ad208e93d844c824b20ac64f847b047211e409282dd05b7080c10082af0562072433b8ebe824b049441182db1082207c898880a993f20ac41d823d193d32be0f291fa993f08ec64f84d1098e15747f08025070e005c92d4c9f81b615f475f4bd18c3a059c0ef869122212efe248816303b23ee241ac4d5098e17323c2c203193e3442015c17900550cd619a876f0f0a0ecc33390f88c130acc15785371f05180e30186090d091fde27f84e10a311f9e33d866f0c211ebe02080f70f5e0c72316ccaf0fce334c735435586aa2f42186c0370fed00ae10182010c5a0ada013c4511bc100860108bb706be37b2010c35906ae2efa00cc30d005600840138019250e20d295bcd0903591ec63d891d6a537078437b8aa8a16f42dc94d52b5878a330a959c69722093d0e34c8f42a5631a943084f859fc601947c252a78bbe4a9a957c6570ac14ab619a8cb89e7f00dc79f4e1985a2092262fc5d70bfd311e62f8c471c320e4c62052ab83be4212954c6b700d93aa634885131d51322e34a8c8aa54f0f1489f4e9f9d3e35c2952c09b187144160f19104a5470b3c94652a185923d6a773c1e71dcd) (ReplayFast.packedGroup 6 0x2b8632991f8828f04140a34adf8076338c01d8cfe814f00ec053917e95bb09dc6514adb84ee383a56bce61198a09dc6994acf8b52097a566c53507151c9629287249597326c13b826b1bb92b266628d3304d6373a087c13d021d2b1e21b84a495832f440764abf9fb20ac255eccf5221d2ade0f5868484df4a241378c66955f0fa45ef469b885a047434d82c71a552ab626e8e8c827f103409f8128954f15c439183bf14d52a8e04481d4954307b40b682cf03592a5e4e589c10a86273a2cfc4ef21924a042cf85a10c7e156a027c04f16551f3602787cc8c7f013c31f4603809e180a530c04f14c114a60278528952b013c9354a93809e44b2547c04f1b51098e0278262951b013c8ec4a8b809e2b2a2d3c04f0b4d24b6027921e9097013c905482b809e488a375c04f16091ade0278d2887a3013c1e845a9809e16a2342c04f2005041e02781068663013c1984591809e2bfa24ec04f1dad12660278e9c892f013c34241d5809e0752243c11b1a0902760ed82c7242e027220ac919082a24521eec04f16560d3218cc6a70882490a189c03b2085054638886b9212d05262c88b228243132c2e5407b91e644544cd404f82923334563804f16a209dc56b404f95ae052478a8b4500f6013c496836106ca2a8203dcb4509c2052432d8b031e2a048427985cd0b4a2c2c5568a92809f2bc45a2848707ba00fc0fc814916063c54797812109321274189882b02a2013c54b8b25164e2c6c0a7884b061603dc03b86b7154d013e1ee81491e2a3cbc02783ed1591013e24381211e5e052478a8b0307ba2d14578831309c2013c01f865b063a1d4c35c87f70a2e17d42c090af00f50c4e270849706262a2c55b814f1e123bfc553431389c2126c1898aa319a22d5c588814f24e61ebc04d831889370e547e24497952e2abc5938b29029e45fc7638aa6890f12640a4865b092e06ac24243dd82922c0c56341498242052454a8a8f152609c45468101207e121c545414982921bac0908abd07ba121c5638b4b16163f4455b43dd8dd6125c24d827107ba2c6255ec6eb092e126c1ee8adc82932d143758121157a2b340a485a50222432c55684db15bd2af65a28367009e138455e851924521ef255ec49709364432556cb4506ce212c027849709362b1c669910d09b11bae3758b5090af0f7c1b18b588dd71bac42b4aa7806a427a42bc12116022b3c13b8ac10202121c81f8aac8dd704841398275159a2af40808487207e2a9a367c03d063904ae080812a879f008c11141218242099c1328149958e121c84d8aa68243092c55f8149157e09ac07a81110496125c24c8b45079e3c54797865b15e2215c56d83e3151e00cc0298367029e334c36786eb166a0482564c3e716a52afe55f8ccd158d2afe560848721362ab2496cb2706ce2a5a189c49b09322c341898b54863f137c020831e90db014c669485d8026008c094485b8bbe09348e882f690b304dc8824857961609ac56e43cf879e2b2455e826d157d0f3e1e78b0f04d62b82428c4cf098a1572425c05315e120d600890a6900f0ba424b86a10c4e1f323fac32b06520044260834c8fe71a347c447038bbe44fa214c429086224b231fc58d249513462a9855709ad131e0cf8ea689533a7c818427d8f6a35c2100c39f21e100ae1a78af8804b20d401286ad0055009641a8245106a09f44008807004a00a415c853d0402499c274847b0cea184c254885910da07947cc44a98a7a131c01482b903ce1fd442e868d0c7e1fcc3d384a90826184442d8d8d10ad080623e8ae4805719ac34f84e8804b00a441a824505ba0b5c34f84d1004a09f401582010406486c0e488010ae2156438148478d16150c81248458daa411a420cfa10e1e1c4441fce910d7235dc13c90bc8e5f49ec14844c789aa131c2e5872f106920ee1478248906b04941138029105f0bec12440bd818a02f2402c5431ea11cbe13e802909aa1a9479888008e070e2439146e183ce1a5c3b7879f094d09f613e883105f600a213ec7f5108e09f4370802509a2207c23d83871fc220fc41a427d8dc200a413e82d5103d09f6092827d0b022012370c8070dc21c0c0bd90ef00511b8638181d9024a031441d80e50dc21bf4417872f108120ee04d884708f220ea381c12504fa1c0c2c08029044e3864428470384fa1a2c14980290572201c0ec884502c6185c3818840908b20bc015884484fb09f4122884a84fb09f4572c831108e1fd601482b91f1509f642587f515ca11e409282e5100e207c41d80c508de211413e8bbe95cb1fd412282dd005120d641a926710763aac428483f898e47923fac47b09a200941c38eb5100e20ec41f88310fea11f442847f5824a00a415c868f15ca480c3a587450eee1f647d78fad108a0e4c01587f5105d3ad67f08029098e005c16a9267106a20ec428875d1d57311c2de88409d0b47bc8f688f1083627d2595c05b165539a604d8ee8956b1a2c2dc863b1f2a2ad26f0c66b1f8d36f68c291ae99eb3b6c3d5426f9a2209bc67a4db381b200b26c6c1e71df9362632d85a3224e3cb205ec1e71de101fe03f80bc9b0f047420d8137226e0bc26b1c0ab01d9200e0ef80651006249a3b1c049205114763b185028a371474257851a99a700cc86247cd8a0a1f32649c4190baa0f1480a87288033006475a4173803205ca63ec0191cd1)) (q (ReplayFast.packedGroup 6 0x109c4b95127834e02ea888c10504bd443e1d480ba81b715f406d4d258bca0d3a5cbcb9706be349206dc0db046d3f4e008924081ff39ec3f880ff01fa2c047e941a5834a428a886c55b219143de04090ef8466468286ac5691e9d434e08482b4a1a3041413050c584be3b447e743bb8f1e0eea600cc0103023182511ca2314b9430e03b8d9ca173107c4da4cb1a17232c285ec26b1b5542e668c826b1b7124a6494809b119d2b3625289ba88cb0eac2328acc8ab7133c2ad50a79ba209ac69a509f94ba1bbc5184a23894a28c2161ca230586293a84ccdad04d6328a68bcd3107ce31ba638c273238d2b7656e8d0a9497163c400918e923b31c468b44199496247420c842711d5247648e841b1485292e5258915086628ea846c3ef1cb541ee4d986ef13d941b669683931a6d233608f811d119937a614082a103a930ee1f08c3a8f0b0fac1f08de884df1e1413744d7993a343a1c0c57d236d0cfe19f838109ad3ec60e38fb0a0d3068c0cb81d482e705cc2354f31833e064c0ea4a8b84c2460c5454ca7871a3f12082c1051e61213e653855e8bdb17b442745e78bce18427d4c4e11f520812833c5310705191632285cc9b6b3b0c2678db4a08745142d28e8d82120414746825c9fb314c41c44c679a2a4994606496f9fb234ca490c921023225ba298c53118cd055e08c8156a0430e5c74b45358a6214d4593501f88c20f5a80ac5031c81400e726839118a13fbe7108fc51a713f86134827319f90c963fb84e106493f667e28e1a9aaf195c83d4c15982a001c6ab4eed8cca3e62690c2eb1a4129be34e8dce885310a4776843714dd3f1e47989f7083627ba7e0c6750cd618427dcc32724b241b277fc9dd11ce26bc55e89d89b631a7477f455b898a156a3ebc5d50fad329e277864d0a52157264ecca704e2099464e4ca79b6209ac6534cf799ee31a41338d069f6307040d6448783ae121a42cc42110b11ebe1f387ae905b078c4164fa38d124a0a7b2c1e11ec931f60148c7c9ebf07847af4c5f8d2a317a6b1c0cd1ac53bf62d68efc99f3011c67c4f0780863c1a268c4d1048e00927cac461072e130c1c48023098a0f6a7c4c5550aa2091c01284d69eff07647e04f6d85c6423225ec16d20d10f1e25e83c69ecb15a47a8416583fa059257ec1e115f93d7e20c9210991710cc64547db85821f6a0f4c1e9217125ee4bd89bc96970e345a54ef99df2397a7adcc7f04d63542233c46707553d0634491be9e6304240ea4f2f89761b7475e4eed885224aa14bcb17052d2f56347917694e729cc5654b6d8ac610325b2cbd516ca0e3c5b64bd5872a0e445ea4ed5935a3bb47554c9b9936125a57bced522f226fa17ac2c905e9272647289cd131e44544e4402195ee0d5c13880209e17272425289ac9dff31e46e78641092d3bf6151825c8117022c1c24ef18c722f7a76dc2a315152ade16e8ab705b1107675c841d1db623c2777d167230e23c421889c89ddb0b1c4aa4dfb8c4e37ea774c4a514053b6e20e842513e93b5e0f580b301d93b5616482c712cd107675c841d086e23b2767c3f107d237a2179c69505e53b1e4ec8f37135d3ae647289c90842271a75bcfb905b93ad62f5850893ff26f44b289f1013a27fa755c9ad1e6e2722753cee513810e661cc90c29b0f07846c34e9f86be2e52316c3d90c5905c615a8171159e0ac270ac0cb1c293a766848ef31e0636a267fc41306e233fa524c44b06e517b62f68a489d1b0ba40ea471b89fe1c6c6bb4c038cda300a741c4c906a139fe1cd8eec9ce3010c3ba4027804e113a233c467071538b613b8cc89c3334dc60683931a5930b670c8c2c9623013c58881d49c330e4c73f421f843e087426491949bf71a7c32f4df58aa215544278d209bc70a7c12e84cf09710a1e2f582868447022411143d39d060f4c4294ce38c5a23aa03fc04500fd12761748497093a338a152c2a5151d373e63c86109b53013c1a84d8d8b4e3caa695c405089534a633a82a3050d2df63258b7c9a4317ac24b4d0585da125c2f88caa97cf2f9c71683651ce120ae34e882a99ff104c8d54cf58a56338e31484d699373ec42f684d69597326c565916d1a7d105620a88eb1476108451f4a498686142220ac415085a106c5244cd183ce36343318dca9977078c43c4cab85da1f3477d4c55875611d48754bff87ce0fc462a4bf997ea2ffc1f28bf896fb195424b41f5834612ac0fa45ef8f9a0d321abc35719662e141ac8cba86af17bc1b2835716f917be5bd835f195517ae2f785eb09ad24062eb890098cf14d424b4c57886637ea619c6050c16125a5e8cb971a7a0d9468c4bbf886604740ab4bb98cba0b725b4c5a90b9d0a9615281d496c344648aa88ea8ca71924329849696af0a44593c6070c1e125a592cc33164a30aa587c03d161d18862b0862109ad00860108b271bc52d5662b8b6918792d4e2948a950ac12d461b6840706e52d2e2a78ee48c130204304821c968b1a7432f41a1834206540ea4b358d6e3b4c2404b2b875a153a39dc73b1eed2ca627792ae964f37d41b28bb8964b0d945b04add95ba381258dcc790b212c66326892c9623101c1a54b0f89be3482586cd0f06ca2e3a585c277186d2c1602984ff21312c0e080802c960303ac07481d495ff13cc8ed4af195e2047408f886e95e321fc08c888e95cb3034677803920e1) (ReplayFast.packedGroup 6 0x2cd425290fd058646847cc522186e6091492c843f24b5463e1758279087e13342c083532342463c1ec847105ba09ba8d0c7b7055648848d04a439486291451d88eb0d1216e40a6525b936626d44718897137a26fc2ea813703be1a248ba5259a1063f9c1b9836d0b1a162c122844b080a492e59a82d9145d490e6068c5104ee2fda90ec8f711ea21c447685b72439487e0f081e510fd32ee0f38cbaa3cb27cc4f882f513652b3e8f28acea37b112c8de82909a0724741c68e711a0540a617d81ce9f333cdc7cc8a829db726cc707cf3713d937d654888c89453071c796485b90b628a2652c1292052487a487ce0f1c0e0fa4652484189c2210242dc2c3085a243a2a7c2eb10b5022e2a7808a868319ac1a04d9b85a2366a581c20316050a7614e802487a713141e946ff83b21bfa42dc69f1be90aee15d885a956b0b2455a43418cee3b6a142d0ef2421073e0a083a3050a0dca06ac34101a9023e0e381cf011d49065668a00a44b26042528986850b0504142847b2007049c29b43bd88f6049a142c141074614dc093814108fe14dc14281268743036c12442858a6e05041428045074202b40cc83bd1e461cba1dec2e7089604a4814801d0932400c1de92249fc343bc24b4b519fc2112a142c537050a490422582e716a20db48d5834520070cf49124285882605041a9839d227e452c1429002a483217429b42858b720a12912c23901b9434e12f90d304b9488e4b082c71371487e07e8410a437026c44e41758a5e05d47ce521791c612944785215931a12944cc521184c6125a540ca43094a2a02906cdfd0491050629b8141024d45be2978f9d14d644440ba4d0584be09740848f2094a308d4124414182820a2442886518a6e173c8db41418abe11f412485370282157a142ca51137a1ccc501414185220bb487a86510c8e05048d582351a0a0db20a0c29105da0a040a08285028a1cbc54a838106dd2a1e906844a94a32a1c2528a5099eb13c41b94cd999ea0ad206bc01101ad314e082825a95b72b6c66c916f18e52fee5fd8c5b07d2314a689cd1308150b2e4a588d90596246a905c6651ed5481617582830a51120e800848295b7329456d8d0c96df2d745ad827716dd480e6ff8e010bf238128fdc3e307de38220a6c4270baa04dc0a683fea3df31bc69883e91a71460e5eb8d311c723e9c72b4d1f85223ab4492413f8bd204fa411c823052113368c184cd1a3e137468d51ed85060a8c24b40d581aa0f02650cca104ee37c2096c5d7026a04b28f2c2e904b5471e8e38d32a3b732cc1358dbaa3b3070c75251bd85ce17b217ec2fd0d612c365868d0686af09dc1ab5099995a331c1b28b7e9a0732b413b8e2092e725cc4684085810a016602c80dc97c32fa41f28be09933426413882651931326e0f68c7c84d3340c68782691a8517b62f68c9aa3671a4c2ff47858f0a4a5a61bcc371be1373e3538dcea35b00dc0208b70a15b46ac7e94a1f943e0b044b44dd988020f6239dc73b1fad099e133826919951bc609d8f770de220b2397c72f08952e3e8568d76850f42bc1438290946307240e181ac8a833cdc5184087810e1502156d1ad055a0d841b38bc4855b38741b18bda839b0a0414182ad039a0752367d1bd1bb2343c6708d07171e35dc85686ce9bb321548c191b2921f376415d82c9121d47461338c6e9b670ed41b640d581aa36ca8e3cb591c3546fe7328e2106ca2f7a8d9c20516b21c3c6f68d5923662eda517c53721fa46da4b6ca2f058e25b28decc0716b230aa8ddc18118e919fe33f840c9bfb3bec11b4c379bfa30da8dbcadd237546ae0ce819103a946865c082ab1aee1eda65bc27104e632da801ce211a72400c7e2408f811e158a8cace4906ca2f4a8c8ce1d1cae0f947324dc389fe370a2d6cfdb0b9e16b480042ad83aa0ab4868497792ee25a44478caf12e144d65389134a31f1004898518d881e46ba8c1c4cd09d6138471951359a223f146f84fe1867a0db22f6c6770bd93a362228441069528b68c691349453481452282bb14510b0e16182c9057628b26d7c66d1b5d389675689349bbb189c5304daf8cea19ec64d4b8d973a09a45c64d3b85ca497a680cc7504ea350a66ec3d5230644c2667c25d23062982367c4cd0d9d25ce4b9897895bb3f848de49a5934a26c64d882691a0126c66ee82651a7d26967078daf04da343233fc6750cf619fc64d45499d1a097a29bcadd18e234e413a8c6e879f27a44d882bf13490c6e18d8548855733747128ccf07ca32ca131c53705560f3c1314bff8d3e378432f4bf997f22ffc69d8c409e4f014c27f8f26a313227c04d8960a30f0c5c9524aa3810a2a8a872c01521c945e653582a4a2ef30bc8b9c539138145c6222837296d700546c64b5596aa45c45b5836116c545c61b18367187d45b672c83e71991312662483e717ed459e22485ef0821455600e80dd020934962f18d24a29726fc45ac4a51409050e92c848080bb050c02e488d9bce37e41c78e0281b32e0c1f88be880bb036402e4347868e22d4446513f912e129444f4df78a4a37da86dc08707110c6e3aa831a96332c6432087cd1f113b0611e808c893b254c04d889681173c84760808a8807142424e416f880605ba233c3ab21b6119c15a513783b22212793cf270a2d44c62d383d4a25b383c6f583e51c0d413e827820492e7))) (q (q (ReplayFast.packedGroup 6 0x3a34195832909b200547b9410f85ba475455b80d1019e070c16c82b91a12091c1488d2909d2051c23a847b05fa043c560804b0646114480485ef1c763aaa087c257021e49ec66e414785b247541488d2909d22adc0e1814700962b0412b872c828f0a4415c8d1123aa09e416e8ab701a203340e18e7901be11c41c2872d021a051c3fa835306d63ab474e84f705430d0c19d80530c01051e123855f04f239e406f9013028e0d4c0d0c3430676014c03586c91d22140c6bb8e3c828f113421140ab815607ac121823b01d2051c0d0828d054209ba2a4c9ab22d10a86629854902da18a430482b4834300a407480a9015e0a4442181a0828f06ac055c0ab0a6d044e6a38a4d1b1d02c66508d06815729ac15c8e1104860a3434e82d701d203ac3968203054204142a48b01159e01c40a38479015602c41d285af0ac6013c089414780e2104c2629199028e3abc2208443080e2be47554e11848603a407582d7052237a43964a6b94d614da6ebcbbb06ce38026d4c1eb256d1f1e3e385bf081935061a6843f06a134ee5cc814f18e914164da8f3713e902fe28280be9a4f2f7c732835f1c8134461238d10905349848084423848e108c414926086d33b54912924119f615a41b44d1b9396270c7b789ac9a2310e457a4aeb8572091c5754d0392c23cdc4a94afd8572091c8f08bb315ea10dc5348a0113723d944c34af5a44a3b1c92085692296150c6814aeba42a485c09a8741a482137408e8eda89bb137495989b889bb1a6457e43698a26249c3a0836881130a0404481d486af0d5c57a44d995d6062c573914d09fa015403584dd09b1340e7948f6b137133ee77489bc86bb0d746934cd98bca12da65dd17b1375267e16082c7133d1f1e06780d11d061f1a527d163149d32ae22591b908a1311e4d78f8b13b12ece4718f8b11e1120627f820e856f2d7c0038bb28537120461d8f7b08c63b4c768829b056d30ee29887c6986f43b428c41439faa050a32fc66f0cee197a61ac93523a530b63138bf18d42197a5e3cdd718752f0e3e6834e976b0d8c1b08b98974349ec80e8350972f0f845e34b8984ca30525b2cb891a290aae5b282aa85fb195417e4a5d86960d24008920889c7149427145418a822972304cf830c12133c2a44b9389e6493a5c6c02919b12e1675b82ae8243130409042a99402144c501408981120aa467390d096ef13cc7f947558b4a3412392c38f0e49138e271854d0eaa3ac259acb8d04ca09cc5da4a9192aa0b1c4d64a83a17a341a53ecbdf172a09b45d64a77894a254a535c24305b9135e64e8cfb09ad293e4cf82c112a529365d092751b1529265c883671a35290e6238273181528fe11b80db234d28ee6168c349437072c0e48105228911961d58465011a0ad250bc4dd1a82138c6a144dd89c2137426d8d44881f144c2074a1589e22b0a4fdcb9706ce0d6c5c949df96ee0002480cbed21be2e12211c9d513ba27044ed842313a122d68888a6b21a522ce64c8cfd23a2342a22fc45f19751bc622f86f103be22ca3dbc1d7226d1bc622f8cbb123119462ea89008bd7077c69d44d3989e33240c08e0289a3336c1ca8bfc877732241ca8bf085572f2c5e1839316c50a8e4d782c913bd07d62aa85511d6a153a02dc1f50cba016a11ac25f0e59016e11a83730c0e183c15581f50c1a110c1b6828f049240b43238a9519560e0402d90ad0a6d07d611a837308860db414782ab0abe47e415182d905ba0ba40b68249073a07d41df8da885470aac11a83730c1a0a342ad8650846b08d41558d56846b0aac0e7865d046a0aac0e782fb0abe11ec16e4235846a0aac32e81ce846b0dcc15583bb0d62134416c82dd04920ba422582910e5e17c40a282a3092e08d483444d18556073a1ddc2ab20510d0e6bf8ce504ee320217ac9a50b9e2b6a161c33d07750aae15585550aa2162c01282f505560dcc2c582c30c1a181c35b83431fb619748db43438cba14da17ac2eb0bd62a52161c373048a445c15585550aa216342c5802523790aae1b6833306e6104c2c6858b047a09142c0835305860bd4146917108860d0c22f88b50c0e18341c6853d09a60aac093885d1fee0b242de8bd509a2184c81c8b2689a7104c25289fa86870dcc17a844322e20a341b68333082609141a18a45149a285c52786f1123d0d0e1b982f50c0e18342219171051a0b0c1c6836d0666104c2c6858b047a09142c08353068616f4155812710ba3fdc66684d18b5a4a344d58df11c2235847388d1085570aac768826f20720b64769913085571edc68182aa868728ec51f8a1519761a347de8f7685eb0b0c2ab855306da0ccc1b9858d0b1609142c08353004a0bd421f847b0b92445c09384cd04f2348426991a10b0211ec16e812704f20d0c54884130a7a47921a1c5c9099a290c8d083d904dd0bd6161836d06e616342c5824514920d0c397829109a20bac2d442c386e616342c5824521060b0c8b882f493f724dc53e8a8314363e4c80342f58c0e183492542c38a7a09142c5858d06e6104c1b69221058610fc59a911721063f9c8c7812710ba449c666847124d20bd40f0921c85eb0bd450585bb217617544fd42f58b7a0bd41648eb3186e29da59ad21f23c90b0e91090831fce13341b9841306da16342c582450a7a0d4c148872f0896117c13c82eb0be2100431f86130b02) (ReplayFast.packedGroup 6 0xda64b18965103e23041a184451fea4364445842312ba256c20d844f12ce0da44ab846d23fe257c1e28e54889f01c42e1857710750da60ef85650a863d441b4442387f2259446083431fea222c17e8959018e258c0ef856508460a3c4a98699193e3d447ae874b09b61ddc25483b2884723041a182fd12b23fd444589631d360da6147895285fb108c17e434392c20da41a1896486d30da44b042fd85fa2584224c36912ca23041a1c34312b50bf6460857112c6257417e89650852222c4ad83919ebe0e42214c1df08210bf62b8857d05f9108e19e832e88231a448c5895a86d3230455e82b112a50d0e2fa849f085a0f7444583690686258a1eec3dd085a256a1eec24314ed0e46121895286d3078c34b8565104220749078f4f0f3e1e943d58ef50ede3a1c3e7858909b604e44a6857d12b23e047ef86592032018c1c980771ae23e3c052413989b6078c24782e5018a1654789928b01ce014c27f8525006201d403285190f6a3a4435981651fca04e4383435d929a15f44ac434392c210b41a18965051e29da1a1cabd067709144a9432f8cde19ec21f889085fb3fd493b824885a709144b142b18512230488a894e854f08e44a642a39bb60994705429b84b609740118ce6846b0a9c7f041f78a4a0862083c1072271069601a90648343019490b4183a4c62f1c62041138a1a2f22076c1d90136060a066c9fb06ba2e6203fc3911ad5009e08980ed00fe0a3401381a50476068476b80cd1fee16b48db4113834203b40d282591dae0334684823b1f1a01fc1468027022611947ed91b6822701240fb91b681db01fc1468027048e03b408982351a123f2442885cf1e5a28ba11ac027046a428a089c65d1f9103b603f828d034a03b403391b681db068411d81a5053601fc1468243004e096407683731f8247d408940ed83d603b40668d09048e104c307860718763b9415885ad055e0a8c863911715e90ac61428dcc854716b4157854913810a6e0d081eb00fe0a34013804904b203b40fb81a5236d096601381a1046b07ac07481b1893240fa089c17b022647f40d8808d099a037c11a8a43085108d65aa8bd118b2000a0d8c5ad056226aa089ca5b23c1033e0358f251ae1021e34980ce80ff01fc1c68027046a021c121823b052209e40d281a110ba43d423f8ff703620dcc15691fd022506c60d0807f004e08d423f824308f643d41c6845106a63fbc729907a8227037c0898e531c09044e26686cf02262c940d88b0c846b090c043807f004e091c11d812710ba41dc7c68d09077a333423f86b1046a04045818a8b0092119211ac29124f61cbc49a89a4810f01fc05980ff004d01fe03f8027048e4754684824304760a4411a855f10a206840f592550dd611f407680cd010e3fdc7da90fd24f62e8467f90f306da2be44e0844f23d508d603f8027048634248ea81a103d6495437580ed019a08d412c829b08ee0e14150cee51dfd0a6e83d8eff1ca629ea12cc291009247dc5818ba10e5e0dc211ac1a1004e01fc68491d50dd607ac07680cd034a4954121847d08e20e1411a8ee514e246fc1519134846b03b40668049160646da0d2c1a10352009a0d0c127004d02ae4f7851313e101fe0d08029004e0114851807f0152090c0558b00834306940134147975a37441b28db6821f2fcc5858c06819f1a5c50340ab90860a4204bc66721c5019e34e865f1bba2d12013c53700ce009c23f80ab0486043c04b80670156090c11d80cf1ddd025e0558243021e02ac121823b00ce033c04b413b9286027449b40978476090c123833b20f2025c1b2835f06d20a3457540278156090c013810f86a6025e73c80df06860cec83c924300a613fc91782a10da609e43de82910bea2ab43fb8d38804f019c32e80ab048608ec03380cf1a12475412380df012e07ac92a86eb05a603b432a864b08ee17bc54780cd0e5a0e14667810f10520a34013409784860ae48ea8e79048e1cb41a1833b03f6014c0878ec7012e485a087c4130275025e681924102322fdc26e8cc918de46a48bf80970262212483040cf9a12475473c80df03e2492423c846f08fa248c8f18bb905ae033c0878147046a0d4c88b8279034108d68f18923019a0e141948422828f201c6a0410f8c96091c261857f22f22df4593810f1d6d04ee804841d051a3b446df410f85060a42033c537015608ec1218d0923aa39e41238ab705ba070c06680cf01a2043c146814708f604ec03391f91fee08d41b9836d08863a7211acab701a2070c1ee8af9213e08d47e0806f0c5a3f7211ac0df0c0e11241fc84111da22cda033c47b1a120eac03384c90a6a0dcc1ee829a82770b740a3847b021e475455b81c3072e0e8c11a832302760ccc1b58fc10fce13a456082d922be13a416c82b91fba14ec12c824b1b023a14282873b242904ee15c83710826110c90a85050276091c3a08bb2846b475455b80d1019e0a6c8d184c109960cbc00a8234853717d415c91d51cf2037c26c8ed11dfa3bbc7558e3b0c0e183c8b34147821e475455b80d1019e070c16c8d09048e157c0a384f705fa371c57e83730c1e0a6a27bc0d1019e47d43538ff50c0e3a3461d842395f23a9a0a3c2470abe043c8ea8ab701a2033c73c814705fa371c3fa836b1f821cb476887c706050bf612382b915ea104c1b88afc828f17d406f91f51fea)) (q (ReplayFast.packedGroup 6 0x238c11c88dc84370d4c2178eef082e1c540e6843110e206f41c680bb0032104c2f28353071a461c92b84b6839b06f41c68353085e3bbc20b871501760064475889d013601945b341bd86a610bc94a8eee8377103c64f4019803223020a5c42d094904e6032868d0fe6052c7b84019803225844ad842d14ee09140de888b003225844ad842d104220744b18697241e1e7c3d287ab1dea3a1c3e78239129a15a48128ab9056204e20dac1351059052e0dc81b50376052a0dec01907ba258200cc0191116090c0de4019837a0a9c00c821b047e07344b1423f8d5e0b9c49690810b1d073610d896503be0734208895c8437086c4aa92770379086e10d894d018a077c0e6895d026e10947c241bd854e16c410d894d039a257409b89530576259413e888b047e06f44aa80651fc61bd4743874e837b254c0e6895d054e16c415d896504fa222c3538019037a327c40589630d1e163c32b8966837b07344ae82a70b62254c15d8965088a08fc0de81370e8e1e241ff81f386660dc20dec21b129a07344ae82a70b620aec4b2827d111603140f082e5026e124c410881d0cc2199c2ee85df10161d1c3a587430de606f477a8595045a01e40f981e1026e2aa47b380f300be018c38e8fe48577078421390be84fb091c4b181cd12ba3fd44aa8425026e09f2153c2bb1116077c0e6895d054e25944ad8f5f12a60914208896285770a9c4b2895b039a0cba153c2a712b607344ae8019103e0a3c4a98d8705722bdc8b18dfb0aa2155463c86b6854f07344ae895b083604dc4b1828f12a609f6635929a848303142b48802843707344ae823912a6086c7af895a8437090411d823912a607344ae881f12ca1a9c222828d129e08f44b191af0e8e1ce47eb824b04fa467c7e0861112a20aec10d82b9054d086e10d8bf118f213c402d42bb839a257411c895315ee0a9e6c3895a84fb08e44b2823d12a6258c34c81cd12ba0a344a781e105da00642d88c330c260aec4a88627154a259a120c1cd12ba2554212823b111608e44a981371fc61bcc3a38c9f047a258a11fc1cd12ba07ce20d895a839b07cc11c823f12aa207c0e6896500321a9c2f281f305da125c31289670c2611044a986110b622a920f9c1f312c607344b2823f12aa3fd44458019054e25642b380c7092a077c410894d05ca09044a98699051a202c7f88ebf1d363d444a7874b00be018c26d8525026a1ddc0de865902ca09f2120c4411e0908fe0e68965047e1c54445423f83e6258c0e6896508821794353801923e23c1416d81c3038a254c1e184970f62184c231895912be1c8c1ba84590f361d348d741f3839a259400c84410bca1a9c8f882db038a169c24b8de1219618420e6c1f312c61aac0e641f383e608fc4a941cd839a255421f901b1116077c00c82a712b23c144a9869505f21d2c3bb823f12c609041998f7d047a2532120c1cd12aa10fc1b8423f803207344aa82a712b210fc120823f12ad0a9e21f833d0ffe47641e0423f83c2159c11f842312ce492444542418482253c2eb81f312a646bc3a387df08f2259c62b895a848307cc4a991af0e961ddc3a38783039a255421f913d23d23ab4199895907861964445901b0d42259c4ad8433224108fe2b3880483e7073491c8954839b07340f9888b05fa254c1698569054d07ce21d824712c6144c2b4894d231a08fc4a941cd839a222c12389630a260cea0e6c06503be0bf44a981cd129e3aa48e789630dea090474386c71299073617e89530d5e07cc0ef806500320bac93d85a9039a030407386e30de62efc4ad42fd83be019421d869524263d7200cc2fd12aa00644b2834312c6091c2b8888b12b2230403281df0ffa1b8c3798c6b23950d0e4608343111600644b2856505fa255449387d30dce01940ef88030ffa03141ae43438032259417e89550a261594460833b848642dc4a94335818e1ff419a86de803319bc33d83430c22006426784c3067611244b0881f0b9a406c2274343918200642ba89590892258417e89550d0619dc337844112ba212c1b44019803215e44ac866f0d0619dc3e688c10892258417e8955068611044ae836998d6049c9564019867611244b083430826110400c88c10676258c17e89550d060a341478027129e254c7a1888a8033256c4ae88c112c6207c00c896718d6049c8868cc90a86255c236895f23fe4ad21a1c8c105fa2554635812712b610c4662433b8892258417e89550aca091c2b88573111625644a680c7118201940ef87fd0dbe1dbc94e83b312ba0ccc220806f038247c217ec66f11820d0c1b4895b05fa222c80d843f065f0e444ae42fd8676258c460834305fa25642b280c70852257421f832f1e0a0ccc4a98dbd076510a64608369067610a44b14423818e077c8d78f510e961b9c3bb910b01c90cee4ad824711820d0c2b683690cf610cc21189570176119423789670b6e0cec4ae843f22a239840e08b29081a1184930433b9ebe0cea232c8c106860bf44ac842312ae0da42198573129a257c70983771f5e391c3b9843f0f123c7c4ae442391820d0c236895f08f223041a183690ae6253417282fd12b212542b289670d1216dc30b842312a607cc8a8895d0baa0f143d9442392ce091c44581df05de2bdc7a0436991820d0c33d881f12ca0da4222856d0ade4ac493b801918d6049c57b82dd1945) (ReplayFast.packedGroup 6 0x744211440b83a2102a1e0c1d1078108d60e8823484b3074412c406783a2019a4abc1d1178502260e8808892ab07446f4410783a2041a4a9c1d118a525460e891ec916b074445a428583a20a124a7c1d1242125360e8916e928707448d545ed83a217b2496c1d1226116260e8858884c70744131492b83a23632466c1d121a123060e88fd8820b074408248bd83a241a244ac1d11e6114c60e8853091230744833484f83a2213a329c1d10ca522360e88db091170744588484b83a22df2424c1d116ad17be0e885ee907f0744619482d83a22c9a414c1d1163520860e88b52903f0744580459f83a2167a027c1d1009d1f360e887cc8c7f074431f460383a2180a40ec1d114c114a60e88528901f074454a480783a22a4a402c1d11519200e0e8892c87a307441e845a983a216a2198c1d1066116460e885908933074424c449783a2125a0eac1d103a91ffe11891a48feb464c4eb47f386e22cca3e9c8f50a2623ca3e3c1d11516008c8aa47b783be3e423d9cd051e891e760f08fba8f3709cc8df478b84861e2a04bc4350a26025a3c5c28f05121e2a3ccc2fb19451e2e4ed899111ce277444d81350bae1a440ef917513a51dce2708dc28ebf1d3c3a9c12719451d3e0bd8119119a24aa1f5c3eb07da332a015c35300551d064468b651dca09c43a08fd119591d067e88cbf071e332239dc5f919951c961ac91b0804f0744013457f83a215fa391c2df05ca283237bc1df0dee3f8a38ec1cd00311bee5198a450a862902378cdeb1c1a126c686446989fe11a2359c3651cc519ce3e2836c89b301dc2918eca83a3074437884d924ae13cc59986f107463bcc3394679806a0d9c19244d9969a136456944a9848e225a175cfcd15510ba604986b285cf13fc42041d383423c2a0e8c71d03a20ba40e982e70ce60bac55b84a885d70bac17382910df619e4174872321622d12391c6fb20ae1bc238ec6fb20aa1bc237dcab11de640b42c0835315de2d0427f8ad309c241ac27091028af315e48e28df4893b0e5c24e46f58bae46ca091c4e502463aea378cb4115362c7c5698aef06ca13fc17388408dd7014c01b84df09fe0d9461b46e38802425236ec0530dbe17e436e46df86ce334a36ecf2515591b0e20086c28d9f139439246c787263af2361d01f0046493235bc3650ee91a7e7678f388d2b07b40d640cf86be0154067468d872e3ee22b7c56f18de00cc5ca4683a012179420e46778ad208ba334c28d1dfa2c9a1adc4fd06b61462332c3a521e1001e71e838d000e388c663925d1cba495c5ed8d3506a6053c27382db1af5001e6268e6521c2331c0248d3504e638040d48e9504da001a24ecf950eba004c00a8db481ff1274724838f1c3a415c83c81a7168203fa330c477021919567e78ead04bd192e33581728c5b091c806449d893a31321e9c4cf07a518a68508b6889ef0c2c27b41cb8392072a312c4e52399035626f91c0803f007c06a42638cd6098a141c67b050518860df8a1a8c131bc422fc49f08bd18060ee87b6868319e41a04287879a0a1a0b7c67502dd17762098d1e8637139418d45af872a45b226ac395189105c6174817087a713541e940d5802203522d3d12917c1162634f8b1884c719dc13142e385c61a242eb866881db031c0b1837701da1bec3b78795076219943ce457f954608822bdcf2519a515e60eb81d903b621e22bacd351d3e348a1ccc4f1073115be01a803f16fd15b60a782da882333142088d328acf0d9c5e941a1834244fa2b1c2771c651526029803709ca2ce41b284ff0ea21dd48668f3f0af63a442c281df210a35da29dc55f10a242a43cc80ba8a6b0e4c797450580aa00d40d282050fd23e9c0a881df0e1e1a447d99236841f00d43bf87110d72138427f836516b21e2c107843305b5083e27f8053006a1dfc3878e91041e1c4435c87170da213841b2878b00d62bec16d86912555140e02a875f206112761c98e48857b127404d82bd1129028e051812708fa430206dc0db240e28fa27bc1ff211513a61b28bd689bb1d4441f8752868719b433a867b0685136684e826d160d12a64d58b1288d33a646bb42558c3609547bc42238972088c0d64465917a3e2c45644639d7a01dc82442af82da16b415742a599720fa472041cb838e072c152444f98023382224c03b20e110a601d8324850719b41418ace82a704dc0eb81bd0236054a211cb6b0eb9102e6d7840a882f14ac310441184e237fa1ffc4f316650ff60c0801887bb35c484b86c320620ff483e415189c23e841af8150878303fc13743b38cba0e461d1855e858b01d474786d90f86411405282c521550da61ae8bed179a0d845f4435d86ba0d8c1b28e7286bb38cc1b38e2e8687125c3018fcb10c90cee03b90630dba3e92197cf591e250c3e34f858e81cb039494586f085f319b418742ed996e02c216dc05303490b4e273904e8563444c43c41238dba048a153c03b20ba440a13ec9c3135a226465789ca847f18347f9421b8ace108a0e6d21b13a5060e0c1928e838b3584670826d1a9d05261858148837b058c7a341878ae63d32037c18706a610bc777841708260d4c1c691f1038201bc3fa82ac830f06f400c8353085e3bbc35384170bca104c1c68715039a10c4438821b030e15c425681c3038a0b6c928849708d212220c3c8f7013607644798187101e))))) (q (q (q (ReplayFast.packedGroup 6 0x193c24b42e3826e077c0328334856b31e440742ab9c4601242d28e9508fe3722150c0df121e028212fc25f06c60d845f5425f9c620d9c5e5421d976a2922101c93b140907b633a85e512ad05e601a912a829b04346c4410982320b1c65141058486196c2d285b103da080c14882810212024407580e9103e0414466868502ba05e473d801922ca328c84c8a9106e619cc199821d0826006412389ff058e26ec4718691029a29fc4da86fd087e1e8479e9222843b0b1c4d94109840616948408203047604240468291050207b47e5857f03e20eac15041098cb608742d290ff04c2042483a801922ca267c651421d8c4e342415a42038cb61694302869d051a080a0f6c65b0b4a2ddc34e860503da080e12f8d0500460a120f6c28d16ed07ae14685ca805b196c01640b984620872025c4131c4900b605c84f3005a012c02285a504c2008c23b84c308fa11fc1c487411dfd012e2d2828904b900b605c84c30b4a189c01681ed04720a2445a402d9f6a02e4279804508fa0a44025802d0102198423f8ead2026114419e8b4b0295012e02280b90522095c27985a50b623cac025847d0c1226d44dc841f1379012e23e8045126a112c252837308ee11f449a844b055a39548e38a67078a298a016c661008a0a4414082571f6a11f41018ead2026114419e8345005a1ffc4a18fb508ee43ac05c84f308fa012c05a8741029505b6744920e824b4264897827122d102e67f980458cae196c02240b3848e00945d4406f844e04942bb4045808a3ed4313806f010243bc41f406f808a3f547da862700de3a0442e90ef105501be02285c102da189c01485c30d2a41d441f857717520922022c28f00de011430685c308fa02e4059905106e60ab48f040b98c0a00a42e085c30d3a09242bb83de80df1a7401485c10b8602e4146904b051e18343028477005217042e1847d08fe190c41f8c230aee384c41d80df03d6052c1718f4b17c6316451d8c0b055601bc2938b8885c7170423e8a3108060a5c340840d1d09005e00b82e28a5b005c2f544e5802e1f2226ec0171ed9126600b9278892b005c3844493802e1b02248c0170e0d123e00b87ea887b005c3d644038cb63ec21efc643092d0f2e27f84dc8783189c8ae43a983520be21bdcd2118f20a4219bc1cf08a1052e47389d913a6052c4d741998b9203be23e845081bb1a5c3f78bbc808b01143528247004a17042e180b99752163a022c04501721a9430285290c1a13bc12380250b822ea444640b98b3e011682a858b0d4a091c02283a9215201f61468ace808b162c12286a5048e03bc33a807d008a007441a85590aae02e481f826e81730044123802505b234bc0cf804f0805011603e804501de091c02d8fc10cea08f412286a5048e02e4893872c8173162c12380250ab2155c05a80ad02d6037401680b904de066424c40b9848e009416c819f1116100a03ec247048a02ec2ac82dd078101161d482470b1601f405c80450e5903be11e8ff9048a18fc2f085e31f122afc16c91b6802f0cdc59680ef06f62c8400b84e5008e0e761b58f9a81df2a740778b3d15aa2d0c1e58ac5073a2cec20083d904d62c221e5d09b002d0e761f38f0f0c450dee59e80ef968603bc1bd814f15390dee077837b07da0104249848f06c21e4c52040ef81de0dee00b84e520ae2c82077c0ef158a42cc00b40ef958a2d0c54e836109be00dc1bd831d0ea21dec1ce80170922124c56c83cb01de40fa1cec4df006e0c74914875a86f70f7c59d4337953a2d0c1bd8b21066e290c3b2437b86f613942798b33002d0dee1a98017008e13942798a9d147e415474b8e770ec22d241c6876b165d03ee8c489d8802f03ec00b839d168503ee07d8b491566005c1ca8fc515a903ee272903d09260dec59d8491092a13945748b0901f60f2c35d87571566005c01e843d167a29045a1437b86f62d0a24ac4e5002e0f7c59e903d087b1834272437b802e137c2728ab306f62cbc3b4839d86ca2a721bdc39d0a5a3b0c0119138802f2acc00b8353164210f4819839706f62d2221ec4e5164213cc93f801686f72cbc5198ad486f3195c3018fe68587195c2af401786f22acc5908a45002e0e341cb83a3165e2d241bd876d0e3229aa00bc4e509e62b1424a8e9714c2495c00a8017167a2a740a7843d1676168c24e8f33212a2cbc1618a6d08de414c38a892910f929b62728495091e122c536865707262d22522ca4514c22cf2535d17f15a9298627284f31e2a1834526cff3116529165628ab309ca12442478a9d087a2cec24e903b15fe2cbc5a4847708fe11f41c98a7486f32c8454e8b4309ca388c1c6804909e643d41888b49165e0de43b68a438e323e8456a4a4186c2137c18e476b8ed60de251fc495092648ca272cb4f15aa09dc1398ac5199a2c521adc6b50f6a0d6a1acc03d09ca437219bc495092601541ac83369467125442f923d0ed9243e03a90c288af328c8fd890e87ab115c1ea4a1b81fe398a506caf90016479a4ebcccb2132297a4c8cc9f230a19624b3c1e52401259623e85c882b301940ef87a30f4a1bcc743815903721eda3f9c7f306dd24de49b811912e9258e1bb8cc092c310fc80d495f89ce3d8c102495d804a09242bb8b3092b734845674959983a0e546be4669981e46ec68741d183a219a21a1c1d1068506c60e881b08847) (q (ReplayFast.packedGroup 6 0x280423e8a090d1201ec4fb88f3084e17545f287e30f1a06544f7411780f627dc2ea88f3026e078c349917513dd021e479807b13ee021c50081e3022e17540a98a091b9627ba0a9c07b13ee045c2ea88f3010e280421081e308e6455c4f789fd0f461e240ca4117940e0a3c4dd8087013b1f2c5004087810e272c23c8a09022e281c23d9277013a006208bc479141223cc03d89f708f611b44f7801913fa046c1e285b70f0d021e23d847914120064043809d937632ec04e846d13f9027634788f303ae0bdc3a587670e8e1e2403d89f7037a27ba043c46d13fa27bc479807b13ee185c0a98065013901ee47981171402021c5038abd00f626ea043c0871396045c5008ac7025b0a3c4dd408793de045c500842d010e1aa45664087822e280421684430bca078c0438611008a129450489bb036a320c8a14117822e0a3c08b8087025a10fc23889fd0d5e11ec4ed913b13ca0ddc4b088a113de11f45048a07086616dc0c2899b0be222442e48e50830b077c08e8fa2825b021c08b847d030a110404e89ef1412281c2db8689139610c40ef8065025a1f220c2cf05022f26ec043847d141227bc164808708fa282434781e105ee1d143ec847113fa16f431e40878032021c5048117137632ec315874b0e021f2c50089ef232e460450384310d4e272c4b088a10032046c8ac818513fa11b43d641178032021c50482cd05f6045a04ec2431141021e00c809d140227bc34d89bb051e006404e8a0113de1a6c4dd842d0232075c50380870b7642143e4409d803204644f781270f9a1e6404e47cd824e1a8400c81190ebe26ec23c89db0f9a44ec4b0846f13ca228407689fc8f9b090c4e588a1017601943d68b5a813b26ec04e846f13f91f2e25289ef085a23ca3e4c289133506d60da828b13351eb62ef89da8e93403c4ee472b8b2a1cac11641bd837a198c0ca40e58c1244fc67d9225018a039474387a50e921bb485a89b88e6b398469982731bfd169e2d387348f2737b46ac82e7176d1db629b81d10e591dae2de89c48ed331dc6318ca318ca31b414a86ce8ecb0e542a446f18de230c215fc97f13160afc4c04761824e2bc465188970ebf0b1c00c407b851201ea120c9db113627044c1824113b91b063608fca884b0e9402343fb87260fea0cac41b03290b8e21282e282470e54091475b89ce3aea35bc0370d6d0f4e2f483d28eaf195c0164179808605e20e5c4f322c106fe0df81ca803f007400f4573848e15ca15ec17b057905be21f816e8a070c1c28147418cf6344a19dc38f0675054e20d8152819b104c066421d843a2f42187c657061d1bde2ef88a28ac3150c77691de8abb019494f81b90ded14ae209901a8a131d7c00c41ed83da1842211c58b0c7e142420b4379a40a178214ec3791ed213c41228581053a16342c584230aa217b44078c790a5326bc4ee89d513a63d7c473442386f23da411e84f10eba004c7fb801521e616342c583990ac2420c29585290846178c2ae8536884713c406b83710606102421144ad895a32e22aec2830bc10de6278917d2112157c2ae8379142a203c19481410bca1e2c90683708abb0de401284f12112105c8be882d02823da21bcc4f110a245f42ae852b0e820de401347419f9249241218027109e181477f41718c4e34840b841759f3a3fdc0ba86270046256a275c4eb09ce399a11fc4f3047d1cd65e48b9717991cc6199865912651c562b487d68e130ab44b7430d8a460c3236ec0310db91c1e06883b9004a200c2c885cc8dbb00ec5ca441f883e21545c8803118111b06093804525011aee27985a501651ac6009801b10ba31f234ac137253515ce2b9857122a51a160cd84be8d030c2426c44a9895226ea33ac9db048e226a2e5d1650b9501ee500807b140d19464f889ed132a4454475463b8c321f2c31d464d9ca6439a320c5590eb9188e2d2865b0b9918561b386dc8c070d9c55644d98062136c26c44e589f213ec27245eb971e188a24ac4950e6208b22f1c60d1fcd04f6320813c8bc30bec7ee45df81360062201c403124117162e485768b671b94907419b8ba618542d98689087a41ba0c7c18f033607522a7c04323590ba6020803f220d045e88c8752807300e408b82e88a5f04047fd4313862645fa1e8cde10ae248d41e8450792aa233212ccf23236d011e0238e970a0e096405d4507808e3a5c0d581a70a6d131e18086b0895b0d7c6634187a4ba0dac005832909820cac008834f080247dc6618d3104ee396a06bc5df19ea00941b883731e0a061c355858b0746208428380d70aa2153c414829081af0dc47828cf506e6061c1d184ad0386162c3558821073249440f790f505ba035c6e385c50a6d035e06b8372830f3c142ef8249098e061c23c91dc898f177c7828249098e0ecc29744c78bbe195c263855e8a5f177c01281cf0d4e373c18c8fc10f9a14bc6fe45dfa4920dcc1d18fc88283157c161865d0281131e1d1805a8973194448285df1281125e5fb8cad072a3322247c8751d750fee27382a684c31cd4247413d8c9a125a05cc29f097202046f184cf0172098476688cd002a04f440f84c686b70d6c1fd45cb824e332a2bbc5bd1995037608d80dc883f00f401b804316b9100e08e811f11950f7e0f281df11c50d1672a8e6107d233120cac137228102a60ca80af0152210c40f43358c86) (ReplayFast.packedGroup 6 0x3ffa0d8cc431c7e0e4c71b41a9984616420bac11d233905c62e389ab0b420aca0b7ce69040d050685c89bc827b0ba4634410f96f609ac5d540d781a207c40d891e280b71a84295404d809a043c32e859f153e05bc06b805b055a05c40a08245027905c6087865d009a09142c6816f23860b720b7c04d0b1605bc08781d11e2a16f20b7c0d700b61134026810f0cba162c2c6824505220b644a8927a8283013406b82ad021e016c2c58247004a402475c82410b3e491209ed22d1445043e06b805b021e44bc156916904e609c48df80a32131043e29e804d048a035c02d813d02de154c2ab8141048e043c23d860923fa184c4d689cf0ed62f520b7c13d021e013411e858b0b1a420c864816f02e23fdc0118acf236d05c629b82af145d05be09e90832192035c19b827901ae013409e90832192133402d82450b0247f45dd8e010e36356a09ec0d700b60134122810f08fa091c0d4820d03a5043e026816f0ab2091c06b805b02e245cc05d85550aa2162c1228025152204f4093810e82e301340b785550aa2035c11e858b0b1a0914123802522d205d40b88a4e83eb1d3c00c416f81ae016c02682470b02443c20f816f22d230bc7008d5b1bce14e43ba416f809a091457b40d781ae167c87a827d0a6d035e06b804d0b16091c01282b481af01342c582452066091c012816f01ae0dac0fa829082df0134122858d0b1613c40b7903304fa154412380250bda156487982c3002a004c942801912560a741d3843908960dc461a85890c8e120c5fd82bd08ad09f613e8649009a13c42a8814084fb05bc13e804c858713c4320804c84fb091416e41d3a012074a0b7c16f206508360268247035211420b7c4f1009a162c2c68245048e00940b7847d0ab2154418785ed06960054495820d06d6108c63c844a841b3d2c23e802514de24d41a28c3482df01341d1908f09e2091c012841716e616342c588212106108487a8399041a0dc42f1816f105a17cc902837904dd083602683a3211e13c41238025082e16342c5882107320dac76e834b06060054204892a828301342c5858d048a091c012837b0c7d01c652f8cca809b013402d90f50586013402d84f1041a2b0c8ee908910a201c41e98141051e181c2f2824912ba3bec1b8420d809a0e8c02d413d90ca04f20e7c0530ee501c6026839100b5015e6bc8e5d0a1a2f62026c3bd05860bd403882490b8a0ecc1d08227039e0cb413b827d173e2dfc5d2909b02022d9c1a0820d009a015c5e7834d15c217ba196cd7f1cca2f7c6d380530a1a08343908c510eb20cb21d9c29f07662a640118282865b0cb429d8e21071a2ce213ec1cf0b8a0b0c17a824900e20ae429e82770a8235ec640810105060ecc1d0827d06ca14bc6b24541839e171416182f5049201c40298541044e41e484d8101189a0a0c10683b31b45150602981cf006a0b0c17a8249044e1dca1d9c2330ca642920e7c2c305ea073c124822700e20ae469c8ce51a6a2e542868e910f6a172c1d98aad0b7615021d9c3b3225d021e20080868b9717e430145c580e216f654f872c83ff07e40ff8cfc80e301c48db85b78a5e14da2b9c3eb2459157e6998b9518de34e469a861519c9156e70e8d650a1a2f12131c89b138226bc3d889d080e3073c16182f500e214f4304807b04c60cde8b4879b225d098e4e18e6b135901c616181cf00e20a3419b8071051a073c804873480e30b0c17a83a105860bd41248233039e46dc7688263109214dc39a85cf0bba01c42ad42f5839e0a3c22882fb0512157c2db85730ab60bd22dbc28f1aad157e0e7828f2011131e30784c6877b195c88642c3804e195c8868026839f0b0c88681cf0746073c1de805b0abe15cc0e7828f08f645944eb455f839e11e40e7847b077a0b7457b9165194513be1e587a8858711e40e7c1cf09de157c2de847d2005073e16180270abe11f4561908910a216f40e7805b0cae15cc1d0895d0392468c2db8b8d15f226820e7c5bd10a23da406b8445039e0dac33945bd8cba157a2dbc0bb22d245da2b9c5730512091417f82fb047221444a687b3145d15ce147847905f611448048adb099711fc093442189e2359a1e9c13d0ca614da1e0c62f0b890ea67568290813b0a3c04e847d008a1a74308868303a7074c5ec409d875206a40da80451076104c303809d078220b43138a2e878308cc7da8a2e813b11f4329856501390ea60d481b508fe214204ec53d057205ec04e86091ed63d3c4dc41b5808a06d41d484b708261a741e0847d051e0a347ed81d314f906d6022869d078206d42f387e7103a1cb20dac28f0352011434e83c10c0e1cb429b81a310960a34528895283530094022869d07a6162c5ff83c10352068c14681b50e590f4e92382b58aaa154415a434ba0be016a1a4c64d0b9509062aa855118f2194a104c2fb1cf906d60da881c83c7069c79a41d783c228b485a41bda2fe3e8473141b584b615cc4a9419580a6435c104405b822e016a0c2c7852259054e12088e6825b0c8c1e98d80822f009c32b82472219021e1a4834b09961e4203dc07b13ee23cc04e817b13de021c4dd875f1b0d021e04e88f313de046c0bd8087024e090c45080bb0f5a2fda04ec117140e04b4479807b13ee04dc04e8a090d1e27bc7e3811d05d5027600c847d0139045e00c8117140211c44fe8019022e))) (q (q (ReplayFast.packedGroup 6 0xe8c02184e1009a160472f83611afa2bec3dd8759063a0fb484d8cc887a70f4c1b28bdc87a701346be83a321362f74664804d0b021c6c13b827104f2399c70183bd85f6410219cc367029e3c9a0b9c1871af103fe2c083a3001a001c02883bd07a5001e081917f0e221ae438987c30e1e1ad4273803b02e6152c2a38bdb071a001c07f84b30a4a015419c8b2b1b450f4e081917f0e221ae42738581198e2bec64043bd822209dc13583a3020645fc38886b909ce00342c083bd15f6146c6bf8d530bea2dda1dec04d069a39941d9c6bb09e6491c7f943a3862a08f42c0810307460e54713849b0a4614948ca808d229d0e8e1d1804d1cc633245ee836504e2380c17d83a487470e8c18a810307660d4c15680a3237d0ece088804d074f126c7318bdd041e35f21d1c103009a09141d1849b1cc62f741d2c2e71af90e8e18a804d06a62be41d192470ae241dc5e043a38b6201346668bff0c99098627082608337066c25f41338a4614940998e488207040c60684ed07460c545b3914905b630721d1cc0d074631441d28273185d0e961d18ccd24850e8e62685b1009a313c0818c0d09da0c5420f83a3040a2d9c8a48c1d1e3a2d647e2820f188610cc1c68ee50222312c36184d48747040c5b38037062a45246268c0d064a3072081c10317ee0e8c628827718190e8e60683a5187213cc0818bf70c460e8a1d2cc0d02062fdc1388c2e820730e46668c2f0a5e040a05bc4f30092183409383430b92329405b43a384d6309a1ccc09b1f7d0e46172849486f7049c2018a9119450de61a98ae305e612b45bf434da14e331a099c08d1b4504c609881330d790d2e1f183e119950d0634f8ca281b303645e68b7b07de2f22196d1bf07e2426206cc3eb01b10c4e1c683670626061c0d8c1b1093a2832189c38d24c212740058e5486070cac00642f595be0e5c72542a786a6037c7e28b95223a339208bc11717c600341a980df18ce3b842938958844b13cc09386c110ba12f4112426d8d662f720bac175126d096680482bc84332ad4164920a83ff00dc18e41f3a4ae009a066c9fb019a34f209fc7570b91035e66682f301ae012419640d7809a035c09f85c904b104fe70083530222342c09f8dff06d614bc6f98dad1776380c26d826d0a0904fe68583531776380c06b8e01006a104c26d804903e63ea49018e2308f21d8c3e2813f127a0b6c6ad41f389fe356a0b9c4db1d460b4a06bce011776342c01a85f506a60c946ad40818c5e1722028c2f3199a003417a805121ea380c0248d370102392c18884f304e6399a040d0f51a6e397c70183030c5e00a402483750102369406b8c4f074a069c0b980ba81af138487a910301ae1c3c733877d055644046e9408186ea0c0c87a8d371cbe380c31780290102313c06b8e67055609946e940d789c2440c38886b900762d1c1a986350c6217e47d484e50a35020602483a5034e02040b9923a80a3003466682f305ea0c0c31780290092044426d821901ae09642d884f31c460aac188838d06260144081cc0d04ca309a028c30309b6086412c804909e60c4487a82ab03fe0d4c0288d2d1b8a06f438787110d72040c722830b0b3607cc40d851683e713fc6b94051843200c4088830309b600a431780d704b216c402484f30622388c1c68313055607cc1a982a706820d2c071805086970b342314341806212ec36b86cb00d60cde0298ce480a333f403b80311c460e34166905b0daa3a84028923108a611548138d3080a30384568807700623a84918885f08a6196481387791a62124402884f6854f0e3426d82cd054d0c4e6178d0b1bf245fc153852300ee1c3c71383131d421a2c071915b246109660248258865b3c8c56e4173891612247458fd30c96406a06bc049074a49f40d384c309161224893901b01ae42cc7e9866b1cfe05ca10cd0f5065a0862081ce230092040c2d18c971d150cb61558bbb175a09945ca4303a1ea398c181830f9c0218e47324303855638046e882651a690bd60068ccd009218bc860825885e73334006804917260962161c3b707150a561748bde82570124095426189b634da10ccbdd1de22eea006c04d1c3e34541308c39083e45fc3878ea1052a013470f8d1504c230e48bf870f1d22003410c8d92852b385c1d58ee50a4601dc1fd837f1d8a257a10cc219011909860068d931a2a0a546f380b91b6e09ac13042959a2a09c4130d09b195908be17987470fbe317a10cc2270ab50036006804d1c3d00360068bc4842b0984117400d801a0b0c68a8035052a139c786400d978a32b414a85251a2a139c58e8e1d1f421c3c38b87130e221df474886d10f861ae410c8215000a003411386df1c3635946bb822b09fe09e4591819b0b020bd46f382fb0492410401342f5995a09c468a419b8a8e066c28a42c3a13630e214ac2c31c420a4c68a82f51bce0a546db90ff04e232b217ace2105f6387468a8d651e2a386c5e282e989fe0d9c42042c3852634541618cad05d236dc7ed82791aca2f14817870f1d2235dc70e42e984da3452161c2771a290af667d8f0b012e26e48eb840f19f50ad631688e6810f0dac04342af9cca395c1f48cc6854b0a9471c429d823a15da13ed22d0ae638841f78cac84832eec5bf83fd16cd0836119894e840f081c665827316e1081e13882751739074e26785a10b4a) (ReplayFast.packedGroup 6 0x2a48b24085801a09e406f91691776380401b8d5b00f3421c6bb4077848e01ea030c9c113a219d417189d4808348ac1f283f1198500e669b800f9c5a399a003c23d009a001c7318d3509ce2cfc2c0824500822f6c6bd803500a640bc38787130f86003c724808d1b4614943ad80390dde20cc254898102ca079c0628f9f1fda3fac3cf81230d7e124c02880f1198d00e601c862f0083001c0268581047a398c69a8bdb006a04cc1694039848a001c02682470b0208f47318d3509ce2f6c6bd8035205e1c4c3e1800f1c9202346d185250eb60b4c01c8801246a1a1c4dc889f130e23c4114806512ce024407f4039800e39240468da3048e00e44dc889f130e278c507868f101608ac8844039871a01340038e6318061aac2c78a4b1122466c009847105ba370474b830e801f01340038e630b020dd450d8ebc800f08f4007831d0b0201041d1800d00720bcc0288353000d00e600780410746003418e858100c20e3401c8b7f02a232e40c38079198900e60208103063a01841c68581009a098400783a322061c4c3e186c70e221ae4387877d001a00ec03b82d3007241147ba82e10c3202145e9849d17ae0c2c07b86bf0192002c1a98afb0a2e146c27c84fb0d120852042c31d0082040c00783a3009a0984881870f0efa018401c904505c23dd403b838d0e221ae438987c3001a07e42c08151010a0d9c043818702e6498427f822b093a066c1858e54810f0d4c020838d001e0e8c02681b100190216007804101fe0c7201cc38d001e01041d1800d00720c742c08ba502a236640c38da100f30d9c07f40778082040c18e800f07460134130803922061c4435c800d0b0212cc2928517174a0d4c0a8831280c3003c020810307460134130803922061c4435c87130f86003418e85811c4e3aec03084b3174a145c0a883671b3203846d04041810a01dc00680410072003c18e82470b02433c38b87130e221d643e186b90c4a035403c838d215203cc78383ed07ce021c71b8e470dc63912043c04100ee003400790cf0e2e1d64123804d04c202142c0831d0e261f0c312803900f203cc021838d2152021c29282d30c5e1c4435c851b0bea42bc0418387149648d435680e281e700348ca8365040203961388bba81c7003404880e306a6114415640e3a19e1c5c3ac8f0707da0392043c00d1b3a2e948a7913903fe0f9c6cf4079a19e1c4c3e18078810b01dc0068581063a003c86787130f86189438886b90e2e1d640218041007201341308c031bc2091c042838d017642a487891272002328c6468cbf0a4a020c89c82d3149642645bf8cc30c5e18dc319866f0d561a943568afb0ff2215c15f84fb198a385492983ce810b003400790cf0e261f0c18e858100f33f143ad914e80ef415c02040619d7a1d6c6ce4041a136010400782470a6e19948788ca7001901061a98cf9001e46fc13b909b213100e601c90371f060134601833121ee491c12381e3215e457c29b4039801e0c7407f808d001e0e8c1a982f30b020134130831d0206440c38987c30d8e00346f08cbf17a601040a88e37007209c46fc40418ace391a01cc1bf048e16040c3838d1c4e152c28f862f154e0212007c31d009a09846f082470b020104081823d172a00c403c8181001a003c1a9857506ce34cc0c3838d01e634b403b8523007206fc03087bf0a8a18bc1e8808594ba021c042840708d6222c45e84ab090901860c3838d1d420df41d68087043e3394698829f00a613dc67e4039863a03cc69685230082040c03b8309172a003c1b38d33009a15d40c0800d030e0e3403c8ccd18de0ae4018823d04c216046778ebd0a6a118c0fe87bf00c2038c0be80390efa3a8435f89851e360dfc1be80f101ea408c39f8ed881e7003c2ba8181001a2e541b38d3301c30e5c0c3400f80f206046668c6f001a01040818b95006208f402682610b02003c83683d3093a1ed4698830b01ee023467783370d7d003e03c8ccd18de01040818b95006208f418e804d04c216041e987b50f7a1ee475087c31d7633bc0468ce51a5a07ec0298b050e36446c793830900ee148c1be800f01c6038409a856b01e60e420c0c041172a040c026858124ca0fa203cc04102062e54018831d009a16040c0926500f10606685804102060c6c6378181009a2e54018831d04c2160400683390aea0d9c6998187071a123c2318cef1d8234b219cc00d1a160104081831b18de01345ca8031063a09842c083d30f721f0c1d2862f0c7234e46728339218234ca1d2c04102060c6c026823d063a09842c0854b0a8e41b42928cef0a6e0ecc346431b9a160134020823d02060c742c0831b071a4994633906d1c460bcc0248d3906a60e943dc87c3244e14946778f230d190e96026826107c50c6e026831d04c2160418d82f300a20d4c1f0854a863701040818b9500620c742c0807986ca0c6c2598b0e8083010484d8c6e80832e54212800d00820c141d28091009a09842c08ce503f6014c582871b22362bec79386b7026a089c29687bb16ca023407986bd00f233ba1f4c6b719c90f8e2c083d287c31f0435c83d395f633921d2c35319f244ba18ec04d1a6e0e9418e800d009a0f4c1a982f3199209ac13b8dd3047e399a1e9c04d17ba00d4270804d0b021dfc38886b915f635f21d2c04d1cbe2f741b3824507490c76270804d07a6)) (q (ReplayFast.packedGroup 6 0x2212040c001110101e6000886e80ef000443c406b800222ba034c0011135016e0008882807b000445840258002009201dc4450b91000e3e88751072a00f426f830503fa37dc271850b000500ce1b08fc4805f0c143858358805b001c03d402788fa06d42284009820a00b2001c583005d00060048003172a00042fa804d01be009c69a860d19ca0984699805309fe0d9c61b400980062e5401880a88003000c69a8077009a339427f8b9500a607ec69b823b0076090c13085850b06009c2d88ad10002037c41889bd11c620cc28989ad001226bc153800d064226cc7f9843319fa34cc280836b1d2602dc3ee856f0e6e01ac03c8085228d00264d6883311c6000c5ca8ce500a607ec2d8804d1a6e2b4403b80df071a43ec0828cfd0a020024711856f18de01ac0a786c91d2612fc3ee8599087900260018b9519ca014c02680df001a045c5b2909301d203ac84d81071a2d0006377804d000634dc5ca803300ee1a6412380df004e08ec69a8ce500a6016c317854311ea0ad43e988f100120004472806903e2104c366837300a2358c36c90af09e631bc1108eaf15c9016e01988f1000634d403b869911ea23dc02d80088067020404f80031a6a01dc34c80330012104c219924913e500ce177803300b6282a04fc00319ca34d45ca82ef01be028401986eb029e027a050c04d000634dc03b85431a6a136c6728b950d32037c0048513029e447404fc05118dd02060138081004e16c403b869905be000c02682471a6e34d48d785830e8e1d0c39c80a10156021404f838d14d2280c4cc8105057649ec4fa40ab8006013469b823b00762e5467280531a6a13fc0fd84db048e037c25f86c9055248bc03580a98206426c2b740a1a35e1d2c3bb8307061221ac69181d7075e144c4348867067a218204fc003009a34dc03b823b007646bc3a3873919ca1d0c69a858309b62e5434c82df010a35dc38f87c30a99021609a85db087a166413f403b8a461494696808d19dd00a62c985970879000e01380290006426c07480eb198e09c41a680851c0100a6001909b01d203ac01d802916fe0d4c12183ff055a4104138826b1776051c2d285068077000c07580e9213600ec640827104d6356c6a980858b4a141c821403b80a6000c84d856f01be00ec03c806b04f21b4c3de87f7048640d201dc00306a60d941ff800c8007040c026807701be0214006809f00062f7473191230a220d9c72f8187071a0bd2001c03b0206037c27380a1000605ec17d8027014f196c16e40a1810a027c006838d06a607ca04fc03b010a333400681030dba013406f8029037a1c5c36886db00d60004002805301420e346b78173029e3202042c03b0206013406f84ed010a027c5ee8fc50e4a2d642fd8e3f199a0c54772838d1992053c2d786c31df1027e042849b0205021618a803b0206013413682ad072a3c54666832d1f2d00ee081803b062a02146d4809f21320ff48b4409f820600ec02680851b52006424d84d2810b00ec18a8103009a044401385b1010a0ab41d34085822200ec081804d0b62028c1a983a68077040c02680270486003411d803b037a1c5c36d84f30dba021402482ab1c460c44112838d05410216013800d02060134121823b007606f438b86db0dba037c6d4801909a6139c25d809f0a4e0d4c92b8397010a0ff46fc409f9ab60ff46404087892e0fc453d408581be31bc66480a7197d00de0fd8680805f14fc3424009848e01ec2878513010a00a416f823b01be013401385b1001234dc6728583005e00044ef88e50d921b3421f8e9111d623b46bb85d5132e08bc85d87e30fba06cc3c68ef5087a4a9c381822d0c66148414c85970c3d00be2d8802901be078415d90bb0bae01e428e802f006e348c1ce800c8013091c03d85130052142c28780df03f200d42fd877f0a4e1fa40f0870f0e3235f400490bb0ba61c3459185231a9602346b940858052037c6bc85271a6500ce11d824700f6037c4c488f519f615a40f091af1ea21d1c26d878300662f6492480270e9216c46bc8d3308f61bac29380ab11b60fda019c24700f623d48d7874b0eee1d1c3c486f3047626242b481e11ea2136c67d80df010a267409a879d155200cc0678f7d1eee279c4fc80d123c610fc4e688db06ca3b5c0578302810b091c03d88f5235e1d2c3bb823b131215a40f08f5109b633ec0f880df010a27340438f030206279c7be8fad06660e4c56f8574810f27344268425213602a446d9098810b09e4123807b11ea46bc3a18ef50e8e1bcc11d89890ad207847a884db109a0d4c21f802913f211a409b86771552030446d80a9124500a6014804d004e090c5ca823b0076426c2b78b7f173e2f6c27983250bea3fcc021c26b175900ee0818bdd01be00ec8bf870f0e2e1df436d84bb17a602345d285250892390c03a838d0526027c711817b20b20902014c2430052009c148904123ea0dcc8f04029801a00a402180271e2a0dca021c2b900ee090c47289ad03c21a6417b828d0e8e2e544e686f3177e2d62014c243010a009c0148087173e01345ee8bdb001a2e54021849b064a3f1408185f5071a3bac2e48fcb010602a408285f7047608845c28a4e810f003413c80df006e021c6bd805300d61b247488fe5095e037c2938d34810f00dc014827901be01e4672804d1afa126c081909b1902) (ReplayFast.packedGroup 6 0x177c1c6806e802300a41a9809d024e00440338cd9083a2b5a008c06700c20d4c04e8029024e01ac23c832b096e004400a8d25050629ca035c353013a049c022802908f2239c0d4810304fa026c468406780c20d4c04e804500ce11bc23c81270882104c15c88e7035201ac48988c901362fda035c8e704760bc43a3878902de234c46888d5254e0a34462406780c20d4c04e806700d60214473406b86a6018403580450572104c79b806708e604ea042c09b00df02ec0814061810a0d4c04e806100de02ec032812718d62e0c5ad8431039901be030806f00ca11e45ec843113d902161a9806680c30184209806f00ca0d4c04e8123008a0ae403389b91cda055a030c06106a6027402282d70c4e20b2030c441000e0d4c04e804508f202ec08182290bbe15f4131806080df10dc1a9809d02460564251406b923223ac033809d12d6104c02282b9023e128c3d086fd031212d404d8c4708e626da033c09d00310116014828d009a019c8db403d88f20ca2014c0290cb601140938ca3008a4592014c02900d6047401e8045024e1834662406b807a17042e18099016601bc08b8565005201142d8862f00d605f403c809f01be03dc16080cb01c6022c04281e309461a5c7a7879f0f023bd43b78edf0d9e0ec2045c0df008a05f4093865b08f211bc473808b00b618344b1406b8b82170c04c8117005201ac23c846f11ce024c163811f051e075a049c5c10b8601bc08b865b0052011446188cf11aa3edc7d78377118e1dc48f9814d0f2e08443d98f2102ba116c1e2860d1d5a234a035c03d0b82170c04c80b300de045c2b280450bea024c46b88d91186233c0f38697017a1c1455c80c500d5024e01e85c10b860264059806f022e196c1608093125e205c40c88fb121616cc498409383b20b04014811f0b82170c04c80b3007a0114093806f0aca195c2d8862f018e024c47e894709461e8c3cf87a50f063bd43b78e8707ee3b7c78c83b101ce0b8436786b719b5024e2e085c3013201bc46e8099007a15942fa88f1018e076434b8abb017a1c14035cf4f197a136c338403d882617042e1809900de045c2b2867b00520114147823b022a0b1c08f82c1026611e423781d70836079404980e1007a035403580e905ca058c1bb80cb029a10340978948812700a408f82c70b86170404c81170cf6196c04980ed029a076c51c41e5813219ec32d85c1008a268c0f28a3481db00a408f82c70b86170404c81170cf6196c0768093148e07960a681db881a195451441d7922201dc47380ed122d04ce08a82c1058e0114147823b0b82170c04c80b300de196c09981d7123504ce08a82c7051e105420980450b82170c04c865b005210b44d381eb0f6643142998d890266087a0ebc91900ee23e4409881512121a5c1714115808a006204cc643107d024e1608a2101da2872014c643107e0a3c2e085c300de02cc03d8985022e159402285f50c5e0aac0eb802912d627b47c5822b0dc24a4405e8abb1e7628dc7aa865909b6148c6b88f870a9900a60eb82ab051e17042e1806f130a00a405580c501261bfc0b1846f1479024e14780290156075c04d847913a500a615580450052049c0be865b194500a60eb82ab0b82170c059807b051e01bc4c28723022e15942d889e11ec21d0c77a8f1303fa165406281db0e961c0408a87770dce1d3434c8caf106e1ff47aa86591556149404c8093061207ec281872b0bb2186c12980290b39075e155828f0b82170c059807b022e011405b896912e2075c0f28f570d320bdc41b89750e961ddc23c8f550726274a155c28f008a0aac3af896885c71b9425342ab858e0aaa136c12704d90b860ec839885bf196c3aa42d3809a366a013c02725010afe1af83dc83f707ec26c42bb86a62832122c2450f150ad6700836517750ac600691bf23220f94274416d82da4a2a155c28f13650aa661e8d191c5610a46b442a79dce483a124c24913b90a862d08644853301040064287a36e3f4429b422d8c1a172409386c110ba1f82012cee31dee13242618fcb250208b4012417988fa02ea09ec54f02f204f213fc405055909b64898a1f194506ae1328c94801306a402680bb034e002445941a9835602ea013c0451f9500060008026827f000409f4025804a06a202cc00100b1098e0008262813b000404e426180021d82096c0250259054e00081528493000437b424780021d5a121c00112b903ee00080fa8483000438e423d80021f1a11dc0010af108b601283428457000423241a180020682114c001105d089600082b0839b00040e6421f804a102a10ac0011661080600083a083ff000430441f38002117a0f8c001224d078e0008600811f009404741e1800229420ebc00112ed06fe0128286837b009433f41b5800243920d9c025067d06c600083468337000489f4181804a2db20bec00115e105ce00084b082d700940b54147800242a209bc00110f504ce0128938824700048e24117804a1e3a083c025108502ee00080ba820b000412440ff800221fa07bc001110d03d6000889c81e7000445240f1800221c2075c001112503a600088a881c7000443b40e18002229a06fc00110f9035600088aa81a3000444440c980022262060c001116d02de000888e815f000445f40ab800222b2054c0011175028600088b8813f000443940858002)))) (q (q (q (ReplayFast.packedGroup 6 0x11448e4873080bb1ccc464402588ee0a24481401b80aa10ac34985bb0bea12843d187a50f063a1c1fb8315009a01747e5801b08ee11fc473802510ba0e240d38c44804b33147278025092d006e18a862f093e013403c8127198a3324228801b16a232fc467833b203101766658127034e11fc53d88e680ab10ac349849f0b7617d40bd811f03ba049c6658781062a172408f817b024e0f040268cc51992114400d835316fe32fc727830c807b17241a440119d021f9c314400f801e2e8c7cb8b8a801f003c5ac8d9705ce3522007ccdf19e217ac675400b91ce01a40a989c113ba08e417e89ae800f11e423e81270016001c01484f30cb62932003c00708fa049c237800f13a601746658cc50696330c637810d10c5003e003847d024e2b5c003800f00221a8475281c108fa049c2378f05009a015417c8c2d04da019c2068973058e00f2033c10d04dd015600380111e0a003c23e812708de0ae401e83a9021a1cb201ec23b015210640b78972801f001c23e812708de003c08681270e590046065847d000e11bc3508cd90fce24b4093800f868a049c1a5908d1985002e23e804d000e002c00780bb024e09f4008806706e60282008c3730021003e005800708fa049c13e89d28017001c23e8f05009a196c00d81791dca00644d782c70a11001e0058007009a003c00480b31dc9003e005847d024e032c003804d0176021c006400b88fa049c005846f001e04340e5872c801f1094081847d024e39e40c3803d0196001c026809b09e647bc15782a5015e003c5578b7e801f0c1c02a800f1f42031c38783c7012a3b22057c307230639645eb8e5b0b6a031a04dc425020611f40938e79030e00f40658007009a1d7404d91ef055e0a9460284eb060e015400783931f42031c38787170e223b2435a86d10d7202541e382be81371d74009804d001611bc212810308fa049c0038fcb0f8a0e242d2906d0cb6326201ec0cb000e0d4c18b800d007a0cac0c384c5002a0aec23783da80cf00b40938067015e05f42898cc680cf00b4081809b11a2019c4bc40a9815e02dc05580ff0b5602a2065c17908fa0904081400b800e013423e8445001602ec008c28f024e0284008817d092d02860938403092d002e23e812708de1104222800b030e0f5415d84031985018e5fc85af0019001e255847d0032239c09380070cb6091408489ae800f001c222847d00ba11bc209804d08fa049c66589d30032018c6cd82fb0a1216ec1608a2680c7239c4e9847d003226bc0318c2d0572322c0aa869901bd001e23e8127003204dc02e88e708de274c0508441000e42640c38378800f00640168a5914ae1a442dd8163090e001c1448a188143274c00c80cb213200b452b8a55014200ac3ed8805021a26bc51281c902ed032e005818707aa479c050c9d303ea295c95a8a5480c7274c4738019023626bc4d18c8b01be028451580628107158c659401f809a032c16a86a308ee006c23f82f90cbe2244460801f0026020c42e8c9a81972a24099804d08fe11dc1e48e1307060e1426184cf1a3a0562061c46120fe407c26780c280db03945bf405d88f207d2018c0310ced00ae08e841b0d29006e05980291f9604841cb8473071a01b407d80bf02ca0cd400d834f080a00ac065401b8c9e190c059847300523f2c07d80bf00360e5c1c6806d00ba111c492870880370e2c00d85ee82cb0ed47d58bc0817f02cc1cb837301f600a40368165017e34ac19a41658cb602cc23980fb072e11fc1cf806d0c86195c1b9802902ca2a1c875416580523f2c0b2857d076e08da0b2c38b08ce008c3f88161a1d222ca07dc0b3072e0e34036802906da11441b68af9019740244b740b3819611dc05d80b2805709fc01540b3819600a423b846100da16c40b083350ba2040c0168241049202cc07d86910f4610ac3ef85fe82c3159401680190872040c0e681e3049203ec08f8691086a3cec3c0849b024e345a065c0291f960c9c32d85f707123c8401190e910ba22ca036c47902f2032a003c00700d9057e00384c682a7001c0a9415d800e2d820acc0070485055e00386fa82a3001c11e414d800e08a209dc0071a3504ce00382008263001c0f04123800e0b2a05fc007017d045e0038740822b001c54b40f7800e03da082c007121903b6003893e81d3001c46c40e7800e2512070c0071235037e0038a7881ab001c4a540cb88fa195c327846f08f200a406a822d1f960e2486d8013019645948108497048903567828ea50386032e00383270402384c10a40c783f213f426d8fa102a241cc38740c1818a077c26e407b8ebe00644de82c1059a26a46cd8a0a80bf001c03d89d9130601a441c805f11cd02ce003801900f61fb407d409f86ce13fc029857b0a3101060068cab008102661c78e4c812709946ea407f904e01fc6ba408b9836307c1c78c1880df0ae40374085966a2eea03ac5bb04ce3752037c04515ed01b64d7801900f603044b680638d323dfa02fc569018a0b940f39133054e435455c816d0f3e1eac02f80631dea3c4c2ca852500ea01bc0b2806d108901be24c84931aee04c4390406d818a01b2018c053006101b60b0815f0e5500c62928075006201b495486c90d9a1df425f82c504aa07da035c0070209019e28986910876019c3ea87e52432249a033c6e90df21edc0dc8fe280c3) (ReplayFast.packedGroup 6 0x4f405d80c504ee02f46b640c5810602ec63f813d017b014c3b98227029902ee5bd82771799018e77285bf00c502de0e5802915fd00fe65a8e311ad600fc192408b83fe02da03fc07f011502de12c802c815302a465140b3816609c454140b38356328a054c26b1a9d00c607a89b31322278200bc0a906a600540788017005a0a3c4788809101a23d42b48a650e0a03142b48f49157602f43cf84db0a163bd439e80311e2502a600b801511ce0a3c0038f0508da11ec21f88eb05ca00b447b88ef11ea006447686910e29005646e801500d60a3c00389850b9204747828001053a332c2dd8a12802b01ac1478987002a28444c4806b002b005488a828912f9005600a8984813709bc768804080f300b4471807901e1023e0478dbe80f34134474405f805a26b494d88e480b300e4035405589d60812000c12700aa11ec666812700aa11fc8608055024e11fc0af8055024e217484d804d000246dc297810105060eac1b680af033a064423a853105020b0c0ea405580aa0c5471180d680ab0154093909b009a0004088805f000e016421f84450c9a11c453d89dd13aa1fd44e9405f80aa000401684130222017c221807913da27d4015828f137101e601684a50d2e441442c8169051626d202fc41300f23bfc11c805e80f3013484d8ee5024e426c0268001045a007c04d400b805a066c90b8f0b2296157409c89b88003002c30780a3051e0a3400081310c5233348db4001809a049c000907710ba002c303860f01460a3c1468079031e02a4057c2850b5901e60168413022204bc0e381c1100e110490b914b0d1601e2054c18f236d002e22880070b92013484d812708f647dc04d800a814300b40ff82bc80bf20f402f4097879a05c203bc41106ce2dfc1388b9480a331c4680403b9cce2e6c5c340398072001c222847b007900e604b8007088a10fc11c852900aa0134016803b062a0dac7fe80770a86014401c403b812e001c222843f047214a4026803b0137193453d4097800e430203bc02d01e626fc10d89e88077001c01d809b08f6111411c843f000e104c04b809b084a10fc0a381f108e201da04dc445000e00f204cc00705b9025e4f889eb136627cc80280f4812b001c17d8291050206a45bc82dd029a095c05a80d31129021e1358bae81030cbc907407985d644144dc405d80ba235a03bc3d7053101d602a811d13a501a612f8be680cf0d941b38cb080c3062c57383671595016e0128aa080b3001c01d4055802e239a020c91d18e20d02012c2fb051e00942e48286805f091c7ea402585a608e416881d305121ecc7e58f82802f00b40788061004a03c4478800711ee005c47a828f11c60f7c1648560802f00944788007009a23dc2a1802f008208e423888dd051223bc2b4884711be185c3e780168083001c47b88e30592380a017c02511e2001c47b85430b7200bc10c88e2805f0ae401288f1000e23dc2a1868b04720b3c46e88e10c76211a012c0250dde238a012c23901e22024406802503ce1a5c46e8569182223dc03582d508ee23bc36282e311c1009603080f0803705f43a94015803600542fa84b90319006e21586930036405c00a85bb010200940f48076804b005404080f7003609e403485f5093e112c026842b0d2616ec4cb87e30f1a324c02d80250b92034473a854308ea239a00dc0150b761e8c3ef802f00361234040402f802a16ec24680ec803700542158733051224542ea818c802b0154215849f0b7617d4017801500f203a490787a30f3e1f7c3b786f5118a17c40a290131d5a0ccc22886592392233a00ac02f00ce006c088849f0bea021c00a927b0bea127c00d811100ce00bc04380150856010456483bd1165010600d8111085616ec6ea807504d605cc37684a50f461f7c37a88ff05aa342a00ac24700b2097412d85e9002a008c42980410301021e033802f0036044424f804d085617d47ea8247094a366c02c818d0bae23fa017c06700d200bc3308fd4805f019c03483c3003610ac2dd87fb005e021c04a84a5044902562fa8733241e1e8c3ef86f5236623fc2e881451ea5021e21584a501c100be23b808703ce00bc073810522d63f0c394408788561a4c071805b02ce187422e87950f3e1282017c42b0d2616ec0f385fd241e025c287850b0f461e7c3d287830fbe1e543e786f52366009433186670ba6117422c858707e645ac0db8523102200bc7f440698036015421585bb00f203a490787330f46244c3ef86f505122312033c055003217d42dd842b0b9201a407880670f46021c086878307860fcc23a804d11ce399c2308098810f16ec21580f100ce1e8c3ef86f511be1eac3a681e70bea172400d81110d2601d466882f70512247a034c5f50b92006c088842b0d26127c2dd805911be1bd43f187a70941019e21581e7241e43e406a4059a0263ab4020c45106d6010200dc42b0b76006c02c81f30e521e8c3cf87ab0f061f7c3b7874d07ea1bd41e1806900ce0344950807680cf127c2fa8067254223fc07085f1028a404c756833308a219648e4891080cf0354033890680d317d400d842b093e112c2dd85c91cc1016607885bb0856079c39487a30fbe1bd446f85bb0856079c39487a30f060fd41e185f500361724665885d024e127c7308451089617c40a290131286472411c805880cf3ab42f881452026)) (q (ReplayFast.packedGroup 6 0x9bc70081c50002426c4d282091bae10a400985f90ec6083c6f840139bae00d470084eb000a015421482db0e1e17e421384330ef637548158e088023006c0028011002600047008085038a0ba44d2401b800a09cc0494013999a004657680058022109400d801305f6001400dc5a500360042010c4f30045006e6e480290f89001600280138b6e0042002c011025601ac113804d09d600140108353002609e400d8901007209dc739856d1b0900e65fe8c87032a440a00dc06b044e001401c8e79009a01543878e91003500e60358227000a008413b8e79009a01543878e91007217e401d403997061434642401386a639e4026808300aa1c3c38b877d0da2004c01f827717fa336c7ba8c90802739e402680550e1e3a44009801b80ba006a010c0051cf201ac113804d00aa1c3c7488021051a022c003864d085e006c73940219cf2013403580550e1e3a4400282270106015c83c801300b9006e6c1850d17d1004e38886b90e1e3a443be804d04ee00840098f7514a62dba002ce7900d6089c02680110826017c13c828d000a00e41b5802d00aa1c3c7488cfb20f2006c285827704163202002c05f051a09e42098e79009a028402a80070e1e42943268e91000a006a02fc4131cf201ac11382b9002201342758ed100be0d4c88b836b00aa3b6c83c870f0e220a944128e910d7233b428c85bb1afd017e83c806b00d239e402680550e1e1df404181330826089c15c805f00c626b405e813b045e10a47ba8d4c80c7332c09982b900f204740318d2680bf01ac209827700fa017a041c29f053501f620983790522074411980db063206845bf4069805a104c4c6898f01d606ec3d8899d132615f40e8405d852a35fa01fcccb1ce624044368d8480770d4c73c827720f20c94640401d8fce01f400e81ec804309dc01d8c890b96335a009cc7b191e0ba400940058022061c1c6836b1cf2015438b86db0e1e3a442098ccb008205ec01f8005014a008462e404191b605740be89130376100a01fce7900aa1c5c36d870f1d22399473c80210902411c6a6402196de35dc610401ba02a35fa009cba704ee2dd2008c01b007e004c11c8ed1002201048a2801d1d0216940268be305220114820860b0c0a49c4862820d02660d44010836f23fa031a020c04d0136000484d81850b4e38d40c1827306ba126c05840118036004c11c803f0522011402080011d020044353805d06a62d643c9827301610176026800b010601a41014041807e004c11c801b05220114768805d0b4a410430586052122103410683730106036c010403d8462022200dc091051a013400982390036000484d8127027e0dcc5f18855040a1c3c7488013044e022c217800708e202bc729810d1cde316c1b4849a803702441468013047200fc01e801b06e6022a00dc03f00260a34048803d005a08e4209845106a60104860824722ca006400d8261018a0b1c9118fc511c6177c06e404181220a3401f803d1956010201ec0070b9200f40208471021902460098239051a01345f18013044e00fc048835316b21e4c1398271018a000484d80b110aa08143878e91015e10e4003896515ed02be6b481131c55024601f808b000e020c0488a5b04e62bdc4b283688123001c01f80010b920172041cb5923fa1e4a034ca5b06d218e40344063866600b4099803080bf263c02f813511c901760418b5905d9008e7f980451e2d004e026803f0046018c02e809102023c8c81f8283002602ec7688e810306061471a8273093602c418080af024d02460318023007e02442d280bb212201ac17f828f1f9617242bf82de818f328c949811f023a37ac3d78e06812331c46544063809a2f8c00a824b03f20174031809104e602ec7688e81213621541028b590e1e31047148e33179a35b474883251aee0b6c293805301f20302058ce2f1c662f341748d6c8123018c02e8023009a00fc700806b0512426c74086f117762d646f88d590bf219e2031c05d0046005401f824b017601ac17f828f00c609c46388621209600940d6837316b227344c78019019223945fa817f0181018e768803f1776328c0488621209600940d6806281232b6c0a78ce280bb0ab4011c03f012202c430690c11f9602ec8a282df0046088200dcca30036047c08e805d02b9018e00c811900c5031663f8cb305ce2dea05dc28900d502c6000804d17c631c40588bbb194609dc6b0805301732d6408e81a48123000401f8124810731c415a80b080c7005c472403f999a018c32d85c900c60bec05c80bb0b4a196c33e82b90bea0a34305914520963b4477e90c5003a0a4c1b9895706aa00b44e78083007e024409980bc81072d6494c8fc4807f04f45f182050e1e1df41aa8083055200fc8228d911b2a2e8c1ad8d9681773c5403140b98cb64292041cc3f16c60b9c60c406380c6020c04882b905f602e409982ad06e602f2041c06303520e3404882b905f602e409980bb017a3f1404140bd805a03244e18837135902ee03182fb017201ac0d4838d009a3c0409e835306ae036c10284010e2e1d6483c909905620c7c00640638176013405e8b5900c63f1205dc0bd009a02ec0348b5506d20e5413b80c506ca0d8c66a40c581b23e5a05dc35701760d9483c40bb9dc23e5c6ec8b8081070d4c17d80bb018a0b9c04140c59ada09dc63f40bd8106) (ReplayFast.packedGroup 6 0xa3c01d40138046009c7d88b17037a3a14008c28f12c9003e17d82ff0d62003483b8049160626941478f0508710036550810b04de0a2412d400380120044001860d2182091c0094003800a0044001842500020db41998019001a110c39683d9123a00b403580310afa1db2006c005084a0db41998001236a32ac48e80310059000e0028011000200241a9802518ce0db4199805d00ea11ec23f83ab2182057c27a8003088600346d981b30b521cb2006c1ff01860a6400d4003800a0004633835300ba01d423f90c108f6104c14891b5195609e462a891d00663fbc007800d002a040c5688003150100960028011000239e4209800906a60dac01a847f2182285c23d8025088600142fa8ce5172a34dc69a872d1a4634e427f8aad07b2033c3da918323de3a440a4802d13da0204676402586a60a4413c8024806b004400480372182002400880370002104c01a8443088a001469b872d0a6e0f6415c91ef1c1e055a01bc005000e007c70c814a806b0a4413c801106d60d4c00c802588960fe40028ce50a3a348a00cc0590023002400c802506e601ac05a80ad08f6069c190839b077e004423f80370c16181401c8f17054208d42f04011800a1fcc0d38291020e00440cf8193009e2e847f9855e804b00640238372803700b44f68f110dde00fc3cf401986e6002400c847b06460c8400d847f06e200d43b18f2320ee04a407e8fcf004a49c4305860506a21c1c4a14025800a0c8c83b816b08fe11ec7e08ccd004900d61b88019001211ec00d847f06420c8c01b9281016e182c2e68803072e00e401a81170466023a01cc0051e2e342c14b84bd10b500d60cb81a3009e0e0403540259a162694159885a8037006c3b1803480330014004801900921d8c7918e23025203f40128035199a342c02289a50286216a01ac0050522012c6994025a24a470c3368f528033001400c801b0bea34cc6378ce5172a34dc69a84db013d006e00282910abe00d46994019800a001c89285c90abd00460d388b3050e091c0df4009800a004420980010032109400d80250b624304004838d22ca2dc4630805518ed009617d800104de0a240da802504b5006e0028019002210945f1800108260d4c00d80530b624304003803916e2318463b8c7518d200241c6854880a7000429b401b800a06a41c6916516e2318463a84ef18d10066002805305f60044000841300ae006c2d8801922ca113c3348b7118ee2fbc3b28c688037014c02b801100020bec00d405780a60bec008800100ae0bec00088b280a70044000835300a6459402ec00517c62dc46308c7718ea2fbc63483cb06b1015663a854918d1014e008800100a6015402bc23f0a6d015600880011166014e00280110002104c04c804398de00e60ba817d02ba1ccc4894011807208e400b82fb00860dcc002828f1a1648fc0108adb040e004403d404380720bec09388b28073049c01c8372807f1dbc0558659146d00e60028037016e16c411d80391a1601bc3af8af70522001c7568141244500e60538037800a157a01ac0b70095006e002912f18ce006a019c0051a6d006e0028d0b18de09d47f74015800a34d2008c0051a76053c39d4005800a0134008801b04720bec1478015177601b41328001213600ec0194015809a001401c801509ae3804000909b00ad00560268be3051e00fc029800121362f8c2d8801500f200d47e2807f085e02fc2e44035800a35441328d58802b00d410287170db61c3c748877d002a001402182db064a149c6bb805504ca093c1268251185637bc01b90451bca02346c540559b563094060821300e605fc05240538b620014059805f0087014c05c820e80730a3c01c803b9c46132c2e44039800a326200dc011003600e401d8043213601b2021c0050086426c26b4043807e426c031403f800a0d4c1b2803f014602ca01dc0392136010c01c909b007600141a6403b807201ac11381a9071a006c84d803b1f8a006c01c909b00d6089c01d800505ce3d6a01dc13d000a0d940e78f5a8073006c0268005007200ec5dd806d04ca0004019cbab056e2ebc0198bb080770134002803b00020154700805784ca30a46dd8ddb1bbe0d8c24d40558076000401f807d009a00141738055042e30541328c170936357a02ac0050f2609946a8403f800a296c1b2836704ca36e201dc0050166327402f836505cd00e600d8011199a0134002803900ae015401d849b00b900ee02a803f1e2a0d8401d4055800a043a01ccf150072015442a804d17c6001410287170da2019c02982e919a6476c268821680cf215410287170eb200147ad82171e120eea02ac00506c60d9c8ed4039800a402c033805480370044002801b007201a4042808315090216008801b007201a45c9835300fa020e7118b931ff6049c360885d01fa11ec0968e8480fb001403c82e7054501e60028d5d04ca3552034c005052e3274036836700c70b9c02fc00500be09c413d405f800a02a201ccccd0072010a02ecb5b04d62d7a02bc005035d00e601c801b00aa00141a682e9000a354c1358c8080ab001480582e7223d00e60088353172600e4021c00500862dfa01fc00502b500ee0028087170500e60088353172600141a6835306ce00140088b931592006e00880050c1a4304009c0070e5d0046026800515e6006c00882fb010a))) (q (q (ReplayFast.packedGroup 4 0x27489280188037217483b924f00921d8c69284c103020d3a00ac00d0006003c04e801500333bbc0054015800600b40078015088223944d689c50056271a00ac00d224a003e001808b052209e40068003000e07bc00a806b05b20a4c0cc88230c9a00f404a800e802b001400385c9085e193469f400d800a003400a806f1a150056006800306f600540038451000a005c10e8013016e17746994015800600341bd8015002f00146858001043a2e4c91f826913620d9c59a4015800a0dec685897b002a43040d8820700a201942898122802b0014685821d002613cc04b81c7037d004e0028d0b040e01441b38ada801b049c0028003001a005404c80130826010a009c2dd0d3a00a40094015800a000c16e800708a240240208c7280270014066801d00c1003e0028d43173a35146748c1319e635dc29287271c8500360028003080631ba004c5c900e1000e002800f0002000c17f82fb0012003421280130c1a4304013862f000e00bc1238cf704720a2400f8223002e194408e87688027000418082ff05f609bc11c828900b605444a9881d07720db2006c00f0002000c17f82fb00122a8408581610019003e004800305f6003c0098373034e13cc01188b28027003c00182fb050d003e1b9800500060bec00483011a16003c05b84f30026) (ReplayFast.packedGroup 3 0xa3c00180010012002c002800312ca11ec52f81151a890026000828f0002000c004800b85122722004c00100060a3c093800708060022000c00300160034000800f08a2183429b400f8002001c8608536801b0014007800b001a000c10e80cd002a0274892801b002613cc01c4015801e002c0068003002a022a00ed009002614bc4d24019800a087418a8d0b05e601dc69a4015800a087400385c9002611ec8fb400f80060034007809d0032003c892800c801f0014001800f201234ca007c005000e172452f842f1a7d002e0028015225e003c00e8413002a0034001809d0016001423d81870ae900760068003001e)) (q (ReplayFast.packedGroup 2 0x1140778018800b000414780070012000418082fb000617240058053000a007410e400b8022014c8e140078012000417d80030016001c0228017001a11440028017043a00848048296801b011400384510025002e000828f0b92000c004800105f6005c29b40098006000417d8009000e011400540098002) (ReplayFast.packedGroup 0 0x26800300020bec0048007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25789 : (runProg 6 (evenMask 217) (s25789,get4 s25789 0) p25789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h76 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5412 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2217,(R (R Z6901 u82 82) u83 83),Z2217,Z2217⟩,⟨(R Z3096 u28 28),(R (R (R Z7715 u40 40) u104 104) u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4745 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1370 92),(R Z5848 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u110 (R Z2395 u106 106) 110),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),(R Z4985 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z6408,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2609 49),(R Z7222 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3456⟩,⟨⟨Z688,(R (R Z5316 u22 22) u86 86),Z688,Z688⟩,⟨Z1900,(R Z6742 u68 68),Z1900,Z1900⟩,⟨Z2859,(R Z7387 u83 83),Z2859,Z2859⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4127 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z5658,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2249,(R Z6931 u83 83),Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4796 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1479,(R Z6012 u68 68),Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u46 46),Z7118,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,(R u127 Z3293 127)⟩,⟨⟨Z481,(R (R Z5014 u76 76) u106 106),Z481,Z481⟩,⟨Z1750,(R (R Z6543 u40 40) u104 104),Z1750,Z1750⟩,⟨(R u49 Z2705 49),(R Z7257 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3505⟩,⟨⟨(R u110 Z712 110),(R (R Z5353 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1960,(R Z6782 u68 68),Z1960,Z1960⟩,⟨(R u113 Z2943 113),(R (R Z7469 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1217 88),(R Z5735 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2274,Z7000,Z2274,Z2274⟩,⟨Z3208,(R (R Z7781 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z300,(R (R (R Z4905 u22 22) u76 76) u86 86),Z300,Z300⟩,⟨(R u26 Z1506 26),Z6128,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z7147,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u79 Z555 79),(R Z5045 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1798,Z1798⟩,⟨Z2756,(R (R Z7290 u82 82) u116 116),Z2756,Z2756⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R (R Z5373 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u104 104),(R Z6839 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,(R (R Z7598 u40 40) u104 104),Z2992,Z2992⟩,Z3811⟩⟩,⟨⟨⟨Z148,Z4575,Z148,Z148⟩,⟨(R Z1286 u90 90),(R Z5773 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2326 110),(R (R Z7037 u82 82) u83 83),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3233 63),(R (R Z7826 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z354,(R (R (R Z4940 u22 22) u76 76) u86 86),Z354,Z354⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z7177 u82 82) u83 83),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3393⟩,⟨⟨(R u15 Z621 15),(R (R Z5084 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1832,(R Z6720 u68 68),Z1832,Z1832⟩,⟨(R Z2804 u86 86),(R Z7352 u83 83),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3645⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2139,(R Z6869 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3045 127),(R Z7631 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R (R Z5416 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2229,(R Z6907 u82 82),Z2229,Z2229⟩,⟨Z3109,Z7722,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z237 65),(R Z4750 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5890 u83 83),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u110 (R Z2399 u106 106) 110),(R Z7066 u83 83),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z449 65),(R Z4991 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6423 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7239 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3464⟩,⟨⟨(R Z696 u46 46),(R (R Z5325 u22 22) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1922,(R Z6747 u68 68),Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7416 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z5692 u106 106),Z1141,Z1141⟩,⟨Z2253,(R Z6968 u116 116),Z2253,Z2253⟩,⟨(R u127 Z3163 127),Z7758,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z275,Z4838,Z275,Z275⟩,⟨Z1490,(R Z6040 u83 83),Z1490,Z1490⟩,⟨(R Z2479 u40 40),Z7127,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5021 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1759 u106 106),Z6564,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2727 113),(R Z7263 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3521⟩,⟨⟨(R u110 Z716 110),(R (R Z5361 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u110 Z1970 110),(R Z6807 u68 68),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u113 Z2953 113),(R Z7487 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4299 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5739,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7016 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3212,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z317 15),(R Z4910 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1513 26),Z6168,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩,⟨⟨Z567,(R Z5052 u76 76),Z567,Z567⟩,⟨Z1812,(R (R Z6647 u40 40) u104 104),Z1812,Z1812⟩,⟨(R Z2776 u22 22),(R Z7297 u83 83),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3617⟩,⟨⟨(R u79 Z748 79),(R (R Z5378 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2104,(R Z6843 u68 68),Z2104,Z2104⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7609 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3826⟩⟩,⟨⟨⟨Z163,Z4679,Z163,Z163⟩,⟨(R u26 Z1295 26),Z5784,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2338,(R Z7043 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7835,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6256 u83 83),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z7187 u82 82) u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3399⟩,⟨⟨(R u79 Z645 79),(R Z5141 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1839 u40 40),(R Z6726 u68 68),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7357 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3661⟩,⟨⟨(R u15 Z768 15),(R (R Z5396 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2146,(R Z6877 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z7691,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4073 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5504,Z1023,Z1023⟩,⟨Z2241,(R Z6915 u82 82),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R Z7731 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R u92 (R (R Z1443 u76 76) u90 90) 92),(R (R Z5968 u68 68) u83 83),(R u92 (R (R Z1443 u76 76) u90 90) 92),(R u92 (R (R Z1443 u76 76) u90 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7079 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z459,(R Z5004 u76 76),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,(R Z7247 u82 82),Z2659,Z2659⟩,Z3489⟩,⟨⟨(R u110 Z704 110),(R (R Z5343 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1931,(R (R Z6754 u68 68) u82 82),Z1931,Z1931⟩,⟨(R u49 Z2920 49),Z7444,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4270 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),(R Z5710 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2257,Z6987,Z2257,Z2257⟩,⟨Z3184,(R Z7766 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z286,Z4854,Z286,Z286⟩,⟨Z1495,(R (R Z6074 u40 40) u104 104),Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z7132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3316⟩,⟨⟨(R u15 Z513 15),(R Z5033 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1763 u106 106),(R (R Z6604 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2738 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3540⟩,⟨⟨(R u15 Z727 15),(R (R Z5365 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),(R (R Z6815 u68 68) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z7585 u116 116),Z2965,Z2965⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4310 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1239 26),Z5750,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7021 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u110 Z3217 110),Z7811,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4914 u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1530,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1530,Z1530⟩,⟨(R u113 Z2536 113),Z7161,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3357⟩,⟨⟨Z583,(R (R Z5076 u22 22) u86 86),Z583,Z583⟩,⟨Z1817,(R (R Z6652 u40 40) u104 104),Z1817,Z1817⟩,⟨Z2781,(R Z7322 u83 83),Z2781,Z2781⟩,Z3632⟩,⟨⟨(R u79 Z752 79),(R (R Z5382 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2109,(R Z6851 u68 68),Z2109,Z2109⟩,⟨Z3018,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3018,Z3018⟩,Z3830⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1305 26),(R Z5800 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2378 110),(R Z7047 u82 82),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3251 127),(R Z7846 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z6268 u40 40) u83 83) u104 104),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2573 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3432⟩,⟨⟨(R u79 Z656 79),(R Z5165 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z6731 u68 68) u82 82),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2840 127),(R Z7369 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3682⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2156,(R Z6885 u83 83),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7696,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4091 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),Z5608,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2245,(R Z6922 u83 83),Z2245,Z2245⟩,⟨(R u63 Z3128 63),Z7747,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z258,(R (R Z4789 u22 22) u86 86),Z258,Z258⟩,⟨Z1456,(R Z6000 u68 68),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7100 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u26 Z471 26),(R Z5008 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1734,Z6516,Z1734,Z1734⟩,⟨(R Z2671 u20 20),(R Z7252 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3496⟩,⟨⟨Z708,(R (R Z5348 u22 22) u86 86),Z708,Z708⟩,⟨Z1956,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1956,Z1956⟩,⟨(R u49 Z2930 49),(R (R Z7454 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4277 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5726,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2261,(R (R Z6994 u40 40) u104 104),Z2261,Z2261⟩,⟨Z3195,(R (R Z7776 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z296 u86 86),Z4874,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1500,(R Z6092 u116 116),Z1500,Z1500⟩,⟨(R u49 Z2517 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3320⟩,⟨⟨(R u15 Z524 15),(R (R Z5040 u76 76) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1788,Z6628,Z1788,Z1788⟩,⟨(R u113 Z2745 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R (R Z5369 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2022,(R Z6830 u68 68),Z2022,Z2022⟩,⟨(R u26 Z2978 26),Z7592,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4538,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1280,Z5759,Z1280,Z1280⟩,⟨(R Z2316 u46 46),Z7029,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3221,(R (R Z7821 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z344 79),(R Z4918 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6211 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2541,Z7166,Z2541,Z2541⟩,Z3375⟩,⟨⟨(R Z590 u28 28),(R (R Z5080 u22 22) u86 86),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1822,Z6688,Z1822,Z1822⟩,⟨Z2793,(R Z7343 u83 83),Z2793,Z2793⟩,Z3639⟩,⟨⟨(R u15 Z760 15),(R (R Z5386 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2133 u106 106),(R (R (R Z6864 u40 40) u68 68) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R Z7620 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4740 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,Z5814,Z1341,Z1341⟩,⟨(R u110 Z2388 110),(R Z7052 u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z424 1),(R Z4955 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6292 u83 83),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2595 49),(R Z7218 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3439⟩,⟨⟨(R u79 Z660 79),(R Z5176 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1892,(R Z6737 u68 68),Z1892,Z1892⟩,⟨(R u127 Z2849 127),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,⟨Z3085,(R (R Z7705 u40 40) u104 104),Z3085,Z3085⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5413 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2218,(R Z6902 u82 82),Z2218,Z2218⟩,⟨Z3100,(R (R Z7716 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z227 65),(R Z4746 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1371 92),(R Z5849 u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u110 (R Z2396 u106 106) 110),(R Z7062 u83 83),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z441 65),(R Z4986 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1652 88),Z6412,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2610 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨(R Z693 u46 46),(R (R Z5318 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1918,(R Z6743 u68 68),Z1918,Z1918⟩,⟨Z2860,(R Z7391 u83 83),Z2860,Z2860⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z5659,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2250,Z6960,Z2250,Z2250⟩,⟨(R u127 Z3152 127),Z7754,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4797 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1480,(R Z6024 u68 68),Z1480,Z1480⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z7121 u40 40) u104 104),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5015 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1751,(R (R Z6544 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u49 Z2706 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3506⟩,⟨⟨(R u110 Z713 110),(R (R Z5354 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u110 Z1967 110),(R Z6783 u68 68),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u113 Z2946 113),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4290 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5736 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2276,(R (R Z7002 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u110 Z3209 110),(R Z7788 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4906 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1507 26),(R (R Z6142 u40 40) u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨(R u79 Z556 79),(R Z5047 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1799,Z1799⟩,⟨Z2767,(R (R Z7291 u82 82) u116 116),Z2767,Z2767⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R (R Z5374 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,(R Z6840 u68 68),Z2083,Z2083⟩,⟨Z3002,Z7604,Z3002,Z3002⟩,Z3813⟩⟩,⟨⟨⟨Z152,(R Z4593 u106 106),Z152,Z152⟩,⟨Z1287,Z5775,Z1287,Z1287⟩,⟨(R u110 Z2327 110),(R Z7038 u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3237 63),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z364,(R (R (R Z4941 u22 22) u76 76) u86 86),Z364,Z364⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6236 u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z7179 u82 82) u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3394⟩,⟨⟨(R u15 Z622 15),(R (R Z5085 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1833,(R Z6721 u68 68),Z1833,Z1833⟩,⟨(R Z2805 u86 86),(R Z7354 u83 83),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3649⟩,⟨⟨(R u15 Z765 15),(R (R Z5393 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2140,(R Z6873 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z7688,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z939 u20 20),(R (R Z5417 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2236,(R Z6909 u82 82),Z2236,Z2236⟩,⟨(R u92 Z3110 92),(R Z7724 u116 116),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4752 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1427 92),(R Z5956 u68 68),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u110 (R Z2400 u106 106) 110),(R Z7067 u83 83),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),(R Z4994 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2652,Z2652⟩,Z3465⟩,⟨⟨(R Z697 u46 46),(R (R Z5326 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1923,(R (R Z6749 u68 68) u82 82),Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z7434,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4254 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,Z5700,Z1142,Z1142⟩,⟨Z2254,Z6982,Z2254,Z2254⟩,⟨(R u127 Z3165 127),(R Z7760 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z277,Z4851,Z277,Z277⟩,⟨Z1491,Z6052,Z1491,Z1491⟩,⟨(R u110 Z2493 110),Z7128,(R u110 Z2493 110),(R u110 Z2493 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5022 u76 76) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1760 u106 106),Z6568,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2731 113),(R Z7264 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3524⟩,⟨⟨(R u110 Z717 110),(R (R Z5362 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1973 u104 104),(R Z6808 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2955 113),Z7578,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4302 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7017 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u110 Z3213 110),(R (R Z7801 u40 40) u104 104),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4911 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,(R (R Z6172 u82 82) u83 83),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨Z569,(R Z5055 u76 76),Z569,Z569⟩,⟨Z1813,(R (R Z6648 u40 40) u104 104),Z1813,Z1813⟩,⟨(R Z2777 u22 22),(R (R (R Z7300 u40 40) u83 83) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),(R (R Z5379 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2105,(R Z6846 u68 68),Z2105,Z2105⟩,⟨(R (R Z3015 u90 90) u106 106),Z7611,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3827⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4715,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1296 26),Z5788,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,(R Z7044 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7836,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6260 u83 83),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7192 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3417⟩,⟨⟨(R u79 Z646 79),Z5144,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1846,(R (R Z6728 u68 68) u116 116),Z1846,Z1846⟩,⟨(R u63 Z2826 63),(R Z7360 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3665⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2150,(R (R Z6881 u68 68) u116 116),Z2150,Z2150⟩,⟨(R u127 Z3057 127),Z7692,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4077 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5508,Z1038,Z1038⟩,⟨Z2242,(R Z6916 u82 82),Z2242,Z2242⟩,⟨Z3124,(R (R Z7734 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z249,(R (R Z4786 u22 22) u86 86),Z249,Z249⟩,⟨Z1447,(R Z5980 u68 68),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7096,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u26 Z462 26),(R (R Z5005 u76 76) u106 106),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6506 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z7249 u82 82),Z2664,Z2664⟩,Z3491⟩,⟨⟨Z705,(R (R Z5344 u22 22) u86 86),Z705,Z705⟩,⟨Z1934,(R (R Z6755 u68 68) u82 82),Z1934,Z1934⟩,⟨(R u49 Z2926 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4271 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1159 88),(R Z5718 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2258,(R Z6989 u116 116),Z2258,Z2258⟩,⟨Z3186,(R Z7767 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z288,Z4855,Z288,Z288⟩,⟨Z1496,(R (R Z6075 u40 40) u104 104),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z7134 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R u15 Z517 15),(R Z5035 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,Z6608,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3542⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),(R Z6816 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,Z7586,Z2966,Z2966⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4470,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1242 26),(R Z5754 u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2295,Z7022,Z2295,Z2295⟩,⟨Z3218,Z7817,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z340 79),(R Z4915 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1536,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z7162,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3359⟩,⟨⟨Z587,(R (R Z5077 u22 22) u86 86),Z587,Z587⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,⟨Z2782,(R (R (R Z7325 u40 40) u83 83) u104 104),Z2782,Z2782⟩,Z3633⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2125,Z2125⟩,⟨(R u63 Z3019 63),(R (R Z7616 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4736 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1306 26),(R Z5801 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u110 Z2382 110),(R Z7048 u82 82),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3252 127),(R Z7847 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z6272 u83 83),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2575 113),(R Z7201 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3434⟩,⟨⟨(R u79 Z657 79),(R Z5172 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6732 u68 68) u83 83),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3683⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2157 u46 46),Z6890,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3068,(R (R Z7698 u40 40) u104 104),Z3068,Z3068⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4114 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R Z5634 u106 106),Z1064,Z1064⟩,⟨Z2246,(R Z6924 u83 83),Z2246,Z2246⟩,⟨(R u63 Z3137 63),(R (R Z7749 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z262,(R (R Z4790 u22 22) u86 86),Z262,Z262⟩,⟨Z1465,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7102,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨Z472,(R Z5009 u76 76),Z472,Z472⟩,⟨Z1735,Z6540,Z1735,Z1735⟩,⟨(R Z2672 u20 20),(R (R Z7254 u82 82) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3498⟩,⟨⟨Z709,(R (R Z5349 u22 22) u86 86),Z709,Z709⟩,⟨Z1957,(R (R Z6762 u68 68) u82 82),Z1957,Z1957⟩,⟨(R u49 Z2932 49),Z7460,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4278 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5732 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2262,Z6995,Z2262,Z2262⟩,⟨Z3199,(R (R Z7777 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z297 u86 86),(R Z4883 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u26 Z1501 26),Z6100,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),(R Z7142 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u15 Z531 15),(R (R Z5041 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,(R (R Z6631 u40 40) u104 104),Z1789,Z1789⟩,⟨Z2750,(R Z7282 u82 82),Z2750,Z2750⟩,Z3578⟩,⟨⟨(R u15 Z736 15),(R (R Z5370 u22 22) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u26 Z2981 26),(R Z7594 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1282 u90 90),(R Z5768 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2317 u46 46),Z7030,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u110 Z3222 110),(R (R Z7822 u40 40) u104 104),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4919 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1550 u86 86),(R Z6212 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2542 49),(R Z7170 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3378⟩,⟨⟨(R Z591 u28 28),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1826,(R Z6713 u68 68),Z1826,Z1826⟩,⟨(R Z2801 u86 86),(R (R (R Z7346 u40 40) u83 83) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩,⟨⟨(R u15 Z761 15),(R (R Z5387 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2134 u106 106),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),(R Z7624 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4742 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,Z5816,Z1355,Z1355⟩,⟨(R u110 Z2389 110),(R Z7053 u83 83),(R u110 Z2389 110),(R u110 Z2389 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),(R Z4958 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z6312,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2596 49),(R Z7219 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3451⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨Z1893,(R Z6738 u68 68),Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5407 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2191,Z6896,Z2191,Z2191⟩,⟨Z3088,Z7710,Z3088,Z3088⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3911 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5414 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2223,(R Z6904 u82 82),Z2223,Z2223⟩,⟨(R u92 Z3101 92),(R (R Z7717 u40 40) u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4747 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1377 92),Z5858,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z7063 u83 83),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z446 65),(R Z4989 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6416,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1919,(R (R Z6745 u68 68) u116 116),Z1919,Z1919⟩,⟨Z2870,(R (R Z7396 u83 83) u116 116),Z2870,Z2870⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5663,Z1075,Z1075⟩,⟨Z2251,Z6961,Z2251,Z2251⟩,⟨(R u127 Z3153 127),(R Z7756 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4798 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1481,Z6032,Z1481,Z1481⟩,⟨(R Z2477 u46 46),Z7123,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5017 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1754,Z6548,Z1754,Z1754⟩,⟨(R u49 Z2707 49),(R Z7260 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩,⟨⟨Z714,(R (R Z5355 u22 22) u86 86),Z714,Z714⟩,⟨(R u110 Z1968 110),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u113 Z2947 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4294 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5737 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2285,(R (R Z7009 u40 40) u104 104),Z2285,Z2285⟩,⟨Z3210,(R (R Z7797 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z308 15),(R Z4908 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,(R (R Z6143 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3335⟩,⟨⟨(R u79 Z557 79),(R Z5048 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1800,Z1800⟩,⟨Z2774,(R Z7292 u82 82),Z2774,Z2774⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2084,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2084,Z2084⟩,⟨(R Z3012 u106 106),(R (R Z7605 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3817⟩⟩,⟨⟨⟨Z159,Z4610,Z159,Z159⟩,⟨(R u26 Z1293 26),Z5777,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u110 Z2329 110),(R Z7040 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3238 63),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6244 u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨(R u15 Z630 15),(R (R Z5086 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,(R Z6723 u68 68),Z1834,Z1834⟩,⟨Z2806,(R (R (R Z7355 u40 40) u83 83) u104 104),Z2806,Z2806⟩,Z3651⟩,⟨⟨(R u15 Z766 15),(R (R Z5394 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2144,(R (R Z6875 u68 68) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z7689,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z5457 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2238,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2238,Z2238⟩,⟨(R u92 Z3113 92),Z7725,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z239 65),Z4757,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5960 u68 68),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2401,(R (R Z7075 u40 40) u104 104),Z2401,Z2401⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),(R Z4999 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2653,(R Z7243 u82 82),Z2653,Z2653⟩,Z3467⟩,⟨⟨Z702,(R (R Z5341 u22 22) u86 86),Z702,Z702⟩,⟨Z1924,(R (R Z6751 u68 68) u82 82),Z1924,Z1924⟩,⟨(R u88 Z2900 88),(R (R Z7437 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4262 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),Z5704,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2255,Z6984,Z2255,Z2255⟩,⟨(R u127 Z3166 127),Z7761,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z282,(R Z4852 u106 106),Z282,Z282⟩,⟨Z1492,Z6060,Z1492,Z1492⟩,⟨(R Z2505 u104 104),(R (R Z7130 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5025 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1761,(R (R Z6575 u40 40) u104 104),Z1761,Z1761⟩,⟨(R u113 Z2732 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3525⟩,⟨⟨Z718,(R (R Z5363 u22 22) u86 86),Z718,Z718⟩,⟨Z1977,(R (R (R Z6811 u40 40) u68 68) u104 104),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z7581 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R (R Z4306 u22 22) u86 86),Z88,Z88⟩,⟨(R u26 Z1236 26),Z5742,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3214,(R (R Z7802 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z328 79),(R Z4912 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1519 26),(R Z6184 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),Z7158,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3353⟩,⟨⟨Z576,(R (R Z5073 u22 22) u86 86),Z576,Z576⟩,⟨Z1814,(R (R Z6650 u40 40) u104 104),Z1814,Z1814⟩,⟨(R Z2778 u22 22),(R Z7306 u83 83),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R (R Z5380 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2107,(R Z6847 u68 68),Z2107,Z2107⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7612 u40 40) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3828⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4718,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1297 26),Z5792,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u110 Z2376 110),(R Z7045 u82 82),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3249 127),(R Z7841 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6264 u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z7193 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3418⟩,⟨⟨(R u79 Z647 79),Z5148,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6729 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z7361 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2151,(R (R Z6882 u68 68) u116 116),Z2151,Z2151⟩,⟨(R u127 Z3061 127),(R Z7694 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4079 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R Z5601 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2243,(R Z6919 u83 83),Z2243,Z2243⟩,⟨(R u63 Z3125 63),Z7736,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z251,(R (R Z4787 u22 22) u86 86),Z251,Z251⟩,⟨Z1452,(R Z5988 u68 68),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7097,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u26 Z465 26),(R Z5006 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1712,(R (R Z6507 u40 40) u104 104),Z1712,Z1712⟩,⟨(R Z2669 u20 20),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3493⟩,⟨⟨(R u110 Z706 110),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1943,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z1943,Z1943⟩,⟨(R u49 Z2927 49),Z7447,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4274 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1165 88),Z5719,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2259,Z6990,Z2259,Z2259⟩,⟨Z3190,Z7768,Z3190,Z3190⟩⟩,⟨⟨Z291,Z4858,Z291,Z291⟩,⟨Z1497,Z6080,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z7135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),(R (R Z5036 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1770,Z6612,Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3543⟩,⟨⟨(R u15 Z731 15),(R (R Z5367 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,(R Z6817 u68 68),Z2015,Z2015⟩,⟨Z2968,Z7587,Z2968,Z2968⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5755,Z1254,Z1254⟩,⟨Z2313,Z7026,Z2313,Z2313⟩,⟨(R u110 Z3219 110),(R (R Z7818 u40 40) u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4916 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1542,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z7164 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3372⟩,⟨⟨(R Z588 u28 28),(R (R Z5078 u22 22) u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1820,Z6668,Z1820,Z1820⟩,⟨Z2790,(R Z7327 u83 83),Z2790,Z2790⟩,Z3635⟩,⟨⟨(R u79 Z757 79),(R (R Z5384 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2130 u106 106),(R Z6861 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4738 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1307 26),Z5807,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 Z2383 110),(R (R Z7050 u82 82) u116 116),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3253 127),Z7848,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1629 u28 28),(R Z6276 u83 83),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7216 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3436⟩,⟨⟨(R u79 Z658 79),(R Z5174 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R Z6733 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z7375 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩,⟨⟨(R Z810 u76 76),(R (R Z5404 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2159 u46 46),Z6891,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,(R Z7702 u116 116),Z3071,Z3071⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4125 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z5655,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2247,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2247,Z2247⟩,⟨(R u63 Z3140 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z265,(R (R (R Z4792 u22 22) u86 86) u106 106),Z265,Z265⟩,⟨Z1470,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7104 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u26 Z475 26),(R Z5010 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1736,(R (R Z6541 u40 40) u104 104),Z1736,Z1736⟩,⟨(R Z2673 u20 20),(R Z7255 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3500⟩,⟨⟨(R u110 Z710 110),(R (R Z5350 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u110 Z1958 110),(R (R Z6763 u68 68) u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2935,(R (R Z7461 u40 40) u104 104),Z2935,Z2935⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4279 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5733 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2264,Z6996,Z2264,Z2264⟩,⟨(R Z3200 u46 46),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4885 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1503,(R Z6104 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2522 49),Z7144,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3325⟩,⟨⟨(R u79 Z550 79),(R Z5043 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,(R (R Z6635 u40 40) u104 104),Z1796,Z1796⟩,⟨Z2753,(R (R Z7284 u82 82) u116 116),Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u15 Z741 15),(R (R Z5371 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2025 u104 104),(R Z6834 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2984 26),Z7595,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4550,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1283 u90 90),(R Z5770 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2318 u46 46),(R Z7035 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3223 110),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z349,(R (R (R Z4937 u22 22) u76 76) u86 86),Z349,Z349⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6216 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7171 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨Z618,(R (R Z5082 u22 22) u86 86),Z618,Z618⟩,⟨Z1827,(R (R Z6714 u68 68) u82 82),Z1827,Z1827⟩,⟨(R Z2802 u86 86),(R Z7348 u83 83),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3642⟩,⟨⟨(R u15 Z762 15),(R (R Z5388 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R (R (R Z6867 u40 40) u68 68) u104 104),Z2135,Z2135⟩,⟨(R u63 Z3035 63),Z7626,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4743 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z5839 u106 106),Z1356,Z1356⟩,⟨(R u110 Z2390 110),(R Z7055 u83 83),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),(R Z4963 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1645 92),(R (R Z6324 u40 40) u104 104),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2597 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨Z676,(R (R Z5314 u22 22) u86 86),Z676,Z676⟩,⟨Z1894,(R Z6739 u68 68),Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5409 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2212,(R Z6898 u116 116),Z2212,Z2212⟩,⟨Z3092,Z7711,Z3092,Z3092⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3986 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5415 u22 22) u86 86),Z934,Z934⟩,⟨Z2224,(R Z6906 u82 82),Z2224,Z2224⟩,⟨(R u92 Z3107 92),Z7718,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4748 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1393 u83 83),Z5869,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u110 Z2398 110),(R (R Z7065 u83 83) u116 116),(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3264⟩,⟨⟨(R u65 Z447 65),(R Z4990 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6422 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7238 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R Z695 u46 46),(R (R Z5323 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1920,(R Z6746 u68 68),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),Z7412,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5678,Z1129,Z1129⟩,⟨Z2252,(R (R Z6964 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z7757,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4802,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1482,(R Z6036 u82 82),Z1482,Z1482⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z7125 u116 116),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5019 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1757,Z6552,Z1757,Z1757⟩,⟨(R u49 Z2719 49),(R (R Z7262 u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3519⟩,⟨⟨(R u110 Z715 110),(R (R Z5359 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1969,(R Z6792 u68 68),Z1969,Z1969⟩,⟨(R u113 Z2952 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4298 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5738,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2289 u106 106),Z7015,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u110 Z3211 110),(R (R Z7798 u40 40) u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4909 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1512 26),(R (R Z6144 u40 40) u104 104),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3341⟩,⟨⟨(R Z562 u76 76),(R Z5051 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,(R (R Z6645 u40 40) u104 104),Z1809,Z1809⟩,⟨(R Z2775 u22 22),(R Z7296 u83 83),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3616⟩,⟨⟨(R u79 Z747 79),(R (R Z5376 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2099,(R Z6842 u68 68),Z2099,Z2099⟩,⟨(R Z3013 u90 90),Z7607,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4635,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1294 26),Z5779,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u110 Z2330 110),(R Z7042 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3241 63),(R (R Z7832 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4943 u22 22) u76 76) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6252 u83 83),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z7186 u82 82) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3397⟩,⟨⟨(R u15 Z634 15),(R (R Z5087 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1838,(R (R (R Z6724 u40 40) u68 68) u104 104),Z1838,Z1838⟩,⟨(R u63 Z2814 63),(R Z7356 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3658⟩,⟨⟨(R u15 Z767 15),(R (R Z5395 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2145,(R Z6876 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z5484,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2240,(R (R Z6914 u82 82) u116 116),Z2240,Z2240⟩,⟨(R u92 Z3116 92),Z7726,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z244,(R Z4761 u106 106),Z244,Z244⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5964 u68 68) u82 82),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7077,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨Z455,(R Z5001 u76 76),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,(R (R Z7245 u82 82) u116 116),Z2658,Z2658⟩,Z3488⟩,⟨⟨Z703,(R (R Z5342 u22 22) u86 86),Z703,Z703⟩,⟨Z1930,(R (R Z6753 u68 68) u82 82),Z1930,Z1930⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7441 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3724⟩⟩,⟨⟨⟨Z35,(R (R Z4266 u22 22) u86 86),Z35,Z35⟩,⟨(R Z1154 u24 24),Z5708,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2256,(R (R Z6985 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3177,Z7762,Z3177,Z3177⟩⟩,⟨⟨Z284,Z4853,Z284,Z284⟩,⟨Z1494,Z6064,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z7131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z512,(R Z5032 u76 76),Z512,Z512⟩,⟨(R Z1762 u106 106),(R (R Z6603 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2733 113),(R Z7270 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3536⟩,⟨⟨(R u15 Z726 15),(R (R Z5364 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1998 u40 40),(R Z6813 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),Z7583,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4308 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1238 26),Z5749,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2293 u76 76),(R (R Z7020 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u110 Z3215 110),Z7810,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4913 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1529,(R Z6192 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z7160 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3355⟩,⟨⟨Z580,(R (R Z5075 u22 22) u86 86),Z580,Z580⟩,⟨Z1815,(R (R Z6651 u40 40) u104 104),Z1815,Z1815⟩,⟨(R Z2779 u22 22),(R Z7321 u83 83),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R (R Z5381 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2108,Z2108⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7613 u40 40) u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3829⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4733 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u26 Z1298 26),(R Z5798 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u110 Z2377 110),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3250 127),Z7842,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R (R (R Z4947 u22 22) u76 76) u86 86),Z406,Z406⟩,⟨Z1606,(R (R (R Z6266 u40 40) u83 83) u104 104),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3420⟩,⟨⟨(R u79 Z648 79),(R Z5150 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6730 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2837 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2152,(R Z6884 u82 82),Z2152,Z2152⟩,⟨(R u127 Z3062 127),Z7695,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4089 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),Z5607,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2244,(R Z6921 u83 83),Z2244,Z2244⟩,⟨(R u63 Z3127 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z256,(R (R Z4788 u22 22) u86 86),Z256,Z256⟩,⟨Z1455,(R Z5992 u68 68),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7098,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z466,(R Z5007 u76 76),Z466,Z466⟩,⟨Z1723,(R (R Z6508 u40 40) u104 104),Z1723,Z1723⟩,⟨(R Z2670 u20 20),(R Z7251 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3495⟩,⟨⟨(R u110 Z707 110),(R (R Z5346 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u110 Z1955 110),(R (R Z6759 u68 68) u82 82),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u49 Z2929 49),(R Z7450 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4276 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1181 u83 83),(R Z5725 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2260,Z6991,Z2260,Z2260⟩,⟨Z3192,(R (R Z7769 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R Z294 u86 86),Z4859,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1499,Z6084,Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z7136,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),(R (R Z5038 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1787,Z6624,Z1787,Z1787⟩,⟨(R u113 Z2744 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨(R u15 Z732 15),(R (R Z5368 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2016,(R Z6829 u68 68),Z2016,Z2016⟩,⟨Z2977,(R (R Z7590 u40 40) u104 104),Z2977,Z2977⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4526 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,Z5756,Z1273,Z1273⟩,⟨Z2314,(R Z7028 u116 116),Z2314,Z2314⟩,⟨(R u110 Z3220 110),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4917 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z7165,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3373⟩,⟨⟨(R Z589 u28 28),(R (R Z5079 u22 22) u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1821,Z6684,Z1821,Z1821⟩,⟨Z2791,(R Z7330 u83 83),Z2791,Z2791⟩,Z3637⟩,⟨⟨(R u15 Z759 15),(R (R Z5385 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2131 u106 106),(R (R (R Z6863 u40 40) u68 68) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z7618,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4739 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1308 26),Z5809,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u110 Z2384 110),(R Z7051 u82 82),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1630 u24 24),(R Z6288 u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z7217 u82 82),Z2594,Z2594⟩,Z3437⟩,⟨⟨(R u79 Z659 79),(R Z5175 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1873,(R Z6735 u68 68),Z1873,Z1873⟩,⟨(R u127 Z2847 127),(R Z7376 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩,⟨⟨Z811,(R (R Z5405 u22 22) u86 86),Z811,Z811⟩,⟨(R Z2162 u46 46),(R (R Z6894 u40 40) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3082,Z7704,Z3082,Z3082⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R Z5656 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2248,(R Z6930 u83 83),Z2248,Z2248⟩,⟨Z3149,(R (R Z7752 u40 40) u104 104),Z3149,Z3149⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4795 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1478,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1478,Z1478⟩,⟨Z2454,Z7106,Z2454,Z2454⟩,(R u127 Z3292 127)⟩,⟨⟨(R u26 Z478 26),(R Z5011 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1737,(R (R Z6542 u40 40) u104 104),Z1737,Z1737⟩,⟨Z2700,(R Z7256 u82 82),Z2700,Z2700⟩,Z3501⟩,⟨⟨Z711,(R (R Z5352 u22 22) u86 86),Z711,Z711⟩,⟨(R u110 Z1959 110),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u113 Z2940 113),(R (R Z7468 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4282 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1216 88),(R Z5734 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2273,(R Z6998 u116 116),Z2273,Z2273⟩,⟨(R Z3201 u46 46),(R (R Z7780 u40 40) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4887 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1504,Z6120,Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R u79 Z551 79),(R Z5044 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,(R (R (R Z6641 u40 40) u104 104) u116 116),Z1797,Z1797⟩,⟨Z2755,(R Z7286 u82 82),Z2755,Z2755⟩,Z3595⟩,⟨⟨(R u79 Z742 79),(R (R Z5372 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u104 104),(R (R Z6836 u68 68) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2986,Z7597,Z2986,Z2986⟩,Z3810⟩⟩,⟨⟨⟨Z146,(R Z4561 u106 106),Z146,Z146⟩,⟨(R Z1285 u90 90),(R Z5772 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2319 u46 46),Z7036,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3225,(R (R Z7825 u40 40) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z353,(R (R (R Z4939 u22 22) u76 76) u86 86),Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7173 u82 82) u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩,⟨⟨(R u15 Z619 15),(R (R Z5083 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1828,(R Z6718 u68 68),Z1828,Z1828⟩,⟨(R Z2803 u86 86),(R Z7351 u83 83),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3644⟩,⟨⟨(R u15 Z763 15),(R (R Z5389 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2138,(R (R (R Z6868 u40 40) u68 68) u104 104),Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z7630 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4744 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1364 u28 28),(R Z5841 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2394 110),(R Z7058 u83 83),(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R Z4980 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z6407,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2598 49),(R Z7221 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3455⟩,⟨⟨Z679,(R (R Z5315 u22 22) u86 86),Z679,Z679⟩,⟨Z1896,(R (R (R Z6741 u40 40) u68 68) u104 104),Z1896,Z1896⟩,⟨Z2855,(R (R (R Z7382 u40 40) u83 83) u104 104),Z2855,Z2855⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5410 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2214,Z6900,Z2214,Z2214⟩,⟨(R Z3094 u28 28),(R (R Z7713 u40 40) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25789 ok25789)
