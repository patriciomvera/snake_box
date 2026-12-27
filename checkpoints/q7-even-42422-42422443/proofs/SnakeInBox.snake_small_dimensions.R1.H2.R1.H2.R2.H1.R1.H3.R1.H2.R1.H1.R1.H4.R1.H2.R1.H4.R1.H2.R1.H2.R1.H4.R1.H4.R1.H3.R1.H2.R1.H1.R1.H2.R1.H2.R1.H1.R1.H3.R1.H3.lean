import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 6863008536317934354460) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140427) (lf 778276) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 111061815083046) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 1008898681950797864) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 13154902084) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 107764488110136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 1008906383028650038) (lf 1237127) (lf 1237127)) (node (lf 32439015923739) (lf 1008911876090331200) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 7305793433487435923464) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 120960372670546) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 123157785346106) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 9150566962934502342742) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 103364025614356) (lf 1876163) (lf 1876163)) (lf 17249050817))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468488) (lf 954848888547246108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967751) (lf 1098983323848310826) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072805) (lf 120957688315946) (lf 2072805) (lf 2072805))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 134153036513428) (lf 7822284274044454305838) (lf 134153036513428) (lf 134153036513428)) (node (lf 64327672045589) (lf 13556768842) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 107764756545596) (lf 16712114405) (lf 16712114405))) (node (node (lf 87970997764232) (lf 1135023667417153620) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723839311931) (lf 117653516157000) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983196) (lf 7674512144379207122956) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980599005)) (node (node (lf 1319069) (lf 14362001480) (lf 1319069) (lf 1319069)) (node (lf 1026937276495052932) (lf 860288693024784392) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 11408850980) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 1400973) (lf 8265105201110486532124) (lf 1400973) (lf 1400973)) (node (lf 62127843434569) (lf 891817741525762098) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 936856480001851440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 11275624488) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 1008906378532192310) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 16376127604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 8560181070686570725444) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 105564391079976) (lf 14698373275) (lf 14698373275)) (node (lf 1548445) (lf 1008923970718318664) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 7453313345080875483148) (lf 1826911) (lf 1826911)) (lf 1007727)) (node (node (lf 10773348921001831055364) (lf 123159127523406) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 963883583311200390) (lf 105012756086796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 12616957988) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 8264979106917989695528) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834460741651) (lf 882810542942093372) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 1098993765584617520) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 16107462768) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1135009369000837178) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 8560036922513145774088) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 115462009143366) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 117659421818926) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 1135026961187029068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564942032) (lf 8117504218126684389388) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1958079)) (node (node (lf 8486322024707362447522) (lf 136354475212896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 58829174317131) (lf 909808494965243924) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404841) (lf 15570108452) (lf 132506789404841) (lf 132506789404841)) (lf 3260715)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 837755297430192156) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132458688525) (lf 945847187588923430) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925291) (lf 115459861659686) (lf 1925291) (lf 1925291))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 16443187379) (lf 8265096200508301541416) (lf 16443187379) (lf 16443187379)) (node (lf 8929188018558074372242) (lf 1044942872669577284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 108863999754296) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 116561319460940) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 7896134310629814681664) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 7674737322161552801800) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 134155183489116) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 12885524544) (lf 1269911) (lf 1269911)) (node (lf 55530505183301) (lf 8855446081551400173658) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892547) (lf 111060607123476) (lf 1892547) (lf 1892547)) (lf 17248952545))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 1116978477548503068) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717199) (lf 108858027065392) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 909828284765110320) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3416479) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 1080959575597350958) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785941) (lf 13959422032) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 7674755365147364638780) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165808386184) (lf 1117015863829921888) (lf 101165808386184) (lf 101165808386184)) (node (lf 1423205656064114716) (lf 136347495530568) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053766869) (lf 909804095509135372) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719069)) (node (node (lf 1843361) (lf 16643981384) (lf 1843361) (lf 1843361)) (node (lf 43435608825863) (lf 936853734980976648) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443580645) (lf 107756703318052) (lf 16443580645) (lf 16443580645)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 882810542673657912) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323209264) (lf 1098986069003108400) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161207443) (lf 12483584058) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 7674476113383164837896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 8560199085085080240196) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 116559507521576) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1135030259721961544) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 7453367388276404027404) (lf 778319) (lf 778319)) (lf 909407)) (node (node (lf 88859811120685952419553314) (lf 131955623329876) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453701) (lf 891817738975625228) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 13153894436) (lf 16577781927) (lf 16577781927)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369155862660497448) (lf 864783492532666408) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 102158438020456222141603906) (lf 936852082962071612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1044956066809086000) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286293) (lf 16912769148) (lf 1286293) (lf 1286293)) (node (lf 12953526441) (lf 8043744288718243676218) (lf 12953526441) (lf 12953526441)) (node (lf 121510733373595) (lf 882780298319101960) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 114362765934666) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117288054694580748428) (lf 138550143057966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 1117024657037197388) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564843680) (lf 127552744914956) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8658067569)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 990873288258060308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899561) (lf 936839987327270950) (lf 136904835899561) (lf 136904835899561)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 9150422815860589019164) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458639373) (lf 882810541734133802) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 936842186350526506) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3342709) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 9298140890235679752232) (lf 12685090965) (lf 12685090965)) (node (lf 51132995625029) (lf 945864786217418822) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114419) (lf 114361557975096) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659209) (lf 123158389325900) (lf 10134659209) (lf 10134659209)) (node (lf 138001260044443) (lf 8043744292016778559552) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057741) (lf 114358336749576) (lf 68725987057741) (lf 68725987057741)) (lf 68727329235005)) (node (node (lf 1237135) (lf 119859653066816) (lf 1237135) (lf 1237135)) (node (lf 97926681115943860034904130) (lf 108864469721158) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 127553281785876) (lf 1925283) (lf 1925283)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 981870486714155036) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 115461539381296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 1044936275599491120) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 864791189114060854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 990907379560972370) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 8560226102284798001212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 102265050841116) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 981897974504865864) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 7231871351402665394188) (lf 123709890928797) (lf 123709890928797)) (lf 16980549853)) (node (node (lf 352291) (lf 14362001484) (lf 352291) (lf 352291)) (node (lf 98531217821735768226848834) (lf 9127583752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 127550328537124) (lf 16443547845) (lf 16443547845)) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 783718699239850024) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 936853738202202168) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 990902974870536240) (lf 16175194321) (lf 16175194321))) (node (node (lf 7748434236364146507923) (lf 1597512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 9150593966940080570422) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 74770012209160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515496) (lf 115461874925636) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127663781805736280084) (lf 136350717116456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 963883575726948428) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 8560172032700990390284) (lf 1827023) (lf 1827023)) (lf 2105583)) (node (node (lf 96218610196615) (lf 131955757547606) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453641) (lf 9396019212) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 936859778536783908) (lf 66528037642313) (lf 66528037642313)) (lf 3162407))) (node (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 11289920813158002606098) (lf 9298023796645367906344) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020456222074355730) (lf 990895278490615868) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 114361155321906) (lf 16577880243) (lf 16577880243))) (node (node (lf 1745045) (lf 954870333855924252) (lf 1745045) (lf 1745045)) (node (lf 16711622825) (lf 9298239979323086733370) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 7231952413996934955016) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410180968632) (lf 120959835799626) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117414157133615890572) (lf 116560447045686) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231119008) (lf 9150548944137946316878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 882786895388868628) (lf 876647) (lf 876647)) (lf 8658034785)) (node (node (lf 57727112241189) (lf 756690504405811228) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 103360468844580) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 7674692302657953431590) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326259)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 8855301932278463594524) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 945849386612178986) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072811) (lf 107763548586026) (lf 2072811) (lf 2072811))) (node (node (lf 10537246859) (lf 3424633) (lf 10537246859) (lf 10537246859)) (node (lf 103366442500244) (lf 9298239969427482083368) (lf 103366442500244) (lf 103366442500244)) (node (lf 46734814781461) (lf 1098987173548294214) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 120958627840056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416458901) (lf 963883583041880142) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150619963546) (lf 9150593972437638709312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 120955406614536) (lf 51132995575837) (lf 51132995575837)) (lf 14020102025499227422780)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (node (lf 125358554259650) (lf 105012487553032) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876069) (lf 936839987327189028) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 8265069172313467502620) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523156041) (lf 127556167467056) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943791) (lf 12616958000) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 954863182198407222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 14765514844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 127555966140476) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 131951865233436) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 1008922871206674504) (lf 16980123837) (lf 16980123837)) (node (lf 1008927827197329564) (lf 936825693676109836) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345000124)) (node (node (lf 1466531) (lf 16643981388) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 860268902083624972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 936849882931986468) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9297978760649094119464) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131956429430990) (lf 14966784056) (lf 131956429430990) (lf 131956429430990)) (node (lf 17248952529) (lf 1044949469739221040) (lf 17248952529) (lf 17248952529))) (node (node (lf 1243039678521843716) (lf 14362894422) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1405189058262908968) (lf 8855301948771138011194) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9076798001593970114710) (lf 1044909887320260616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 9003056050843736145988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230797) (lf 105564793733166) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1135023662652096588) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 111060070252556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2056383)) (node (node (lf 127004935774343) (lf 131956025983066) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 860280997248581652) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 990906273405468708) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 16308953267) (lf 1116985074618269736) (lf 16308953267) (lf 16308953267)) (node (lf 133605361361107) (lf 909834883244310596) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 7305793459875714990136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 107213658587176) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1008911876090298432) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 7305757404690416893960) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 120960238452816) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 136351656640566) (lf 778267) (lf 778267)) (node (lf 614467) (lf 8265105231896812109908) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1044916484390125588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657838145)) (node (node (lf 31338833174537) (lf 8855193845887406506012) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982089117834) (lf 111057050353700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960523) (lf 107763280150566) (lf 7449960523) (lf 7449960523)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 819740898920677404) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 120952655151140) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958123) (lf 8560199068592405823526) (lf 1958123) (lf 1958123))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1080956277062467624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361344659) (lf 13154115652) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 8117450199120411656248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1499287) (lf 107214866579514) (lf 1499287) (lf 1499287)) (node (lf 67623924949035) (lf 1080969471202000960) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 7674728314962298044424) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 127557442535506) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 131953878499386) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131)) (lf 17249018097))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237576) (lf 963856087936204828) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912858267791) (lf 105015708942384) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554573144292) (lf 11945787440) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11745222795) (lf 3219847) (lf 11745222795) (lf 11745222795)) (node (lf 134153036562580) (lf 9150449847353957941294) (lf 134153036562580) (lf 134153036562580)) (node (lf 64327135043605) (lf 945870283775557712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 7674737350748855124028) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808402580) (lf 1008926174237950042) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570860061) (lf 119852807848008) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 81373255860236) (lf 123709890978005) (lf 123709890978005)) (lf 16980598973)) (node (node (lf 12953329821) (lf 14630469704) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 882810539452432392) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 97859890708516) (lf 7852564517) (lf 7852564517)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 1548429) (lf 8265123215508996046876) (lf 1548429) (lf 1548429)) (node (lf 62128917192783) (lf 936853737799548978) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 13153894448) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1116992771199696950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 16375513183) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 7674755369545411149892) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 11274879016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072765) (lf 1008926169741606984) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 7674674273965792755724) (lf 794719) (lf 794719)) (lf 1007711)) (node (node (lf 1315106069256880132) (lf 131955220676686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1035941177349128326) (lf 860285394758287372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 891820483057057828) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8855274917277769089064) (lf 62126769446959) (lf 62126769446959)) (node (lf 63228026200147) (lf 882808887433527356) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 14764703792) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 16107724912) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 1008908577555447866) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139091) (lf 93467615510536) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 120959567364166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730837) (lf 123156980039726) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 1080987063388209228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1013431976714698912) (lf 8560226075896518934540) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9445859000902036996286)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435877294091) (lf 945837291984273428) (lf 43435877294091) (lf 43435877294091)) (node (lf 136904835915945) (lf 16375513124) (lf 136904835915945) (lf 136904835915945)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 7822257242551085383708) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140421) (lf 12819152934) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 120957419880486) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3539313) (lf 13624369291) (lf 13624369291)) (node (lf 12685041813) (lf 9298113868637915480104) (lf 12685041813) (lf 12685041813)) (node (lf 8929206032956583854226) (lf 1098986074036666436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250566740) (lf 8560181064089500958776) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 117660831105100) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9150512907644345892928) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 108860778528776) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846119099) (lf 134155988795496) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 113262583201856) (lf 1269903) (lf 1269903)) (node (lf 42336097181701) (lf 9150593986731289870426) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 114359142055956) (lf 1892515) (lf 1892515)) (lf 17248952513))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 1134992876326420508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 111057050353712) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 936849882931986480) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3473789) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 837769591081353270) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 14966980688) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 111063291478076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959660571) (lf 1135030262339436640) (lf 3959660571) (lf 3959660571)) (node (lf 1548475) (lf 138546787221576) (lf 1548475) (lf 1548475)) (node (lf 121510733455517) (lf 936825693676011532) (lf 121510733455517) (lf 121510733455517)) (lf 17249050845)) (node (node (lf 15101075617) (lf 16912449608) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 945860934235734024) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241477) (lf 114354578391076) (lf 15638241477) (lf 15638241477)) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3162451) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 9298239962830412316700) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 882806688410271800) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323012656) (lf 13288128560) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8043744286519220420662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 76974940848136) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 114362363281476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237020685) (lf 119858042454056) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 1117024657037197384) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 7674728317161321299980) (lf 1843423) (lf 1843423)) (lf 115457138689183988937637950)) (node (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 909832137485139980) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044942872669356068) (lf 15503777959) (lf 15503777959)) (lf 3260709))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 7822284270745919422504) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 945860937725395004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 101167015591986) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 16913031292) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 8265105217603160948794) (lf 1581241) (lf 1581241)) (node (lf 138003542139035) (lf 936823494652854280) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284664) (lf 8117504252211544850506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939732) (lf 105565330604086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 7896161339924160348238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 134149814779916) (lf 843877) (lf 843877)) (lf 8658067553)) (node (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 93464864047140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 11140464678) (lf 136905372803241) (lf 136905372803241)) (lf 3195187)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 864776895194464284) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 882798991828877354) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 11408900138) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443220153) (lf 8855446054063609479208) (lf 16443220153) (lf 16443220153)) (node (lf 64327672045651) (lf 13289119814) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 8560226100085774745656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 131952334995532) (lf 12416376981) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 8265105220901695832128) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 8117504215927661133832) (lf 53332555702301) (lf 53332555702301)) (lf 14020102025499227619420)) (node (node (lf 1564823) (lf 123158187999296) (lf 1564823) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 1564767) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1008892084881031196) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125265038) (lf 115455096930352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 882808885621522480) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 7822284278442500816950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 990907373118521426) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 9002947960054632546364) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 105563585773596) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 1008919572671742024) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 7674593209172499939340) (lf 139103322218653) (lf 139103322218653)) (lf 16980549821)) (node (node (lf 417827) (lf 14630469708) (lf 417827) (lf 417827)) (node (lf 98530627489893313900199942) (lf 990896930509520904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 134148203610148) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3293523) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 819747495990444072) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034097870) (lf 936849883938816056) (lf 15034097870) (lf 15034097870)) (node (lf 132507192074449) (lf 1044946171204288560) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1335372) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 864793387868880954) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 828737101985251336) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943288) (lf 120959433146436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280076) (lf 138549740404776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1008919572671742028) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 2105535)) (node (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1044940126306500620) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 13556596772) (lf 66528037642281) (lf 66528037642281)) (lf 3211559))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 92364077596712) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953392339) (lf 1098983325056270396) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 115460666966066) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 9298276008120105762874) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 7305739390291907379208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 117659958689846) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 9298122896727891165262) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 936830091722620948) (lf 942183) (lf 942183)) (lf 8658034753)) (node (node (lf 31339370061863) (lf 7822176177757792567324) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410416439435) (lf 107764957872164) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129425576) (lf 103365233573926) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 127555698237606) (lf 9150449837458353291292) (lf 127555698237606) (lf 127555698237606)) (node (lf 114912858300615) (lf 12819185706) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517093) (lf 111062083518506) (lf 16980517093) (lf 16980517093))) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 134153036562610) (lf 9298275998224501112872) (lf 134153036562610) (lf 134153036562610)) (node (lf 64327135158293) (lf 936859779543466058) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 127555697705016) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416360585) (lf 981901280086278228) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 9298239982621621616704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 127552476479496) (lf 68725718556701) (lf 68725718556701)) (lf 14020088513050675216444)) (node (node (lf 4362346525) (lf 622664) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 860280996443275272) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852597349) (lf 11140382756) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 127550328922160) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 990895278289027120) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 1008906378532159542) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 14764728412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 134153036005436) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 95668786282536) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 1117009263874179144) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520860) (lf 9395634188) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1056891)) (node (node (lf 1315073083908046852) (lf 16912449612) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 127008023109831) (lf 105012755988492) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 12348489764) (lf 16040927463) (lf 16040927463)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 7084387486198430908456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107962577) (lf 990896933730746424) (lf 16107962577) (lf 16107962577)) (node (lf 141303419314385) (lf 1098992666072973360) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537312403) (lf 14631067738) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9150449853951027707962) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 7231871349203642138632) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 111063962566726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88521223348365) (lf 11677532206) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010417) (lf 1008923970718318668) (lf 35738222010417) (lf 35738222010417)) (node (lf 12987084341976450596896) (lf 8117477196528920117260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2023663)) (node (node (lf 100617059360903) (lf 136354072559706) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 105013292957716) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1044949469739221028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162411))) (node (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 1134999473396187176) (lf 12550824083) (lf 12550824083)) (node (lf 120410819158163) (lf 936856487451033668) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 7453367412465659838520) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 1008901984982138926) (lf 5838659603) (lf 5838659603)) (node (lf 16711622825) (lf 1080969471201968192) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 7674692286165279014920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 127557308317776) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 105565599039546) (lf 188431) (lf 188431)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 17249050873)) (node (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 114355585286180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960491) (lf 8560172046994641551398) (lf 7449960491) (lf 7449960491)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 819740899189112860) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688581) (lf 127556167467044) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056427) (lf 114360350015526) (lf 2056427) (lf 2056427))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 12685090995) (lf 1116985074618302504) (lf 12685090995) (lf 12685090995)) (node (lf 8929206034056162730178) (lf 990899676537126980) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681428) (lf 8560172056890246201400) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1761431) (lf 1008911880586788928) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 1116998268757835840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 107761266884616) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 134154512400466) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 136351925076026) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (lf 17249018081))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 981870486714122268) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 107764957872176) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 882806686598234160) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3375485) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 95662612480046) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 945870277333106768) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 108864268189756) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165137297544) (lf 1008926176385433690) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723839311901) (lf 123151745384520) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218715) (lf 747674506507878412) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149)) (node (node (lf 15100813469) (lf 15033172040) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 891817738707189768) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 101158828245028) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 882786900221427845) (lf 3490127) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12617859212) (lf 9298140883638609985564) (lf 12617859212) (lf 12617859212)) (node (lf 53331750395977) (lf 12819251250) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 990899676335603760) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1135007169977614390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1099005865245966440) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 111063828348996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 11274911784) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1117012562409111624) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 101164465455116) (lf 778331) (lf 778331)) (lf 974959)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 860288693293219852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 909834881834975268) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 1188972292462395396) (lf 3318163) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 9297996775047603634216) (lf 62126769446953) (lf 62126769446953)) (node (lf 50033483997203) (lf 891817742196850748) (lf 50033483997203) (lf 50033483997203)) (node (lf 7718199347) (lf 15570108464) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 16644333688) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 828737101985349640) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 127556637229126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 131953073193006) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 1117015860944044108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564941984) (lf 115458116829196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 8486322021408760414342) (lf 136355548954736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979623499) (lf 12819005460) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803301) (lf 846767993437683750) (lf 136905372803301) (lf 136905372803301)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 8264979100320919928860) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 11140849702) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 16443220147) (lf 9298122875837170237480) (lf 16443220147) (lf 16443220147)) (node (lf 8929206034056095482002) (lf 909835989198389318) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 7674755362948341383224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 119859854393420) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 9150539929242110165056) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 8560181037701221892104) (lf 68725987057749) (lf 68725987057749)) (lf 9298289549712696230074)) (node (node (lf 1564827) (lf 116561118134336) (lf 1564827) (lf 1564827)) (node (lf 55531042054213) (lf 9298167939321234718810) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 115458653700116) (lf 1990891) (lf 1990891)) (lf 17248821441))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 954848888547278876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 114362027737136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 12348489776) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190347636870) (lf 3506557) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 30239992635415) (lf 837769591349788726) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 14094426194) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 114361826410556) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 92369446043676) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 954876376337989704) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 9395535884) (lf 139103053766813) (lf 139103053766813)) (lf 17249050813)) (node (node (lf 303139) (lf 13825065036) (lf 303139) (lf 303139)) (node (lf 47833655336967) (lf 945830694914506760) (lf 47833655336967) (lf 47833655336967)) (node (lf 2007269) (lf 393252) (lf 2007269) (lf 2007269)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3195219) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 9298275991627431346204) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461298487368) (lf 891817741928415288) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 111225898279995991730552880) (lf 936859778536783920) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 81372987424776) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 8117504248913009967172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569877) (lf 123156577386536) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1135043453861691464) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 107761535320076) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 88859811120682653817520134) (lf 119861129461846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 945860934504169484) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1098986069003108388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861))) (node (node (node (lf 1188989886728839172) (lf 3473761) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11289668611578869858322) (lf 8265006128515753967656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438002440724053245970) (lf 12819333180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 7674692309255023198258) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220741) (lf 837759151358033948) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 8265123232001670463546) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855819) (lf 9127198728) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 8560226109981379395658) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615939724) (lf 12214403126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 8855392031758801862734) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 81367081975828) (lf 876645) (lf 876645)) (lf 8658067521)) (node (node (lf 31338833174565) (lf 7084306414808068325404) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 12818186276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 1044926379994775590) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227955)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 864776895462899740) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139655) (lf 891817740988891178) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517099) (lf 101166478721066) (lf 16980517099) (lf 16980517099))) (node (node (lf 1207006482449645572) (lf 3375481) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187349) (lf 9150593959243499175976) (lf 16443187349) (lf 16443187349)) (node (lf 51132995624981) (lf 13288333382) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 115461069619256) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416376969) (lf 136352529055820) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 8265123235300205346880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 8560226073697495678984) (lf 68725987057693) (lf 68725987057693)) (lf 14020102025499227619388)) (node (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 860264503768612872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 882796790993436708) (lf 1990819) (lf 1990819)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 12550758539) (lf 1134992876326453276) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1564720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 891816085010481200) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 8265006136212335362102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 1044950575089516626) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 115461338054716) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 10469572636) (lf 12550643867) (lf 12550643867)) (node (lf 1581245) (lf 1117005965339246664) (lf 1581245) (lf 1581245)) (node (lf 139103053717661) (lf 8560036924712169029644) (lf 139103053717661) (lf 139103053717661)) (lf 139104664395965)) (node (node (lf 1368227) (lf 15033172044) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 990866691188293640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 882803388063301668) (lf 7047274567) (lf 7047274567)) (lf 3293461))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 819747496258879528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16107839694) (lf 12819300408) (lf 16107839694) (lf 16107839694)) (node (lf 17248952553) (lf 13959299120) (lf 17248952553) (lf 17248952553))) (node (node (lf 1243039678052057092) (lf 13825761358) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 864793388137316410) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951382) (lf 936823494652755976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 127556503011396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86322065875085) (lf 100067235512366) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 981901273039798348) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600452128) (lf 108861046964236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056439)) (node (node (lf 100616656707719) (lf 138552827412566) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 1098983321835044876) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 1044946171204288548) (lf 62129453998121) (lf 62129453998121)) (lf 3260711))) (node (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 1008898681950765096) (lf 12550856883) (lf 12550856883)) (node (lf 133605092925651) (lf 891820491177246788) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 120958225186866) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 14295474325) (lf 14295474325)) (node (lf 12953526441) (lf 105558217130048) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 101164197019656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 134153975529546) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 123157516910646) (lf 270351) (lf 270351)) (node (lf 565315) (lf 8265123242996786741326) (lf 565315) (lf 565315)) (node (lf 942187) (lf 9932505108) (lf 942187) (lf 942187)) (lf 8657969249)) (node (node (lf 26940786663433) (lf 8043537106642709839900) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461643) (lf 107758515421220) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465768) (lf 7453367402570055188518) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 85767007830044) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967755) (lf 11409285162) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974501) (lf 114360618450986) (lf 1974501) (lf 1974501))) (node (node (lf 85771370446980) (lf 3506553) (lf 85771370446980) (lf 85771370446980)) (node (lf 1098981675520901268) (lf 864786790799114286) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 64327672045637) (lf 945866978798223434) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 134152767569976) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458889) (lf 1008922875703066708) (lf 12416458889) (lf 12416458889)) (node (lf 1548349) (lf 9298276011418640646208) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 134149546344456) (lf 68725718491165) (lf 68725718491165)) (lf 14020102025498824769596)) (node (node (lf 6509830173) (lf 13825065032) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 105012487651336) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 1044926379994693668) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 12684976269) (lf 9298113862040845713436) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434573) (lf 134153237332016) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1044938474622779440) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1116992771199664182) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 15570821224) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 7674737355146901635140) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 1135023662652096584) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 1044912086343614476) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056863)) (node (node (lf 1315106069458231330) (lf 117661569302606) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 118211393151111) (lf 76972189581324) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 1044936275599491108) (lf 16577798375) (lf 16577798375)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3473755) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 837761894499958824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 1044940129259290680) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 14093533232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220755) (lf 15033720928) (lf 1220755) (lf 1220755)) (node (lf 12416639145) (lf 954865381221662778) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 7674593206973476683784) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 114362497499206) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682645) (lf 11677564974) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953509409) (lf 1008926169741606988) (lf 35737953509409) (lf 35737953509409)) (node (lf 141302345474257) (lf 8560199054298754662412) (lf 141302345474257) (lf 141302345474257)) (lf 2023615)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 81370236190740) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751456828358694338600) (lf 14093533220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195179))) (node (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 954855485617045544) (lf 16308986035) (lf 16308986035)) (node (lf 133605361377491) (lf 936856481008582724) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 7674728341350577111096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 954870335600754742) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1116998268757803072) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 134154378182736) (lf 16980599019) (lf 16980599019))) (node (node (lf 778263) (lf 12482838586) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349)) (lf 17249050865)) (node (node (lf 31339370061861) (lf 9297915703657241051164) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053962173196812426) (lf 115455096930340) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266891) (lf 108862791794726) (lf 8255266891) (lf 8255266891)) (lf 3326265))))) (node (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 7084387479601361141788) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 882796792805621798) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 8560226090190170095654) (lf 1925323) (lf 1925323))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 1134999473396219944) (lf 12416606357) (lf 12416606357)) (node (lf 8043744303020015894674) (lf 1044942878508122180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 7674737348549831868472) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 123156241842248) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1135012667535753280) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 8560172030501967134728) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250203) (lf 127558113624156) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 12885491776) (lf 1564833) (lf 1564833)) (node (lf 46734412161093) (lf 9298167937122211463254) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 108861583835156) (lf 1990887) (lf 1990887)) (lf 17249018049))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 1008892084880998428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 107758515421232) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 891813885987192880) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 1080959575597318190) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 13960208464) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 8560181066288524214332) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808402568) (lf 1080987066810892384) (lf 101165808402568) (lf 101165808402568)) (node (lf 1423205656265465914) (lf 131948912148552) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709890977949) (lf 882782497342259212) (lf 123709890977949) (lf 123709890977949)) (lf 17249050869)) (node (node (lf 1581217) (lf 16107044936) (lf 1581217) (lf 1581217)) (node (lf 56630151028807) (lf 909832137216704520) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908965) (lf 103358119936036) (lf 1908965) (lf 1908965)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 11946156082) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323209296) (lf 1044942872669356080) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7896134305132256542774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 7231754255613330292744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 8117477227315245695044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537319477261) (lf 113260972589096) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091037) (lf 1117015860944044104) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 103363488743436) (lf 778327) (lf 778327)) (lf 974943)) (node (node (lf 30239724216359) (lf 117661971955796) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 882810539720867852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 936856480001851428) (lf 16577781959) (lf 16577781959)) (lf 3195173))) (node (node (node (lf 1188989884648439812) (lf 3375457) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678120) (lf 864783492264230952) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 63227623530515) (lf 909830485197799484) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577896691) (lf 16375513136) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 16644595832) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 9298113878533520130106) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 846751500763267080) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284712) (lf 134153707094086) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6936696433977169445004) (lf 136351119769646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 1135030259721961548) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005126304) (lf 120955675049996) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 8658067577)) (node (node (lf 8486322024707295297670) (lf 138554572243056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 9932890132) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789388457) (lf 882796790993518630) (lf 132506789388457) (lf 132506789388457)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 8855274910680699322396) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140365) (lf 93464864096298) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250187) (lf 846770192460939306) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443138197) (lf 8265123222106065813544) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 936857586962661446) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 111063023042616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 123156241842252) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 9298113881832055013440) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 7674755336560062316552) (lf 53332555767837) (lf 53332555767837)) (lf 2072701)) (node (node (lf 1826971) (lf 117660629778496) (lf 1826971) (lf 1826971)) (node (lf 46734143692805) (lf 9150666044325327929434) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925315) (lf 120956211920916) (lf 1925315) (lf 1925315)) (lf 9482761497348356702400))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 963856087936237596) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 114355585286192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 990893079265738800) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 864791188845625398) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 14093639762) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 8117504244514963456060) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 95667980976156) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 963883575726948424) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218709) (lf 1044912086343516172) (lf 139103322218709) (lf 139103322218709)) (lf 141304224522429)) (node (node (lf 319523) (lf 14227767372) (lf 319523) (lf 319523)) (node (lf 56629748359175) (lf 12818907144) (lf 56629748359175) (lf 56629748359175)) (node (lf 1876165) (lf 120952453464100) (lf 1876165) (lf 1876165)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3227987) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 783718698971414568) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396644407632502292552) (lf 909832140437930040) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16175194345) (lf 13556596784) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 1335368) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 8265123229802647207990) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 747672307484622856) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 8560226106682844512324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569869) (lf 131952670539816) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 954876376337989708) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 8117450174931155845132) (lf 1827031) (lf 1827031)) (lf 2105591)) (node (node (lf 100617059377319) (lf 123159664394326) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 12818939916) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 13288128548) (lf 1908841) (lf 1908841)) (lf 3326245))) (node (node (node (lf 11342520455) (lf 3490145) (lf 11342520455) (lf 11342520455)) (node (lf 11289920815357227327522) (lf 8855301938875533361192) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020455122562727954) (lf 12617244732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 107764085456946) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 107212853313564) (lf 14295408773) (lf 14295408773)) (node (lf 1515689) (lf 9298167921729048674362) (lf 1515689) (lf 1515689)) (node (lf 120410684874907) (lf 1044909887320358920) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 115462277578826) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414155484147122316) (lf 12214435894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151776) (lf 9150539936938691559502) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942181) (lf 9932406804) (lf 942181) (lf 942181)) (lf 8658034801)) (node (node (lf 22542605918217) (lf 756690504137375772) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 6375735332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 101166210285606) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 7822284264148849655836) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 936842187357421610) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974507) (lf 7674692304856976687146) (lf 1974507) (lf 1974507))) (node (node (lf 9887797112474035109892) (lf 3408249) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443220117) (lf 9298167911833444024360) (lf 16443220117) (lf 16443220117)) (node (lf 64327135158341) (lf 990900782491205702) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 8117513249515194957880) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805747849) (lf 138551552344140) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029082) (lf 9150566950839874437184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 115457848393736) (lf 68725718556749) (lf 68725718556749)) (lf 114852675792889672658288700)) (node (node (lf 8191210140627507527822) (lf 136352327729216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 860268901815189512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 909818389160312868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 15772115115) (lf 7896134290838605381660) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 778288) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 936852081955274800) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 100060658991158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 1098993770618060882) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 120958896275516) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 10469605404) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 1135020364117164104) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520916) (lf 828739301008605196) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980353213)) (node (node (lf 1400995) (lf 16107044940) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1098983321566609416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 11945787428) (lf 7047274535) (lf 7047274535)) (lf 3326229))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 8264961092519480180776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430990) (lf 12348809272) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175145169) (lf 990906273405468720) (lf 16175145169) (lf 16175145169))) (node (node (lf 10182981046450943836164) (lf 13826023502) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331240) (lf 7822284280641524072506) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1108007568553853078) (lf 9127100424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 134153572876356) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572230805) (lf 102266258800686) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1008922871206674508) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 7674755338759085572108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 81370236092436) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 13959299108) (lf 66527500509225) (lf 66527500509225)) (lf 3309863))) (node (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 1080956277062434856) (lf 12282388627) (lf 12282388627)) (node (lf 118211795902611) (lf 909834889686761540) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 103366441533496) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 837761900606865448) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184553) (lf 954868679756546112) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675162) (lf 8560117987306438590472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 115462680232016) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 581699) (lf 9150593980134220103758) (lf 581699) (lf 581699)) (node (lf 942147) (lf 990873288056373268) (lf 942147) (lf 942147)) (lf 8657969217)) (node (node (lf 57727649128487) (lf 8264898035527627112476) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 108858027065380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621449384) (lf 7674728331454972461094) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 927827290380369948) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300559) (lf 990885382885965866) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072817) (lf 115460130095146) (lf 2072817) (lf 2072817))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 864786791067549742) (lf 134152768077972) (lf 134152768077972)) (node (lf 51132995510293) (lf 13557555274) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 7674728343549600366652) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 828750302433935496) (lf 1008922877850550356) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738222026781) (lf 116553870311496) (lf 35738222026781) (lf 35738222026781)) (node (lf 105180088500219139439820828) (lf 7231790286609372577804) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980599029)) (node (node (lf 6510092321) (lf 14227767368) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 860285394489851912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 882798990016725028) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 1548459) (lf 8043744272225569259548) (lf 1548459) (lf 1548459)) (node (lf 53331750412361) (lf 860288695843356722) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040714415) (lf 909834881834975280) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1135007169977581622) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 15570108511) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 108864805060676) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 102265856147496) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 981902372551442504) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232471708) (lf 7231952416195958210572) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1007735)) (node (node (lf 10773348921001831055364) (lf 119860592590926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 860280996711710732) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 936852081955274788) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 837761894768394280) (lf 35737416622121) (lf 35737416622121)) (node (lf 63227757764691) (lf 1098983324787834936) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 1044950569250865200) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 1116994970222919738) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 91268592222216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 8560226107782356140102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682637) (lf 116559910174766) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862534705) (lf 1117012562409111628) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033)) (lf 1958111)) (node (node (lf 6715398561535624495238) (lf 131956428636256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081294923) (lf 891817739512496148) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 14764703780) (lf 136905372803303) (lf 136905372803303)) (lf 3244331))) (node (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 981877083783921704) (lf 16308920467) (lf 16308920467)) (node (lf 120410953375891) (lf 945863680263340100) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 7748515317645549535288) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 963877534855512118) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 1135012667535720512) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817037) (lf 8560136001704948105224) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 8560280156475442823248) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 12482871354) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8117396136133673811988) (lf 1990885) (lf 1990885)) (lf 17249050849)) (node (node (lf 26940786647049) (lf 6862972507520915324956) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1564708) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266859) (lf 7674755353052736733222) (lf 8255266859) (lf 8255266859)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p27395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f41fe80671d3216b474e87d10aee06fc67a83d90f3220643c98825070a16042be857b07f63ddc748840b163e12e423987db008e012c7c347db837e16b474e857719ea0f643cc88190f262094209881b0f2a1e9479881bf19ea16042bd8e89078a017c6f781fb00d5019e2d68e9d0fa215dc0df8cf507b21e6440d87950f4a20643c9884b0fb6136c2708e950cc211bc00280669063058404e47db8aee16042be83fc8fa3128c24e84971afa3a6474a80c51ec11e662cc85810afa0e5424e84971ee60ff22bbc1bf19ea16b474e8599003a020c6a280270b5e3a041ba83d90aee1f441ca88311ec23a622bbc1bf19ea020c6a280270b3220843ce87cd1b7613161038f18837f1ecc2628e990f3220c40df44c58b5a3a743ed86611d2a1e6400e85810afe3d5c74780831ec213846a2848d006213142bb8e91081a06fa2bbc5ad1d3a198474a84e10aee15cc2cc85810afa0fdc209841b1d120f2c1ca83b11ecb3ce440c4f578b5a1e6462a8c591eae351403f82431eca0a8a7abc407037d1f6e3cc85af1d0206fc4188e990fb63854040808d1f1520c620884051ef91f6e2cc8f831b7638b47ab87cd0f3a20840df85af1d020dd43cc801d002a16b474e85810af61f6c74780831ec235141ca840d07963dac74847db8b323e0c6dd8e2d1eae1f143c9887510621f6c0df85af1d020dd40d6879900ea00542c185810af6315462c840707fe18046a28e910af208ac03f807d0b6a16dc1238e891bde079c1e283c3021e104c0cb83ef0abe068426d845b0c3614ea7b0c5810afe123c24b8f749eaf080478c41bf8b3216b474e87990b5e3a040df87d110421e743e68dbb035a3e0c7bf47d186ea0e4c0188d4500fe3da23ccc7990f6716bc74041bd835a06f23cccf610b5a3a742c0857d1f021f143c9884b0f3200e401d8d451afa101c20884a31d1e3a647ab83fc8f333e043e587990f6636ec01b87d10b5a3a742c18581004602bc7c48d7d094603527c5cd45080e3a3a7c4c0af0f9a1e7441087c50f26212c1ba85ad1d3a166406180c51cd63a54331849708da0e542628f889f033e046dd4f619b7600dc1ba81ad0b5a3a742cc8f8b007635f47c78f609f1736ec01b81ad0fa216b474e85990b0616040118f8b1f1f20843ce87cd1efd3e360a280d69f170dd47b083971afa125c0628e949f1316042bd83cb1f0f0f147444f858342048a3e8c7d11f0716bc6dd80371d011f463e88dbb00a637bc0d7859903e207023e8cdbb008e015474487c50f261f440298def035e16d40f881cb1f0638541248e2c9f07015474485b50f8a1e4c02387cd0f3a208441283770b3216bc1208e811a8a0f2c1da83930826101c79f8e8e9f0300dc2cc8f809eff3dfc0e04f819e323dfe1008e2c9efb3a3c0418d449ef705847bcc03f01393dde209841b1d1216d402583b49ee73a642708e948f2f1b1408782c6837f06fc7478f73103a1e5c3d580831a8a3de403a8094837f3de42cc81bf10421e743e68f769ef300dc6dd4f6787aa3a6a0dfc1bf0b5a3a720dfc3750b320e5c247857f0042007462a8c591ec2125c6be8e95091604fc7bc8e89079a06fc7b34f79804215fc00e848b09b60dd42cc857b00ea00541e1841307d220c43c987c51eef36ec0e1c1ad038506fe1e681bf19e93dce1ba85990afe008400e80831a8a00c41cb848f1ee63a241e58e9b0b523a7424e84971d323dd674a84e109153dce247857f0af6008400e80150786106c1f98e9109160f5474a8e9b092e16a474e4f719062228440c4f6f8c8611527b5ce8908360f0a0dfc13f09b60054006807300ea315462c81170222065c04380851d1e38540df8e810b5e3daa7b6c83111421f127b5c021001a0e720dfc60106f207a420383ed10621e4c3e28dbb006206c42d281be9ed30dd47b08d7d18aa31641c9803100563d9e6a28cf51ecb01f47b1c1170222065a7b0c5a1006a128c1cb4f5f8caa193c3b14f5d893602cc06b4f5b8b46070a7acc6c5021e13527abc4db09c23a541bd8661016611ba7aac0d71ea71f2c7a8c8830f653d3e3e587990f6603527a6c83111421ea27a5c6d90dbe1d8a7a4c04107393d1e31a825a9e8b1fcc45988949e871bfc27b4f418a9615a279fc3810c2602341fd4f3d8e120c5205fc0c1017e065a43dc87b0fa110c631f84309e230d5c12c482b8aa218fc21a415b82aa056c04c8197017e06d404e802302aa056c78847d98aa210c23d0c7a10fb11f5e3eb886510553cee45088309e731e4c4124f37904a21ee450887a896f0df425b4f3591421f6a799c105032d1ff63d087fc90a31e644284f318b6a0ed243ec79510f9209e2d58f2e8fdf1e643f747eb8f2a209a3e9c7d311461faa797c37d073912de2d884b7074109561ab825490731e7441c47dd8fa6228c3ee47ed91421f423efc7ed11261f7a796c109021a008a795c10b020e008a794c10101fe008a1b7c35106dd3c9e2d3865c9e4b017c0f24f238ffe22cc452436386960d8a790ce8109223a5278fc133026e0ff278ec185031605b278dc3cb07b2342a78cc1ad037d2436486845d12153c563a9874d026a0c5a471c8cd1e2a238a4abc26312ad3c5e78c8f171336112c2208b529e3326dc4d389c1888a10e44e04f17888e112421e8b329e2b098c4624f1380ae3c4602d819692cf098c4b34f0f80820e82786c19f06c1) (q (ReplayFast.packedGroup 6 0x1e6e432879a8f5b21943d6485390ca214a442c8871109210e4438842905f221c41748579136215a446c8a9114d216e454885a90eb22cc43a479f91661e7a41ec8b310791ffe45987fe8fe722cc3f9488391062232403c883100d1fee44187fa9093224c4244835912620d23f3c8930fcd1eae44987aa908f228c42347e591461f922bcc8a10af11e46450879090972284425474b91721d2a45ac8bd0e9522c645a874a90f322ec3a54877916e1d2a43ac8b10e9515e643a85788f8721e42bc47c190ee15e20bfc7c102fd1efe3e1817e8f3f1efc0bf40098f3e00223cdc79b00111e463c880088967010c25983a0860b0d341824307869a0c1a263c547098d13262a384c88833152420c43e986f20fa21f6c37907d911be1bd846e9ff3150c2ab45558a8615527f0c19f1fc13f561a98fd4873f0df41cf4f438a9a3d0a1b6c35106d90dc60d583709f87152c7e14fb9836a3ee2787c37d1e1d3e662a78f989f9306dc7e44fbf87063efa7d6c2eb1f593d862e58f609f2b18047ca47db87021f6a3ccc1a50f312c7e1c08b1e873b0df41ce4f4986fa3d227a3c3571e8d3cf61a98f3c84af0d5c12b425d86ae097221ac55108693fde1c08f0e89e71534279439b86fa0e6a1d0c37d07410e661be839887f30e041fc43f787020fda217c551085d10b62a8842c8867154421942c586aa0b12164c35505910b2e1aa82ca890b0e0c242431b86a60c6a18ac35306290c4e1a9831283cb06d40f241e1836a07820f3c1b503cd12361c1848c890f0e0c24341df836a077a1e2c37f078913662a784d889af153c26b44d58a9e1352161c35505850b1e1aa82c6850706e4141423b836e08ea1e3c37f078d0f0e1bf83c2877f0dfc1df43c186fe0f021fdc38107f50ff61c083fc89170e0c24544d18a9e1342269c54f09a50dae1a8836a86d30d441b445658a96159227dc54d09f513de2a684f689eb153427a44f98a9a13e278fc3811e3d158e2a585628ac3152c2b045678a96159a7fac2e71fc53e0e0d18f829eb3153c7ac479786aa1e5a020c041104d12de02184b69fe718d432e4ff180ae078a12cc1df03ca171412c4fef806a0e5242cc87110b11fde44d87f69fdb015c0cb4feb845e0c4a7f4c0b11f1d3f9e0dc87010df60a0a7f2c0a70146008a1cac37507293f8e1aa86bb02060b1a7f0c5430ef2155a7efc52f0ac93d5e2248f569fbb3f7424d84971b053f766c684a31da13f6e37f852d0e7112261c184889fb3066c18f812b02a13f5e2d385f28f7b205c3de4fd58e020c522adc5430ab50e7e01e839e9fa717042f94fd18c6218bc2cb4fcf86aa040c1614fcd90d6226644d88989f1f0dd401a80d51f1e0e52244c67709113f2e1c1837d097d3986099809902cd35ee7248d7b09323982244c0cf09113f261c086130b2d3f1e2a581a90efe159218bc353062d3f160c08189023d3f0e0d485648fc720243f14fc19f6a06840c4816a9f7f03142454fbd9f6e3ee27ddcddd092237227dcc05303c93ede2e485c50ec509c60d982709f6b068408f4fb387060314244436d8f020db27d8c38309111e9e43287a69f5f06d42e081e09f5b0d440d3833906d90c661a983189f570d4c380831884b70d5c12d4fa98b3a17727d3c1b100ee089a7d2c2571f4718f431c85969f4306c403b822c9f3f3e7c76a83d31d7d3e7e1ec83cd1dc90dc63c683709f3b0f642ce83949d8f103c20684031d8d3e6e3aa874d0ddd3e6608284d49f2f06040c481209f2b06c403d822c904321944104f93830206240934f91816600cc24d8f4f1eb51ed643287b49f1f208c3dbc8090f6d3e2e2c285870e1921be2e5886e9f13169c2e086fc9f0f1e340d5836e9f070cfc3c0836e9f031db41b0415b8132056c02b80229eff3cd43e24f7d8dfa1dec3b145698f1a15a27bbc6dd0dca1d8a7bac07b04553dce118823307f91fa645087e89ed7098413289588ad3152c0d585688253165c3468622824b04940c1812885670d3c1594f6980560e4a7b0c2b910dd3d5e22189ac8f7321a445487b89e4b041409346fd8dfa1bec2cb41e3836a078a58fc08307f521be0da8f24904b0d441b8412d825a137a218c551015610c23edc08307f91f4630785968f3b150c0cf879d0ab21ece40987a590e221ba3cec19f06c91e662a585310ac90e76021839c82e31a6c39c416f82de06040b841c18b3e07023cacf190f2701a4378c7c70aef228c3d2406780ce169c74d41bf80720272033c599037e33d42bb8dbb035a081c0338def0b5e3a040e083d90f8e1e543d286f080cf16bc033467d828a14f2033c1bf19ea36ec10381ad0aee16640e08793037e33d474083d90b5a15dc0338e8f06f23a742cc87cd0f3a20841c98395080e101424784a3092e19f46a28e991afa3a540b084cd024e06a4310853e8f2706fc67a8e8107b216b42bb80671d1e0de474e85990b0215fc33e805f0f261f343ce8821072a123c25184971afa3a547c484888f2706fc67a8dbb040e06b42bb8599038119f60df8cf51b76081c2bb85990f321e4c33e4799835a1f140e0467d837e33d4744804b0b6a173c74083d90b5a36ec10381ad0dda15dc0338e8f06f23a742cc882510ea3cc420984151d22115430d822314e629ec53c83e10cfa15e2378c1fb009201a2376c6f10e9e1bb22bbc0291b75019e03383750f65019e3d985770b02) (ReplayFast.packedGroup 6 0x214c3e64bbf97a62ee45e48bc317962e545dd8bbf06ee06cc058804b00f6070488bc79b0f9917de2fb89c113494456141829ea2270d541ab91118b96017c0f3510f98aa33043678cbca21b00540f347db8c0e1f6a885c5ab0739442600a809ca20f41bc0e143b18b6a0ec2882c4e10fb5440e02a83c4a2033d3c0e150fd8b6243f287fc7cb11061a0a87ec4b11e1d43ee1a9835521f3033c33b8282a1ef181c31140038002000c11687df04e51eae3d587c8a1eb00cc879c0d51ea60702878c03321df03547a98f18a1db0f2c2da8fa8a1d716fc1e250e98ea61d7437550e783861a1c872c8830f95438e01e8f2e873f16ac1cf50e18cd63efa86fc35506ae41b602981de90eb1144836434d869a1bdc43a50dda06e3c6286dc1b7036a095a86cc78b2059417633a905ca1af1bdc38c50d584fe0344335829ea10f008c7f29086a1a700cc0dd50d18b623d22867cf1104b608cc0e98596a19b3d040c287d8a197182431150c9831213ea863c105024143160d38368a18700a410185a30f2943063788f18a12b1dac84a50bf8f0a1baa85ec12b0dee0c1221dc4ff07be10ec775436f8f0a11547a0433b86760dba810c6b301fa0ad2669c2f719a521b628e886c9b7b1f3c3e14ce5840636c2176c2ed19a71e1c412486d864640823a2c74510da36f40ff8e3090db08341038da48e8b339467b820119a5191e435886d1132221436b87450c8d3cae795802304ee0b1a85dcf2d09ad42e60a6814f1a4542de08784d8a16b1abc36a50b3819a03240cb4a458a22144c27f8a44a16311cc26850afa04a040c1458122a15b1444289850b147942ae09a832d02cd42a60d285310ac5429e1a98135032d3c9e3a687050e123c9c2cb50a58c7e02ac2195007833e401a2fbc43b088a26722fac5f50af617da851c63f1fbe02ac12d888703a2074c1e28434a143029c0ed825a81df037c0778022a13f11cc26a509d88aa423e31f908ea13709540c882caa1331e342b247bb8f76054284bc10f09ad42567fc8f750e2d3e063b58f80a1273f9412d509187060e0427a508f8156096a7b4cf69024e04940778f289ed301bc0388f291ed2008a846c13b032d422e3a6875109f242260c587d88f771eec401502182561bdc8108152a10f08c47885085831613e2841c191059142062398f589fbf02ac7ef507f812a1ebe3d788228acf06942b3505f86a6417a83ec03b00a2008a83dcebb1b02128c75050799eea3fe283bc03d073541d62e383c4a0e7153409b8196a0e304dc293816ca00b067c8024cdd9a2a33540f88cdc90b7216c43448138f76204a837d037072940563bf9014a0db1e247a050438c66410a835c0db02cd40263bf9008860f04ac1835069826204cc0115067820a135a183c323060d20fe42d883ea0cb06840758f9702cd418e35e8762a0c30f7c3168416a0bf1c1418b905d8ce21d8a82dc1a320b31e2c1b750578bba415643e87c69e3f3c7c21a505390261e942ad50518062025a827c709063141363c887c503853eae117902303163eaa1b1c3250eda0d8a825c5150ed61562824c22f0e9a1d4418c818b2045411e811875706310c1e37b83068acf1e242b350458b620e82799c54f1e65410e3c5865ca0831c6481fc88d101920be417886ca07b039c06d8022a077073c16481911e8d40e60388124a06f1f3c41150358a4a1592819c6f907be137a818cf2b059140be38584faa05b069c815c2f5104940a630e8596a04f13ec27c84730a7d409608182c6a04708bc78850218e32407e3de88aea03b06140c88120a037040c164501980a6078a7c0cf810ab1405e2d78398a02b06942998566a02716fc2165011834a3d02807c13709f122b62e583c490132024456500d834203ac0b4500b8eee0d8a804c5331ff9401e3bc8362a00b1de41b190038f661562800c10302453ffe442864c911720544454ffd834a15927fdc05100e522263d288889fd718d47884fdf8c7e3c427dec5c11f713e962df85f29af73f746bd4f9d8b560e6240fc851103d3e462038dc69f1306440934f818e323dd6446886886e30d441b84f73814a065a3f1c7e30f853da606f812280a3013c02881969eb7069c4124f3182fe21e2096c6f502593c36319865c917b18d412b4873900a21ca0adc03f02b504a62d6812884b306d412c48bb86ae3e9245cc1b51f79155e3b885568f3b0d2c3ce48b786a63faa459c54b1fbd22a60158f9c914f06d47c448a386963e02450c1ad1f21226e1ba8f68912718047ba488787023dca096c545025921c61bb8f3090cb00cc7ad485f8b46070a0e0c1ad0381205e01c807282e31dec0b8426d836609b20ddc1ad03750d961a58364845306c4114422d836208b2115c1b104550fbe1bc83ee8ab3150c2ac43b186ee0ec21dbc377076d0ad61a782b4839b06bc0e641c9835e07220e5c1af03950fae1bc83ea856f0d3c15b42b1869e0ac2113c1b1044d09ce0d9827284df06cc137446d86963c321b0c34b06c10e4e1ba839287230dd41c8439786ea0e5a1bdc37b08d90ece1bb83b2876b0ddc1da43b986ee0ee2234c37b08d111c61bd847088d70dec23544df8a8a137a20bc549082d1efe40b87be902b205c40a4805902e20123fcc8170ff105fe438817e8f7721c43dd484590e22112404c87110bd002640480088f9f20243e747af90121eba3f8c8090fe1))) (q (q (ReplayFast.packedGroup 6 0xdc05a81af10be1c443e28f35186a0924550889318b6313c5c8c16101060272550c0b506ae0d441ad824901e22a823cdc037016a33143cd8c73184207b478c87c90fce17b43218c3d06b6099e12482668f4f0d4c1ab91208bb343ec147806b2282197c3438cc080d7330424b8cac808f43ec05a81f1008e00dc2ec828f2282197c14381c10f9a1f2c3e387a7110621f45c88ba100920f640354b91816a16dc2e78b9117652e865d58bb7191a125c3434b918796173c05a81c504362e425cdc6cf0d0d2e4601d807300aa324a2eccbe5008e00dc05a81f1038243ec2ec8cac9153086c03945d98f9a1ed4059849901a9011e05a81f1037a2f1c3e287c90f8e3cd43f687e710fa22a45d18039016a16dc0f8887118222e442ec8c25016a16dc0f882490396099c0e4804705a201cc1778c48972321c460880b50b6e07c40d78643184a19141248c7b0396224c0268c7718ea106c22a48a98f8a1fb45e380b50b6e07c402481cb10e230441248c2490e30d4c1ab860922411ea62da85da87d71ea479d83ea8ff319ac7d8479b98be0a3c61f46cd86a60d5c1bb46cb9e3240dc1c943b7879a0f5c64740b598160edc05a467f8b1a08ea313c0b306a60d5487d82830cda32da1dbc35506ae3ebc109821506e90dde122860904750dd60c98187024d03ee32b85ec816b0ddc05a80fb0b3e16745f940fb990e169460240b5997a302c1bb8bff22261d4c1aa875d06ae02d436483750dd216b434e83b701f631d43cd8ba707a616145d1805303cd03ee1db911306aa0d5c01b8f19224e1f1c43e862700c603ec2d9822303c1189e889835506ae44745d285d900a6190c0f385dd8b0a188a1dbc1e9040a081c86f8ba086eb302c1bb83750d92444c1aa835722520bc40f085b3076e03ec1038bae81f700dc07d43b786ae302c1aa82f103c215ec8948377222631d46458ba30d3a081c1e9879a86eb1b24889875306aa1d741ab867b0dd244a417881e10b660dd463a8ba3040e0f4c2ee4375a22600dc43880fb9e32449c3e38ba510fa0f647d440b598162ffc0d680fb076e0dd401b88711e321f143e687c70fd21e9c410887d17360f6444d88a90946313464b8fa90bb61b2c366867f0af2189c89682cd1816444c1a48b9117922f7c60a8287052217fc6208c65116a0bfc3fc827304de02d415a4c9786aa0d5c2d982ef03c131361ec911306aa0d5c64b85b30b6a079c62680472185325e1ec867b1767443c7d44b9b97fe00dc4388f190f8e21f433d911306aa0d5c88e8baf00a644a40f3857b0b0a161c5d98b9b0c862e7e1a18622973717642ed86cf07963132438c03706ea06b41a9835506ae07a410381df03c2437c891911d002a16145cf823b0cc62e6c0e187c51e7215e4300887097670a8c8a0829a974f444c63a85b5037a188c3e3864310b321f42ec40fb98160ddc07d8c8122262e9a07dcbff01f6123c42c8b97806e441a44ec8230f9e070a42cc3771816322c2d686a70f3607a410390df17451e6e605911306ee31d42da835506ae06f43e687c70f4e21f42ed86430c4616140f3804700a62e8c014806881f7302c1bb8bff0f3603ec44088458f9e06f23cdc35506ae07a4102820703c2437c8918ba1176e15ec2c38ba3173e0a543558b970e6202c45d9849f1f1d03ee07d83b6898f16b435583e38b1a188a1dbc377190103ee6058bff222600dc78c87cd0f9620844038395072603ec64c8bc9182a0edc5ef828f052e44d46208c65192e0bfc28c851706510ede2d68499093e324464b866b225d03ee6058bff006e3c643e6882107260e543e28f3906ea06b41aa83570b6a449c2ed86432276034c24c849f22660b3489480fb008e012c0f38bb7176615ec2c287310c4503ee3b783b5076e18a421e86af216a227442c8845098e05ec07d841707c61e6a899c64318160d541ab91330af61614311834305460a6439890fb196144ee6058bff006e3c643e6882107260e543d387c51e7244b45f2913b22520a545db513b8c860d541ab913b00a6079c2bd85850c460d0c1aa835700a6079c2c39141053644d4889913d197145061a98355227f030c141513d8922064c3ae84d71f6632b289dcbb7226a2ecc202822310e144e6388868895930b3c56451378c0e2c7a89ac5ad06aa0d5c14a87310d56161c899c1e103ce014c11151318b5a44be39886aa9fd3128c7f45127806e449c78c512d809601aa646cbb70d9e2e825e4c24122362f242038c8ca25719ac06284af1f6144a610890dea24f1f1c43e90ec82cb059404e5125a0de3c62891c35306aa0d5c0ef81e1002e415a890c0810475447e03b8094974f0f2c6494871a2260d541ab81df03c2437c02380150b0a2e945d383fb0796104c438511da2260d541ab85b30b6a079c0298ba4a2370d4c1ab91198c26023411d43778b5e0dda5cad0550bb517762ee88810f9e2f4a1bbc37717292f0e30083ea972b438c5d743779816018c889835306aa0d5c1ce8f491e5e002c006800f004a077c0f381e90b0a161c2e0823b05062e5465e8c9317fe2f9460d8c4506ee012c0d6859f00ee02c45e151179312257413189b6a1e716141fd50578b0e0a0a7b7c59f20ae07025e9c02903812efe05890f29777104c7b74b9586a60d5c11d8bd317922e545dd8bbf07a6012c1fd81c108262f2e3e28f3910e12f0e88b8f1890a7) (ReplayFast.packedGroup 6 0x7fc0364bdb805e2f6a2abc7670aad2efe0198bbea15f0b7c85748b9a1be22e2686c5bb1a1915ce2d28572a24300bc78c511d80663c62639c03118e533362ce8ccc97e700b45f94c6180623182830c0a120c140ce0979032a22716948894ce5821633925eac10317a9227601b889ca17b0c8c85e436383360d8a838c1a520e1412e0ce904a9e4b06a479248938efe22ca0d8c1b1112511b63bc846ca1c312bc8704fad8f023eb2889c037072523b6190832511d9441e2d2849f0ae543be3a281fd04163362872c4e107f932de2ce8037196d425e3629096a1bb16ec2de8762844f07b411350c38b56438a19dc1a30675430629590c085671ac415950c188e642d285bc01d001e057c04e50b5826e13da84cc1a50ac542362c485810bd93ffe02e83c09d833b041eb83d11d7d3b0668583c91a093af60c4818302d1343630185a70b2d34262e183c2938301640cb443f938226d421f89ac9a0f341c2258445136d341e4ef8447136933960ea82c8841f08241078ce49a0334046838ec107a63432683cd011a12340c1e78d069a0334047608ebd1a1934066848d009d7b3b041ed8ebc9dbf0b8417881e09a1b34347674ec187ae0f641e68ede9a1b0f6c1e88ec09a13343468a83cb1a1134361ea83c91a193f6e0f790c100c92e7605a81ef03d62e727e6c6370b2d3ea63ab87d88f3b1de43ce4f8d835642627bfc08b09d20ff22b9c0370ae53d763bd86e68a9b15348464c318f0e30c27aac6a30dd93d4e179812282a706740a94f4f8cc609c2666c3cb1fdd2196335848c8aef06b44328f7f112513162cf8207225a15dc3e384c4998b3d4c6624cc7a1ca3c62662c03301a932de1028f18996b08447dc4cb1806e44925aac491080a2d52651c5af1e9132660a780968f7b1ef445a4c97817a09ca649c7e904dd32462db804903f6072a3d7c7af0725323e2a5855108a53236021839a99171b4444c8876990f01342dc83b498f743048964c778a9e154461f4c758b5e12ca639c407072d31ae44c86d698cb00dc86e839698c310441cb4c5f81ea05aa62ec2c7059209e40eb8596902320441b24c5b82e6156a408cfff102101b601390c100d9313e005857b1e5d313612481ca989303142434c418c0e0fda61fc055078130f63b5871c98731c2c0a083189863069c17c8824984b06d410d48ad80be22b22abc5430a1a1a042ab8fcd0da930163c186ee97ab0b941644bc797aa2f1c4508c04984701340e54c218be217cc3198f76982b195c31185850c0a180c7bb80fa982316fc1e14c0b81ae11bc42587b0980b00f40218ccc97e705247ae4bdf8dfe13ca5aac4dd16a92f6e0a48f5503852f6630383fa97ab00f466b4bd3835a21925e6c61307f92f2682a8f18978f00f468e4bc58a6e14fc5e0c13709f52ee63b98f30976f081c5e94bb38b6a0f4c02583b497570ae40f24ba78d8a42da5d1c57d0af6106c1e18ba1802a0fea44ec02f0052331a438c235027a0c4a136c0bd04e607240e14003800615bc0de87c51e6a1fa4136400384de000c3f787cb03751f8601982ff016208b43f08f350fde1f1413987e78ade070a3e9c1eb1e311f262708fbe84db09bc1368575000e08b23cdc1450da917662d186631e3209c40e4c7e90f89036606c87c51e3215bc2b582710fa6072206cc7ed0fd203620d7c1af04862f3a2b9c89d072d08a605e822884cf169401b81c28453199423741af98da2f3c5ff8047035e3202113c2a705b106be62280370b4a070c3e287e91e6a099c0d7887117b106be17f81af0452089c2ba800704e506be0d780b484cf00dc2d281c30f8a1fa479a80b50162099c17f82730aea08a41248c3484cf21c460d41af84922f6a0a2c815113d03660e4857304e1011e0238bfe80d71fb40e54047808e16946404047a1f602d4023806b190200dc06c8bcd177202cc24c814517aa0a243e48bc4828b3204035804701b22ee487d8bcd006e099c05a81eb1781036687d80b517ca036465a8145035e07ac61c41af806e099a0a2d0fb196a12640598037016a331414487c918b9036605a80d90d9206bc0a281eb0bb20a2461e4145a1f61f9c313803706a60d5478c87cd0f6a035c0a287a7050619b466041af806e43ec1a98355094606bc78c87cd0f961ed444186870cbe0a0c0578f8d0f4d06be01b80b5035e07ac3cd886481b343ec06c848f0932127c2518cb7196216a4336912e81b303645d0867b04860a8a5d0c5d9006e189c87747a7801e007404e45d98bb202d206cc7a7006e43ec1a9835501b2197c3308283001e02bc00b8ba103d243ba5d0c037016a03547a880730f962eac550c1ef1e31036601b90fb016a2a8414280d903d6228461840d986a60d4478c82670f9a1f2c63587b5110603643448323064a296a550c03721f607a410b8f1904ce1f345d58821072a0f5c1e68ca3192216fc07d47e7893232b23e4c1ed21dd189e05786268f4f0a24660426784ce3c6207dc5a701f51e6e6188267893602cc7a7406b808e02d414791410b1a15fc143828b00d62f1c624803f03da06f43e287c91e6a1f9c61287a71822318405a81af0ea609241ad889304ce31dc32187db0106188c7ed809c80d70a1c05a803700d622443e78f190bb307ac0f68c2280d72f3c1458287228215fc2c68587051e43ec135806b0bb21b243d3879b183631b432f8689007e)) (q (ReplayFast.packedGroup 6 0x414c037903d0245414e04d8c2501323ca43b0875f2405054e2a9921320a61d44816855505de481c048915d132a24e4168835b12aa47244c189b70a26054a8aed2070aa6263c3a8902d230e116c8ae50538aa6414c909c751205a341c8c350538ea240b42aa82ef131e484c4ca893920a60c7c90691c91305484e903898f05de154c3a8902d230e116c2e88e9292d325a44cc52118c06483e3108596a41b088c10d80532341482e4468712a407480c7da8221002e056a904c223043601bc0f35207931e1d44816896711ce3fb63ad82ef2316086c612806f2342464c30e8fd09dbb1d843af8edd1fda079a902cf29024d480e04c903d1f694806131892ea3ff033c24551fd8bee10fc4cd5115865644528fdc34123f303a415151c98eae1d6c195827523920c5a8b2c6b105a231aa4bbc04d22c925564b5895512ed47de46e88df1fa147d6470826311952556131895492d325a413189e69dcf0f3477351f3a0ce10847a05187930e47cc4d3498f8c9e47524b0c98f12c127468c389de931f263c13189d0a3e7098c4ad496792ce27922aac19f0aa925ce3578972a30f258c131899292cf259c4cb510999ae0f446e74e1d8022007c04e45779bae461c70e8ee91b1615dc77e4c978016442220cc663192d02860508418a3e30d04122506b868241aa8c0c7570eb646028f7c3cb0f51054e0958152a3db3a2474d83cb1d0141e628a9078a3d70cac13a8870a3d31cc426351e78b5a188a8f2c77706c1459e163821105950f760449166856b0ad41ee51e3806e00cc6c151e18ee60d828efcd471d56101c7504a09864228228eec5c3078d31ae3b98c6a8bb300a42ec423d8eae08f418b9166a3b7012c3cac0290f293b7602d91a09bfb012c0248dfc9a173b748ed83db079e342a8edcd1b07a23b9276ecd111dba0f4c77d4f2b99ca3caa710ce210492382a8ecceb91d420f6467e51678c1a08ea760cec122ce34428ebcd111d960f6477d4b1b8b5646a256cc5c3077d286658d8a1906462b6285dd1992175471e33691c696971dcc3bb8b4a96ab3ba47658ef716aa3be28eac5a72351472e28e850916b921063b087570ebe1d4442051a18ec21d5c3af87512395452630583fa98b7066c8d048418446087417291ca88331abc1d28419108220f442b886718b645228e9c7610ebe474603f807d032d473e005800d0159473602c83c282f71abc1d2817b0991472e7db81e6a35b1abc8d64fc1834203a41778fc102d601c403781310266008c0dc8298a393062416351c7a32e12fa791cf2321ad471619c8f86a25314bc7c6432d865a09f4894509b836e06d40dc909aa3871d6c6728797021e34248cb84d8a25f16ec2f84f459e8a44ba8e0c2eb06e146fe0da8218a37b0b7c8c951a588fa19e2451c1ff19bd05160cd8325114605148d251bb830613528dcc2c7058a042c0f1447588ea135280fc51b203d46de07481249e8706247a151b58a4615928d9c135065a46c613a8316a35f06d40dc82c4a35b0d3437b8323114a1c5a8d5c5bb0bdd1eee28d90bd064604ac3dd51a98b7617b27e6c63b1f99469e13e8316a34b1d9c34086d4a34746642cb41ab8356334a8d0c5190ede1a04192871d207e0d828cfd067224e3c92030c1d100c146760788124a3371354268810d078546661c1837f09a1465e0dc83830cee165a13cc279058d465617986eaa32709e48124e0d9d3608046dd47dd8fba08040f58e0ca32311d47cc50efa1de08243a2518f85f630128c6c6511e81462e1778222a31302b40cb4555833a24ca0a9c1530aa945ae26b916b09a1461e70282491c39461677d8ecb07963b728c1d033107f20fc830518189f6062426c501f8e2e054680f8150a0f341e486b4ce1840207ac670517f8d9e3bea743ce931d0e0f2c73e517d83fe37826cec20d03ea07fc6ce517b8a5a403a8bcc01d002e02b282dc2750f2d0cde19b905a987b41e461e517785d63d6a3dcc1cf0435054e3dc8152a2eb1dac2868ff8a2e709d41505171830213da8b7c515064a450a8b6c52f098545ae084848aa2d3360c6c383cb1b2134560e782dd0435335668a820d0402335268acddb03fe3452801c779200611b27cfc7750ab505ee0bd84189e373e7c78d51679dba0f3476551658b720ee28b1c1410272122a8a2d1451e311e4e0148bb707a6012c3c94bc997921ea28b0c10f0591457e01b8f1880d701ac3e246cb806e1b2a8a2d1450f89308e2dc8c22a2bb174477d515b83360c944515159805e447c8abc7ab1e31455621b8f40a2a70f0c0538254a2a3016c0f2514f8a463e328a6ccd71bae0f5c6e44cd980be078a667cccf03ee336215ec05b0579324666b81f51b3521ee2db8c9110f6176a2abc6b10aad3c6e68d8f1b1a0931ae1b08c6b101d452e3a8875b0ddd1f766f081f71b35072e3ee81ca857b0af40f250218fee4082417c1a91e810ad6417855a82e7225444f87f3102a0ad40b98360a2930e942645147833e414a8a2cf350361450e7f087b308d9414e3bc905308d944f6859848ca2771d443ad86e6a26b03c41515133839e2f52897c6b10dad44b602a8c10a25304d418b512780aa0f0a892c0d7000e025a5d5c57f0af60ae45d580170505437e09880d082b706d40ad4fdb80523f6a136c66504d9421e86d9086a19f3e8c8674f278eae3c9a5cdc59b1735326603b8c9880db) (ReplayFast.packedGroup 6 0x212440e52438cd2199c3b14c5981c203cc7f24aeb970e0c845754c5598b231540cb52418b4e17b291fc6b70d6a165a907c619241d48f674a8e9d092e3a0291dc2f305de17d291cc52f0ac148de17d821aa46b114431987890cb948ce1f98434803f007c1fe4f5d8d1a3d72918c4cd00ba0f12917cced1cca0f64721522d84c6253a915c1df14dd48a62e38762a44f43742f652258b820862773ced71dce3472131c94104c624ea56cc8ad04b618fc56c52238f0a1592099c0e701b60d5c7f28197026640f2910d0db00463f94029825aa43f06d412e521d80220064039406180de0182432c4c310ca12ea90dc34101d205ba326c76f0c9943562c9859521aa008a90cc66b0909485e2c385ec8daf174436b52158b0e473202cc3c500b21f6272fc05500e535e672f8e47093235e2909c60f07ed48462f285df0df948360d492078f0a3d02901c5eb24031e0c32e46f18b4a126405990f080cb1bc403251d58b7e17c28bdc32113d545862d786229e570dfc8ea4a5b93da29c41918a5a94970c845254e87894641ba66ccb4915f20c945134c219c8e34f42038e52982b3a1c7958e8507923a2a23ac6bd08e909e635f8278916706a44594b058d7e46f2196c70506592bf637f917a95871b148b04abd8b963362558c5a718292abe2a88c2094ab29545588aaf16092ac616782d515852abe1698ab094a7294c55e82d305aa2aba55ecabd059e2bf28ffc4211a1147de327915c94a309941318a50a3e737e40f68dc8a3ab170c2cb4ef19da6359c2038ef09c7f102c2008e3ea3a7390c72a83c91c95472653b8a75089229ca8c4cecb201710446af427d84fa3e8a6ceceb907aa3a82553cea1154e1b2c6e04d5780aa3422695cdd71c0a07c477d4d299abe3ba42038eca95f736ac8378e40954f3ae46f981f11b812a766d68e6503e237aa527ca4f153a2a9c12f8afa953b09841328a9c9553097c5544ce18b5e438a667c05323852c660c484f695a310146ab4ab59a560ffc6944a6d94da0b3c16a8ad0952b17140f047e38c021f8c0d84a6f999e4622529ca6714f20b445294a6394c629ba52aca8514d20b4452a46418b861084320464b8c96402a536cb1905a62ad252bca6d14ae0b4454a488b833e06744f6464b9116192a5e1c07b1785333e6ce8ce1199d1bc637881baa0df099c2d2803720dd3e3e05984991f1d40de133903722250ae615182b90541470e2e281e299df390c73384a31ae93346677820519a1468e3308688a32733b46f5919183de36b28c6ce4b1c860f34676502da05a39528c4cced1cca07ec6f5515d8b7644562d385f094c7298c18f89f89fb73f6c6758e5907b239027edcfdb07aa0f6c6744fdb99de0f5c7234d9980923f6a527ca4f14ce098c53b4a6199da36b41038e64924f33d46dd81ef1bdd244e53689f7063e2982225c927088a112c4894927921e111c4934cdd9b323372703cdef1d3607ec67a4b698bae17545b44d999c0e07ec1038d989c0f376c0f78e06a05b33b41eb8e42a00f19dc8ff47ab8f5606ea7f6ce4b1c860f2c7324f7383364592795ce8707aa0f3c73c464d8ba21932365c5a50d950ac635882b098bb1a74151464b8eee192a3d9ce2d1cca1b3c733455b833e1de42ad87b3200d2f563bb86491116402a579c2dd235e3172526c0cf097d0cc6117813506620c62404c5051011054637b812b02a109f61a1822f04fa3f520a8c1510e3124e614182a091cf18f434a921091af094c10c4873a09621cc18348c5a13e14ea140c28106420c945084281949a0c7c5794153a22a0a8a050c751014206a48c68751205a02840d488c502060b943ad9025235e180c5ea81d70c82238c67291d50c620a041ee8153215e09123afc1a90ea21d6c8f942818ec21d7c1408023027a3dca462c0a103521d448c68f2a8c6301c4111447988f214fa050cfed0c3a193c31986310c0618943ad82ef1272464c8d791f71fa2470c8fe88e711ae231446c88d10ee20282746c4071d193fb63a8902d1fda237c795875b17aa075c17291af12ce27443b888e30c06464c908859712d216b48fd85551262210483c4fed9e560b948e44f2ba3aa24e6177920c8c1b46448d1408f831206440478f288c17182c20e83f687bb1d843af860d04760f740428196926324c449c49838d02143484a48df91be260a791c5271ff920263b683212066202486b4edd836e09124abc0f502dd24c6900893291bf255c4bd4841926224cc191897a8acf3c8c183417b8a5e1ce20a9c75b1e5618cc0a981a11fda05ec172810319ca45740ac86510acd05ee7f6815303420264795898f0ca2159c906815902f5054e4c7884103523cac0a988de9083263c42080211db93fb60a9898f1e56237e46f8feca2ff14148c1500f8a4e403a8aec7610ebe474c8c4493186420c944984841992e210404e4f2b931e1d4481688e302a627440d48edc908301c44204edd8eb60bbc8c58c25241a00e408191d31e5520f641e898c93933a448bf8efc907b2724131895e8c5f180c31141538ea240b40a9417b85ca18cc31887610ebe3b7410e806f022a46220a9c1530c66154c8fe82ef02a6481c4c787711fda05ec466819f0ab505ee433883d10d6215c31986310c5e18947f6920d0b02235c46891c302f62362829c45b1d25054e4c782ef184a1d4481688e302a6026c04c81a11e52)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc3e8866b0eb6466431b863b089e165a3e8c75b230213542128fa8889f18cc21b844f0ac21494317444f8c66150c1c8444d8e061d8c3ec86bd07e2165a000ccd3086e20bc21b87d119a611343a789c7089e1dfc3c487850002330c2a48b35165a2c8465f9211225a46ea596cb2d16da111c5a74b35886e1f44669844d0e9e2cd44e3c523213e060c2b1444f886e113c3e8844d0e9e46644e98cd30f121e144e349d38b0e162c1dd90c8938f17b47b8444d99a6151c22689c70f0a274a4e3ccd3103f10dc417444d99a61f442278cc30a92151c21b9279138e1a0440f85611e8214940c28b73089a1f6240fccc3138e334c2a3877f103d11362269274938f15242a389bd19a61f442278437138e148c4ec856121161e2487b49c78a8e271a93cccd30fa2330c2a384370ea215842928523138e207e364881e889b123c1d08043089a32ec2708be7093632ba09dc13b004549d66418497093a32bc2708cbaa4730bcc09251958ef64652669c44f0a92150c6698b33247248448718c9507a22ec2922c47d24e948e69229238a4eb1af48cd5245800249d291cc5430a92334c599844f0786449c9224cd38a86334c4d250c99f9a10b421983f10322494c2cb4cd3a1921f444118473089e334c1cc921199060f2464a4cd3a1921f44411847d08e60e0c22785430776334c1f883990b2e48e44874cd3904643243e88473089e0e647b884370862208c1dd90c909961f441c1844f0a82150c5c98c8307ae2ec493c87d9030a334c93e88dd0e0648443b1527d8f0617ac3b1921d0e05334e2a185ed0be230dc66989d0a4f31d44319912f2352085c37550c9a192208a93ac5bf197d49160058f2f2377320c1eb8bb09f5306240c88fa909f543263e88437230246ec3ad8757084a432426a5239923a0e1c64151bb820a46ea908c44f0caa17b28ddc43723021f4426a8755084e1f647b884372302113c26a87d107e20dfc2a188dd0049109e0c5842709f5460626984d103221d6c2194b758a8a150c2a48b750c6646a465f47d1977a1f444e6c5450a8e2732820d2070d7246ea3e8c7d123023e621b0d04106c1460621b874f105d204e4098360803f007c2cb5089886e40be3bf882e93b31dfc91c47d1977a15143e8878913b13dc60008cbe8fa32ef48178437089e15147a089d9030e3dc431987d90866150492783830a8a151c46d89cd09960eec3e88762a10b18cc90887629ee315242a289be93b3268c7b889d8a05f10dc0c28f4117c71e242a28be3134615147b8c44713652f8e2a289d8977b150c2a289d6972f062c27d4b37885a10bc3ab908489eb13cc27a875721112cd62278398964705048174b21966a1a0459b49d5a30210b2381c7030e0e165a423c5a309261c448d1483380860e82411c5470a86273a40fc9d50d02274a40dcb4310332d742238b888c8b022c1fe444b8eb6109426c43918896241a012c5bd0d7a165a000c001004a0e422ccc7850ac10e462278f4917a100960008025089e438a012c001089e0e74591800119860e442cc848f176232ec60084a5176e00946574599a02e00021c8c4fd081e0e4480b444d89422f9a1c8c39109790e4e3038596872315142a38b20804b214c93b40019646320c661859b000232841c8840d08162f4404180250726128c0008ca1010600943038cbb1ef62f8a1c9c393172e300a1c9c607220a2e5c5fe40258b36207c0128037006a300c4188bd68723330c0008ca10c0e0e4c01b80310b3615242a18bef177a1914226884710360e444118497220a2ff21c9ccc30b3615242a183931036211c2cc844c8003166c2a4854307fe3dc412080010726206440d8f3b108e444c2268645181d00061ff85490a8a150c000803707d22fbc4198645108e11327b8c59b07fe2f44018926b1ee20e4a889c5490a8a01ec30083ee9647113c1ea83db1906438c5d8444f8b5e113a590cb2108e62c8a3e4c5272131113e6419279089e1f242058cba9047444c1c8849d18051f2693a8c01248a16663228c36889f30046619275089e208c1ff8599006e207c2bf857d172e128c5e887c917c5208e2cc803710460e4a227d275081a113a935c5490a8a49aa5f1cbe1220a2f8a411c8230f9e099a93dc49d19753efe2548fbe8f93123c24e8cbb195e1f2465052798b4e32fa40fc497072a207c93bc5450a8e198423452758b4e49ce64183d5197d49c60418022a4df01f404187d8876315242a383b0a4db081488e526b80f20fa2934c1e900e5147e0a5851e88d715142a380b308d521861f48f3b10c1499e0628022a4cb1e242b0481d8d723e62227c5490a86444c40e844ea48b15242a1924484e31994138526385fe09247d3448789ca122c24386bd20cd498624885728fa716943e9525f88361f8a649c7851f85000e0f682a70376000c3e285751925400e0cf9002a4bb1a3434c8fcca4b70d5435d8762a4b3071412d50298c2e40a2901c63524052f360468bcc8fc7017c3f152578352158a92ac5e50bbe165a789cf1303cd35566a68d55079635a254ec7370ac91f8e2e583c2836706cc33183790b6a1f8a3eec7dd1539494e36084d6a4a316142be85f2a1cf168c873524f8ce619bc3b1524d8d7a1d8c33984d8a49716bc797524997b23cfc0518f10a48f129480b5245a226207422651cd982216fc8e6805f1e8d21262e081e4903b) (ReplayFast.packedGroup 6 0x16bc87b444b80ee072a115c1f52321072e225856d0ad6072c115444b9e3201ac3e285711e6a08aa035c06b1e3110fe28a819d212910a609b81a50a4e05aa213c6b909a10ef634f868f0b2d0e861ab863d0ec50e467e8865c84bb0a5c1498122803f16fc1df4001803e000412e823d8962113200fc01f0a92151411e83911661097621b925704b90e463e8843704ba00041d0858707210e8621b825d0f920e842b4801f00021d0c2a481770e7a151c1de86690cd6109c5848a370852148c27a442996e62dac33d851b064a48345b88b050a820b445634427803e49121dec43704ba0e4400043a18efe14942b0439183523d042b192070e52148c355413b827e04ea159c03924e109762a1801f0a9210fc599423d803e46ec939912d242105f60d08120803f00042d6823d0a86007c68389a4803f0e4421b801f0e9e0acc8cc817d13a608f412e87510e9a00040bb85430f061e2c1d084732182420484f842703120fc47e484f70b2e12c40dc8929120a241c4809273063623b42e79164872310dc00f874f056646640be89d3047a09743a8874d0002150c1c8877d074224ac239859707e2109a1c8c437003e1d3c159919902fa274c11e825d0002150c1c8859707e2422c3948d0716910e863c1877d0d550ace411823d82fa007c3bf8789000210dc11e852321160fc48f3423d803e1dfc3c48785098e00020bec25d003e1d3c21b817d059a08f422589cc847b05f416685450a8e150c5bf823d05662b3c3cb90071eb108f62a18545086e007c11e817d168610a449189250a8e2dfc16686c90ea21d3c000810520ce3e641dd83bd21c212ac23b860d024604949399251030a01c43ec83f500450ace2a18545047a05f45a182d105662c520bec5450a860e840be8b428567007c2a285430f1620620bec23d0d520e8400f80010cf61d0c2a2817d0e7a150c40c877d0f162e341598b148d53000433d87470e7a1b52159c74d112a225c3f9888d0e2a0c74192832114862bb478a91b304d60acc56743a197c6007a11ec25d003e10dc35483a104791aa600f85450a862e2c3c1881a87430b341d0874f089704140d4925702463efc7cc43a18a8a151c2a18b7f0f0a2e0211ec23d003e00042a2854317161b8462b423d803e15143c28789171e08f45a2425d803e112c3c6877f0f0a0e84000866d0e9e19ec3a1854502ee1cf42a3843704ba2e0c5888b8124ae13f43548541059a0b448128aca8d5315142a3831d064a0c8451f8f1515d1150638b903f23c1112e5de83a1800219ac00f87510e9a10dc21383a108962cd42a0801f0e9a000433583a109ee06243a785470a8613545ad4541803e10dc3a680010cd60e8427ac4f70302158a225c69700010e860008697003e0004394874302ee1cf42a3854304ba0e8429f83e3170e2de433d87830f162e14589832d15d62d7c457881523c20b445828acc884f10b421387d887c715fc1f143a1803e0004394857f0b1a1e24311425d803e0004335874f1f31007e0008437003e207c5b6825d074219ac333844b09ea3ea426a44f5800215fc2a285410a862dec5a184b10d1e271c93985cf16e9112e00083a10cd62db42a08437138e10948c043a180020e84214881f003e150c3548b38874310dc5b683a109ea207c2a0854311ba112a27ac38307020dfc4ea444b9f9a274c86487030b2e0fc43ec8195165a1d8a214c0010b6210a212ec25d0743207c5de425d96da207c00f80010a8610dc12e84f5166e0e0c335847309960eec48e8b39074223ec3ec43a1800218dc79583a1085316a4939425d96da207c00f80010a82150c12e818b032a10a492188fb0eaa1b0427b8473123a2d3a12ecb6d103e00042a1843704ba112c33488dd169d112e2a0800116da112c21b825d103e007c2a183931fee2472225c66b09ee06240c6844b24853fde5b680010a8211cc27b8189031a112c92185ad16da10dc12e83f10702207c2a188dd0b2d3dc6381859707e213e20a2c2d10289334e334866b2169301e2d686aa97130504385831685f30be41b5401f803e2db640f882296bf1c5c28b8b5a885716fc881401f88562ef400f818522a910ae00f8185086e3d0400f81950a82000421592430a8610dc47d8b2d085a0e0446e87d121912d3e1c98000966b000465d840b081e320c5e885b11fed2cb63aa84cb084d23ee0ca81910a8210dc3b188fb06fe0eec000854311ba16b438148fb89b213b4216442b803e06443ad842b09ad233e2c185950d550e862d883a10022165a227c5a90d55097631d83bb086508f62238b5e803f00042a485450a8e150c21b825d003e1d6c319863f089e197c336866b23021354212818903063d045a18b89088e32846578c47017a11c4427883522260fa49358c1d00ea08f45e8444f8eb64664000844f0b5a3f3200fc25d0002150421b87d90866271c1dd801e889f15142a18437105e248a226c5b10731007e1c080010b5a181c00f4393870216b41c9425d891e00042a08543086e113c3ec843307020fc41dd87d1073211344e385971f9206d412e88cf1826301c59688fb0492309a596c56109c2410489848cf870e233a4e3d2430cd62cb2226c43708660eec3ec83f1070200042a08543138e234c2cb844d165b199c0c984d4964306a443a49c7870219ac27085970ac2243a3e8c5ad0001113e00085ad0002)) (q (ReplayFast.packedGroup 6 0xffc2038d5e8bff3ba42068d588bf71d3c3ad865c8bcb0fd43ec427984f2165a2dbc5a51961153e39891e6895b082c0fe8de089371e1435c86ee88971dec842439f820645421a4c2331175051e25381468653183c27383fc85eb179491f426f810e107c1fc426d8b0e15fc2f6426189ce484a126c11b042a3ef47f185f2845b2e8c20d8f2f0016003487983c2832b106c1e141478cd6138424540fb84ea3fd206cc6af0dad035e92a8c04815f0bd48624097840e1e4a023c95304ca2662001c0b5032606540c3818d0006311487d8cad008e32e404b8c6d015e2f94143828f17fe315466081ed108e168c05cc845112102be5ff8003188a43ec65680471972125404b8c6d029a02cc05a8193032a061c0c6803301ae3d443da87cb111e211c660828918aa07b48694097831a000c62290fb008e32e40c38cad016a064c0ca828d05160a145ff8cc117ca31542d18493015d011e0018c4521f632b405a8193032a061c0c680971982011c636828b050a2ffc5f28c550b46126c057c0b303da43c2023c0af008e328c64040af812e33040018c4521f632b40238c81179e31d45f2802d17e63d443e5885f17fd025e0018c45008e32041a983550cda0a0c0078aea80072ffc05c8c6d04d6011c64080971836000c06c8be5054200cc87e8bcf00ee02bc2b687e081b3011c63a8c808007000c65c81870ea6159405c8c6d012e306c17f826b016a0d4c0c6835506ae0d445f282a1053205ac0a6867b059a281c5008a0d13fe1f24157819f0ef2092417883650f362842001c047190212dc0018029175e02e4135811b0535000e65c81870ea6159405c8c6d012e306c17f80b503261d641a98195031a000c62a829519821ce4331885f0b461c443e58aef1106201c344850f0651025e04b802f04822f3a04bc35706a6446464f80b918da09ac0238c81016a09043048bcf047630d400681eb03761f343d68097197231d457582a0812f01e40a78409012d02e65ff80b5030e06340c9819501720a4462a81ed054e0a5c66085a3008e32040de87c50fda1fa47a78005017a073465685b7095a32f41cf81268173090c5e78be517fe00cc0238c81016a02e401e8baf009207bc05a823f1836112c61a40b9808e492c640404797fe03ec01b80b9008e311414b8be5016208fc60d80b5032606540c3818d186a07ac12480d9054e0a4c62a40fb81722ffc0238c45006e16941a9835718da051c07d81c30f9a1eb433e80af83861f143f48f3500ee0bfc116826d1f2a15d46568c9f04e619ac25384e1015e122a0a3cbff008e311463680b9006e0e1405a8193032a061c0c68bcf035e090460d82ff00060a5462a40fb99722ffc05c80370b4a1d640c684110386498488387cd195a2f943d690e1193213e488d8c1a81732ffc0238c45006e16945c980b506a60d241ab83511982198c3138b1518da0a6c42f87c50f963cd43f48883100e03ec38786830172306c88c861f193e30d420382ef04c102e633182ff04de3e847d3827306520c9c15682af0bf617fc12680b9028e2ee207dc03710be1f3441087c51e6a011c62285a5016a153c6398c9f223603ec60d454f806e217c3e687ad06a60d5c2a7867d98364464304823b193e01d420380948a9f123c2d2803710be1f344108b1119721eb43e28f35008e311403b82ff1f2a327c049854f0cf92c560238c45198200dc2d280b5032606540c3818d047e306c0e187c50fd22c542518be50522315415381ed1e9e30d4002844a962b16946608047188a00dc0e187cd10422c4465c87370f6a198c2b990e718e6103464f8ca70c0e2c4c887829117ca02c406a4b138b4e195c3114b11893a3182313cbff179e189c1218c6c8c4f090460d8047188a198c01b85a510be0bfc3e287cb04da3cd44418cad1f2a327c30387db220a153c89c8cb881f7498c61a4047a1f632b43138cc10cc2125c1c28047006e1d4c3ae8b1122820a1c2c386eb0ae6439c206910f01f6329a588d0fb195a189c66088a117c9189e87d8cad070a011c2d2867b051e2f943138499051a2f6c6364b099e6a1f14133485d89c2438237cc03f1721153e24b849d195a138465c44df8a9e418a20bc5870afe17ca13ed05d050505d6310827c825f0f7c37c812f2066137c42e81751086105a581c32b04892bb626190e5097d2bae258904495d312442d28c60959f02cc5ed856f18152b3601d926695970d0c3174ac7816a2e640fa8bec90b7061c0c98120862f062418b44df8ab2216c26f42f98f0e0be2554c78b06d52a7e38291a684df198c17f826e94a31a743764a3f85c627ae35d86ee84e302f413849d58b3e06f24e9c9d31f2237424e9c403081a37124e6c60707f9271e2f185e90b2d24ae3aa84d89253249469f8d4307fe3502492c9251cfa100c73d4925881a3a32130c92514d22a7c1308b02924b29445548a82923b233c14d45ef8b4e17bc31149058b3a168478549019d023a5424c8d7c8bdf16142be85ee8b17162c2c185ee91f716442c1862291db15ec1e248958b0a15f42f6481f836e487a40dc34106ed20661ab87890c6a1d8a3f9c27705851f462d58fa48f9302d41a9835513d6071c500474785be406a38ac69d23291aa65168b590a2a2d5a34fd07f1135112e124844a8d1f168c66391a28a831dac61e452780ce3a7474a849709363a042598d7c89eb) (ReplayFast.packedGroup 6 0x246e2d28c6491e31374478838306fa30d23f8c8f1097212ec14782971cde3a841148665017a21543f887cf04e606ec17f802f11eb38641208d4c91e30e041c1891b11ea42445b884f3124206043a6856511e130f60fe8e42986b03c425d430991a20df41bf8ddf1da63b8c1e58f0706fa3b4c01b85a506fe3b8c0d5801b0042163c009807303d2085c10a8f191d32398c70587c5009a16e403587ed048e38840e6823b054e39d41848aa91d6d245e2ff8d291d8a100c6a649039de230d476284091a9923be488867b11de0c741c083830e6a245c29d843f16461bdc4814b9383560e0c74a811b1b192aa61ad90c5119920c601080131061238e2038d6884570b341be8aa91d4106ae1be837f11a23b0478d865706fe0df44688f1b1d8208ac2c085890be2423422d845503562e4c4714c35880a10446ac49ff893227fc14b8d2298370c741ad88cd06d71e1c1b54aa995520d6c466431784ea0b141618755062d08ae1158dac91f3101c69d422b99da0df41bf918d045607a4721802b1c96169463d422b803616042c488f91b5a08ac10382031bd639947168c0b83ca0b847e948a3992207ac4514bff8b4a3c625f6c6ad0d5e46644854be58eaa1d343754be386fa0e0c5efcfdd1dae364c24c8f04979f058c25f4bb986fe0e04319845108592ebe29288f4923f0afc0f2436d8f26233219fc37d07063c1c78184911da9068e0d1833f06d923d61c0838317bd23c6478851b0a2a247a478c8f10a1a23d25d1c22f048904be27f812e97330c8c86b4b938c7e0dfc1c080ab08692e4635c9198971f3c0476984971e112e2e1bf8383170f04142694b838c6610b25bdc1810ac92dc609b9090905702ac4154b57834203a40b54983826210ee070816a85cf2dc4540427990de423a06bc27901ae0b9c2e58b5721b610ec437478b8a3628ca21dc6c506fe46f481443c78642260a173c27918ee035c5ab83c705ce423c8968055078623140c28191117a08bc5bd8073007600e42e380a303161df43c4874d117a423c32c823f15de059c813878b0fba10ea5bdc5c706ae21d43b1861f08a63e2c2b284e309a90f1e456908f187d0b9e02a807300762d5c1ab8c770f06207492782e7030a2dea173d0db06fe3d1c7f585cb10de08cc1739255056a165a1cfc5a723a909e606b8055078e423c7ef85cb10de0e7c16f8073007608cc13c823f0b5a0ae21e3c0d718ee015461f83c30fc634242e388c504ae062c0c28b8305be0f1a5c1c3571ff600ec01e800f045e2dec2c2857b020a13545c1909f170e0e845788f8a970f292c3114b838b0e08bc141857b17062e1c1a1872705412e1e3558b85847e0a825c1c587091616142bd83a10dfe1aac5cf82a096f704147a94b039a0e4722462d08f1a12096a40dc76309da0e8a3e4c72b0e421d8a3c5c8c50a7d1dc62d68b36856b1a8437640d781ae0ad43c9879a856b035c55e82b50fb9159e20d8bd888971f244c442b5800644b42df8b57243a31dc1bf8fd70cae169c32a893d08963d7c93e8b4f1e4e159a06bc2b5186248b45ab8783127a01540398039001a487463b837f0c2e1dc43668377048a1d8c382831101ad1dc615a805500e600ec3b8818703263d4a3b8c2b5186248b430f861716ae1e0c49e921d18ee1d8c179832b0ace2c0c2df86ee8acf3e2c38691030ce6207206bd25501ae197408e811516f6065a15ac2b512a115063c591768747493c24542b580c60e8c3c9881b0ace2534916861f12a6222c3b88943125a25044a283250a2a45bc22285410d9e0ad2581c61d16ae0dfc88190290e06137a43ac65d0b7e3f5a2b3c793103648b45ab805500e600e4007800d18ee06a43c488750b7e171c32e861f08a2254c61f91cf0ece15947cc84fd16063ccc1a980b50d9a0c7449d892d127e09242b34b03831a13943b1814306222c0a40dc05500e600ec01c800d034242ac40d4b818f123ff243ac875224d2dd65ba816696f7108c8e74b75826a0dda5b8c9f122de2a1a362c5c70d8a440a5b6cecb1dfa128c6c54b5f8642435a5acc515033a3e0249ec5c70d72440a447c4e30e19211649e888f080e2d640f5884496b334d41008d248a1714442858a8a898313b42604b578c66355a2a6c0030a992d3e30186050ec51b5e36b9189081e353221dc94d128e10ec4a24b45a2de24b22eec57b0bb910ee21d894a878f423c56191dd078e096c2e390828ea718d43a94b379f46165c3048f10966b0d040b74b3185220912578c71f0e42130a525c7270e56130a50cc77b0ddd283e50c8a4b141e0c945784a4b863e292a596c16121312bbe847914915dd2c5613289b696231d447884aef9e7e095a575cdc91bba12646b745e5814a179234cc68d0d32165a51fc0dd024528463c38a3e941b1d3c26a49e593ca2542503c1a10266048a4f2c9e504ca265a500c185024527fe6b284971ad51e4e175879292bf257c12f898c932b14fc29d896589c212fa4aec079012924f649e8d9503ee372a49ec20103d637ea447c88f040207ac701488f9baa07dc6cb48478b423fa21a4c58d069121160fb8d2e8f373dac3cd89648f93097c4ae479b84be26523c9c335218909de13b87968ef337bc1248e1484f30dfc0da85cb04f221ba3a9c77d0cb9189e3658dba8bff189c2ff46d78816402a344c63501411a0e19a8aa88cfb2504168893c8c4f))) (q (q (ReplayFast.packedGroup 6 0xdcc1bf8dc11d4a351c0d681fd07963c6475c87c5102e15e410a85b91be502ee00282cd049a002418488d10356006c1b9837f000e06b42d2803703fa3c643e287cd0af21eb4410807b01763a946a383cb0b723ae46f98215102d02ee05d81c38042163c1be801306fe070c0b28b131aa9070e1c082430bfd02ee0108013072e02de0b2838313fe359203dc009080e2572003c00911a2163c1bf8dcf07920f2c6eb8b131bc10016166824d0c0200146e0823f1b410016166824d0c0200141c18eb5047e387a002c1fd001200dc2b68f190f961fec03d88830f8a212c2fc85fd0ae2070c166824d061213f44688227000a02f405d80b7000e0e1c1f284690a8e0db41ae822910ee22c445a88570fee22343df84c90e320f2c8d18c8b05b20adc125806a84531acc35782d8800f001c00481fd006e15b478c87cb0ff601ec3e28f3b03860b3412683090ae611941f4854906da0d7c1144227801207f437880370ada3c643e2884b059a093418488d10356089c2b9822b0352045c0d08be311de3602115c00911a200dc2b681fd1e321f1442582270ae6123c24b83090f961fec06a836d00f6070c166824d0b26160411486ad233208ac1bd82d90d921abc35588ff215e3aea1bdc6b311b10d7e356919912162fb435982d884571ab45f68715122908a62fc85fd09fa22c443c888d0f4a1c647f088eb12222ebc5c5890c844f0e1c1f2846e83870b343b2835f1eb6233206ac5470a8a11c203dc34f06960b5a004c30911a20dcc1be837f07020e0c75f8ec51da2372406a848f0452002422e846308ca01ec6a6802f00f208ac0e182270f9a0f9404ac7ad0129093618e8aa8845706ac2c9858106fa16242cf85a31daa3b5c1479131052a39bc1268b910db23a046fc82c5054e23fa113c02f035a0cfc0e183af1b7901ee1158228801308a41be8dc907063b441c08ec506fe3afc113822b1a9a00bc004856d0ae215d40e187c51e72212c238800507720f845c5890a80130df46e480d5045208ac6a6802f00f606b41c18ed107023b141bf8ebf11a20dcc00480bd08ce39bc1478ed70b46070c3e28f3b0af20e9c1f7422b83560df408d82431d02390c5548ea0844f0c24114807b06fa372406a848f035a0e0c76883811d8a0dfc75f88d10356164c2c083730b120eac1d283ad08c2117c11583ef107620e43fe87c10b3e168c76a8ed7051e0a5412691311cde3a046fc86c9044d08ae1be83811d8a0dcc2b68601067e23d2114c37d1b9206b41c18ed107023b141bf8ebf11a20dcc8f18d83016601ec11480090ada15d40e187c510962ba43c842298b260c2406a848f17c60df48988b910e620e0c76885810b1e136c22e82291232188c5dc853684530df41c08ec507be242a004c1ad04520ea41d280090f2221543e2822a845306b41f78229107620dc1d687cf10a208ae3f3847080f70df41c0807b1d8908a6004883b07dd03561be838f1dae08ac1358dc9061223440d585930b021624114859f1daa035425a824d226237e414a86d91d020b1415388fc81ab0e0c1be8ed1017a06b48f18d8306f61ec406a437b87060df476880bd0cca0e04762837f1d7e0dcc425837b075a1e4403dc07b11e108a61c1837d1da208ac05e86651b9206b41c08ec506fe3afc468837307ce478c0e187c5109608a41bd83ab075a0e342bc43e786fa0e3c76b83090b2612d41f38e81052e3a847218c1b22610e3e1c1837d1da208ac1358dc907023b141bf8ebf11a206ac2c083730b12168c1c78d8307ce3a0426e81bd040a47cc1268ed489bb0e0c1be8ed10cca09ac0d585810b121f143e587e9110609c45cd82a71daa09346fc43e7823606aa19fc1ad07cd08ae1be837311a20dfc75f83811d8a0e0c7688dc91cde0cfc76b838f0456360a1f3c02f00f24132115c38306fa3b4433085a305160a1c740822b0d0e22443e78c3d037908ae1be86c90d9e3b54115908c871f19842d181ad00662f4c05987c50f9e212c1bd846f07560eb43e1838d87ce1e4219fc37d1b920a3c8f18d8305120a347408ea1071e0cfc1c6438f86fa0e0c76880b322010e361be85890b3e3b54920822b8456390a19fcc1b1c850c2646881ab00360df4009838107060c2403981e9071a3b147688dc909ba1fc41c1837d1da20dfc75f8013003606ac03981e90926125476b8d8302363c841478e6f067e167c76a82151bf20e3c15387d50fde09c219fc38306fa3b4400d8013035601cc2498ed7092a360c1478e6f017a046c79083811d8a13740f4833f005e35340d6838306fa3b441c08ec509ba0dfc75f83730cca06f43e287cf109611c41d587c30c02090470c433f8036004c0d5838306fa3b441bf8ebf00e607a478c87c50fda212c1c78df9042a0cfc2da828f1cde199405e892115d30eb42384921835a0e0c1be8ed107023b141b98665017a15e43c8860111e301e447a438f809a16e40e682a7051e39ba1c6c01311a2006c0d5807303d20c241be837f070623c47dd8491093a127c1c6838f1dc23c146c68b931e320f2c3e28f030fda0854704804d0b720734153828f1ce523c6009801b035601cc0f4830907020e0c4788eef1bba101448d48f18026234400d81ab00e607a4184837f070223c476d8dd30796169401b8ef31e3208543e68e4f1c02208402685b900d62ba41248d590482386a478c8f10611) (ReplayFast.packedGroup 6 0x192e00290ce8c53001481e40ef800a03ba2fec0051f4517e6002907c8bcb00147b445b5800a3f422cbc0051175056e002815a8b2700144534591800a3df2094c0050251163e00286fc8b1700147944589800a3cb2011c0050045160e00285968b030c948ad903f07c115e633984e3091915c633190e68a67006419a88ca8a1306e40da82df1f9d137635c8c0489930644074812285ff1d5c32e407b831a01ea126c76d049906760ce82fe855f15fc157412d8a0a04b2199c3331f5503663b780d888e300dc3e94061814e0182131cf6b04c511be5ce8ac688d3167c93644678a962062232c1070fe5118e35a8f5c88c318dc2f2445f800230ba221c00118f90fb60008c5287d3000460b43e580022fea1c7c00119350df60008ca4860700046544301800a091c0978fe482a30c8c0a842ff8ed641e2157c587238d04c6098906a849f17ac8c7401986020e3c00c8f83049e47d4097424f836e0e3c1578019025e06d47078de5049e238446588d305fe192c21b8449202a237217fc38f0032067c80488dc855f006430f838f00323e0c097824705fe0abc1c642ff86060abc00c81b9036e3f540da87dd1c26388c17f88f686070e3c0dc801906061a741f243038b160abe1c781b901d20aba180c61f00310be61b188be83df1e24417401983de0062157c2ef053107be0f782f10b06164461285eb0c4507be0dc82ef05320a6c07888ce82cb0004634401982ca2304157812f04be0be400c81b5002237946d381ef00e6339a17cc8e9064223220b2c16511950bb609b81a118bd0abe0dc81b7062604d470e8244855b2c247ca416585f20592154c1f91b3505960dc82eb1f5a059448e412f825e230c1f683e906fa115a097c8c3025e110c1be88e0825f118417688c307da06e40da81b721b622f412a88c10eb618943a8875711c2027c0c5818521360c6c81587751196067c46488c70a8604bc156834311d20aa41a088be85531bdc0cf834f0a8604ac825851510ce400c3ff879f05520c12156c34f037206d40db8e6d1c2e0ab46f8412f9196232446a831d08be0c8476e88e9226e234c57e812f11b50ab61808303055a0abc798437d836a06dc45e42ed918606d40db88bd05da110c47042ed918606dc0da8255030a07a4695858b05da23841be826511950df60da8d2b0b9e36ac6f481ed06f911861f488dc86fb0fa446183ed11ba23541be88ca88870fa446183ed0886237222fc8cb11920c7c45f44438886235222ec48d09790fb6055863f103d0fa60db81b51186095486d81850ea222f42b283e90a5e23ea1f4c8c3036a06dc45e90db0ea209540c2856507d2149447d43e9918606d40db88bd21b61d4412a818507d2159470e853d036e1cdc12243e98ea23ff429988fa87cf1bfc39c43e581d20a82197c1b9036e0cbc7ea43e18e3a1cec38d4175800a05d21efc5c1042a3ee21bec19f088618a41be43c78ca2196492143af9692289c2848b42875b127c24c8e96875716942ce8db083e307c45df43a9807a01ca1d3c3a71c7e39441ff8e44874f393472b84051c810e9600287050e1249521cbc63324010e3e70e8edc871b1e6c9164383800a064405280a9024e2b34091438182922b3a1bfc989162a25121bec77710210dee2d3862286e70f4c73c436da046062c45b435f99e60f2c67b435d879a0f6474543098cae3c6a16cc7570e7109ce35882d10da909365af8f751fc1092e37b819f078d08ae1a182a284531dfc4594227865609d414c41cd85aa45ba0e1c2ef23f506b690588688037199400d41ab8342059c0c7c1890245059607882eb053104b61ef812c817722343fa40958d761baa03dc18f0ec500862d2915e803702f417f82730fbe3e52009c1350625002675283cb1d7100160d5838311a20c240048005002601ec0f4801b0796008474a8dbb1a8a20c43788164804307a40d5837f0706085c08d80211e061bc46c8401b83560dfc1c18ee11b9e3a2408d86f11b0d004e002800911a206ac2c0837d0b120dfc1c083830026374c6dd8021080e085c2f9811b0dc62bac7e589088027234400480bb079600140d5801b00260e0404a8ef31d1e085c03940958356006c009926900f20024203803117fe02543e641659afa085c6c840bb800a06ac00d801306fe3a24003c2ef00e50016468837d06fe00140038fec816f46141e483d51dc9001e0048005000e0c240d5837f070636b472e8e4b0b4a00dc03d81e9042a3c646f587c50f9a01342dc87ed104207341538e230de235d414788311cce34ec24b8c7280f706ac00d801300e500866e783cb1bc1001e1c08e4e800b0b341848383049a01ec00280211bba370400386610e6a378a010c56f00f600241848383006e07f478c87c50f9a1eb441080210e6e3ad433087311d75008600488d10b1e0dfc0108ea507920f2c7568b131d7100862b7800906122344010839718e6070a010cf3b00120c24468802100260e0c1c380b702ca25746b240b7870e15d4010801308c60fb403c80b680f7002418488d106fe0e041c18eef1db6374c75583c9079607f47748ef300f6163c589407b806e1c3c39a8ef5092e1a3a002c2cd049a0c2400280bb035a01ec39b8dc080f7002401885a503fa3c643e687ad00f506b60048309044e169401b81ac844f00840098dc102ca34b20d6c3090e6e002446881ab0036)) (q (ReplayFast.packedGroup 6 0x195c7604c8f810610d2645c8f511ee12fa63ec75b0ea21baa384c7050e121f0263dc5bf24a531de3ae819309ad0c6e382831a98e737241e48dce8dcf1e443734c6d87fe356a634c90b0e19319635b81e698b3000c62c4c6191ee3ec217fc74d05fd317e41883c491e324540ef472f91aa23c20a2c6b102891c96392872e98b330bc3b14c4586ae095c78880571889315602b81e4931b00544c64c538b0e3ec2622c8d503c92e6e40489a293970bbc08f498d80162e6a26fc4df0d82160a4bac97505a2264a4b8c98d13960b444b84c3d8e064692397c72f0ec530d625184a11da50f0e3eb83c2985f1b0c35f8582984b08a422d4c1b81ea323260bc839053d2ffe26f8fc897f71b6c370876297db37846e483cb1b9d2f8e3048582938316dc6a648918e461cb43b1463993823a82267c75b0ea2133a08fc18503221c1c08f44cf8c72224202ec05d099d2f260d08166977f000c0cb4bb9977233fc5df8cfa97732ee475383d11d612ee65dc8bbf879e0f6c67c4bb987a63a8a3b2c18b030a1d940b3491f8b92247a5d7c1c5016a23841608b9d9216160a5cdc0170f492e660af8159032d2e5e47a88e105412e4e1ab82530b822e4221dc039030a10ec1804b918bda16463c8859097171dec3754b718e4e23d25b0c0370b4a08041e58bc896bf047408a8196969f1f3c0104b3785ba444257ec64f15f92c5646a81e69613301437685ad0f212bf600c85e10b4e195446c858295f31e7c0cb4af38186008a575c58b1f092ba64b689a905a2261a3daccc521a500b601687cc8f5b04ec27b44f38e0613ca016c02d0f6a1eb48924acf8286065a4b1c585047525764b1825f13251d663ac84f887d725742b683ea92bb00bc8ab895c87d701e41f5895c95772be41688aba92bb00bc4ae4acd877a2322564c08b010e23a2563c5f5156330c41c64aa992b6261c12f8942948b1c0c27c4311862208ea504c6ff0285133e2679074938333f41e68ea482ab00fc088811711fa270404e815500a1281e255844c93ff0d54081819693f730e4803470781ba03b4180423987e21c1c5cb8434827b08e409e9046938f195c1cf49c185f223f401f8629013926ce291909f0e9e1592490c77f2069139626584e309ca1d8c41891fe923b06a448cc1050245245602d8057032d244625392188d3f00ac206869e921b16847f747f58112065a32dc2f10dd90bee17d81248b27164c1bd46538d561fd433386690ca6196c3b147f5a42e1aaa2a5c54b0fe920c62a588308dbf152c36f47d78a961f5a212c54b08490f1e2a583c69217152c5a7481b8a96206a1d1c54b07451f262a587c8800b152c002427d8a9609f21d0c54b074124262a5924c91ff152c91341338a9604ca47ec54b23a123de2a5924e91eb152c92148f18a963c4a477c54b1ff523ae2a5925a91d3152c7b148e78a964372472c54b156123862a5905c91bb152c85348db8a9642ca2fcc54b0bf123662a5905e80a3152c02848d58a963eda45cc54b1171056e2a5815a91a7152c7bb45918a961642468c54b1e95233e2a58f5e817f152c05f47638a961d8a0cbc54b032d083e166820f21de3342409c19b063e204c7ec48cd83423af409148cb8a96493c89e48c98f221baa463c54b10620f0a459ca45116521f62c3866f0596459c80c47a98b0e15fc2f845518f8e21f43d4454b991e152c2a891fd195509c61538270918717042f845d58ba217544fd487990f228aa460c2d5159122fe7ab8f9e8a0326ec28089b291772a1c2808a7e916f005403948b38a0628d42808a308a07140c28a8b6091631adc35a871a8983139c26048af8c3a0e442f0871a914f1d6c3a8863b0c6e224641c86ea90f3282450948778bfa1f4a434c3212285219e0789238907f144480148398d421a442c14533814a02a4077450985060a1461c42f9907e14240f48019107223a4299832b06821db417c4509803214241a188e88a13230400c83410e1e006445f88d30a3a14cc19588fb0eda23245cc88af102a456c1668c250bd6239428482d1118d0be645f82f9119220344468b990a3a234a42bc6b90dd5063e0d0900d01d6063a428c7852199212e23984d2907f0d0c00c4839918204bc12f8532825b20fc09648378b160482071c47b01c612ea418c05d13811e060a0870b065646c219cc7810d4e0ce439c481f8f3e05a240cc1a11f8a059a408c0a900451ff616f90008a5b0d1409b852d16ad1fd618d819704a23fc2176c52b05d9109630385af0b7e3cbc005800d07860f141fe8425004a1c0c7af87630bda1dec27a40b98b46081405c8b9a8fe7381466f83d71bf11fc658f8b228dd31d6c3a886e8895312a47d947ef8a4615940c1909e8fcf0d1c0b746df8b8206d42d486df1e96490c30885828fbf170410a85f08faf170c91443b98b72013412483b90fae308a002c005140d1f560028b368ee300143b84699800a1a623e9c00521251f0e00288e685eb001417a4349800a0d223e0c005138d0ef600283bc8567001415947bf800a483a3d8c0051ee11c0e0028702804b0014012413b800a04ea1c8c00507211e9600292208f3f00148344791800a48fa3b2c00518b104ce00281328eaf0014818473b800a497238ec00524a91c6e00290288dfb0014902408f800a023a36ac00515e51ab60028fc08d1f00147e64687800a3432331c005210d) (ReplayFast.packedGroup 6 0x27ae3c289ea86170ddc1858244950b390c6ba849f1cc52a0e5938b69150617445424e7d8a76219273dc3291cf138ce6d385b71c651cee39d913a9cdb39b46eb496592ca130a34dc69b23cd39e627684ba9a97352c2048ec29ceb082c0fe8dda9ac73b3c6b18eec9cb739046d58e5b1d0e35ca6dcd0cb048929165228db89cdb1b2c7654a4d81862932733c3550d76242a1dec6e1077939766af8ee908123be26c3c6091b0d395e5cf82449ca314c44ab4a2b8a2628aa727ccbd06f5392e37b83609c933fb46ac4e45883643cc8934e3f9216188a714c185086931de63b84de9bff1dec4644a198f2228626b3caef1c41358e2038d628c27184c11d8b891799118e23187be9a3f099c68f81ba84f309e48524d339ace05246c745cd8b9a34cc2038dfe8cff0c2c33f828291f308cc47c4cbd8b0a15f42f84c7398e6375a287ccbd1ca91436287850d1455347e01780331a3d38865e68b892231042626b84d10212051a70fc4911e0938765358a8b064a27ca6b5c32515a528f63bd8d6a942f0a4c4714a0b941628f41908a16881f1b842074e0d80761e92524cf3721d927e67838ed307963b8a2eac5d51492175c4fc44ad895a38326d9cdb3206e39226fbcecb206e375a016c149005937d62fe825a9b0f0cd41224b2794e62ca42e98b269a6342843314b7d9b4e40dc7194aa18af616145cf48f983ba160a471d1e70c12091243ec58d0afe2e7a36dcef311c63b52361c7550b690ef636d890b0779033e25f82a1019e142424646bf8d7e1b0c38d487b9c9e23e4721481b9c5234dc2038e248fab060c0b343eb88060faa3e9c02915411a7e1eb869e870706141c147c385f21f523b8c2f90ee104ce0d0813280cb07fc0324401886e100233bc74f1b0d164e30285928a0719dc43e432f8a26140a139c77304e5038e29580e282eb0cbc0ba4675a1b61f4a325c2f90f850d262be8348855f1634157463785f2192a2cbc2f90b2d08e631b8238827b028c09e406182020182187c675061d186e30d861505f2160a3b7c1c510350de62e48762867f0de419f46478ede191a243c60715d901960148064870300cc1c040cd819a121a0fdc1fb10f517366fb8df5080634c21ffce811d1e0ffc74845b58c3a0be438d85b50b9928ee2a98b7d1475386e11f8fde8897112c4a24e138f2e07748cb4e0f9b5a40dc7214b0d834239845754ab38132008a250ced31dae12846c148c191822acc1698b0c9c171c1c500495f92be2522704c00f11dd15ce2b98df69c0700e404e88b7801a22da689ce571a2607fc6ec4e01a2fa346a655ccab036a0b0a27cc4fb09f2129429f4d619c6e36fc1008eb08bff17fc1008ed498db10047758d61080e3b32200c40118d937ee0fe8cec995b1e0c0dc864f195929161008e92895313ec2548a448eaf46bc3ab4df989f612945224df38082088a6f4c8f709a937962d890e29bc72df45238517147537562c8869921d1374606581969a7734ec53a900314cd36f61228dbd06ed29a6540914714d1373e4f78a7b064a299a6dec30d0531299630b8b0892130414484906694b738ac712840d1a6d24263ae890893db27b452d8325063e29924f6c9fd22f627b25bec5190a3a2df213dc27b06251db628e836183361db41b04cfd9d72370467e80971d491b5e36b8d671df2103476946798e0619e2275c4eb0a752a7e54f91189b3723dc2794d418b12135268ccf071bbe3b8c04b8d1895c30c7c5704cc5811208ea2acc3411791154e2a990ad0ab128d666284c28ed7236c1d145598d5214342878a34835b1dac0d6855898db35047638c6c9b2f344c76683d91dfd365613590bc89bf137c3b14d8d85be077a0cec3230339361e0da8755185e22e26b5c7910dce1c7c3b143f981160fe26a7cd4f1c59228e45191929ad337042b98ea09acb390c2b98dac9abb08341008cd69ab71b5c731418d826e06326acccef1b5a41bc7214d4f99ea07fc6dd4d49864a451a1b2c19b06c9350e00188d098d303cc011418d831a01ec09a8c6899bf03b406e802283db080c0f68cde91ab07140f0881b816a2352307c7d718bd13063b1881b11ee13043074d419d9a3b1c6a74d3f8b461e5269dca7b14ea14544f74759831a1d624fac4ff0a2627d21e7c511079d349e150848917bd103e36d840e861f0c3c0658282956b04ec32249d393a62ad46934d3587fe3572697c2a121560a0a695c5151441103e48588388803103c200840b1a91349608285af073a04823a2ca8f0a0e27da107c20f0e892a9647a86aa879f14744fb40b7a30a02dc75f83cf1da9071e53981c71549242648492530b05343636085cc88ef042423b4bcf8a762f3c29b4ab593a62ad2667c635199d0b9e1738a689a1315ec2c386aa9937326c37e4cffa212375a671cce307ae38620e3c1c7156d183e307870c99f3162c01180bf024533de1aa8583185e23848dc4cf38b623cba2adca810ab629a2668c6a30899313e0f08c4f03bd2a6e0788c8c94b3296453882d11535331e5928b2b143a1454592900515e933162bc84be99833fb45298e2c953f2a7c7e44cbd9cca0f547214cb98cea0a6a1d7c8b3075d32c62ff8e42806b00d46b64cad91c21c72655cc2f058d32a66179024940306445004ca785de0a7a652c45b2149327e1ce812488ef11dc269447988f214ea64dc03f0249326600187629923))))) (q (q (q (ReplayFast.packedGroup 6 0x15c64b8b991c0e10ba23bc48f1ad60abc0f183e30bba116c71e81c5016a090c00c8fdf19f61f8c78b88710132026c57d8cd512860bc416e81d1004611dc06786c71d0d21c643c8cd9143a30e475f853b1a2637220f1c5dd1c7a090c143815b1ef221c443c81e2855f38f47648d6b0486006475482b905420abc4fdc9fb133d0abe5788a4b055e3682764ce3d1ad607140ad80b5192e3de403e918b05be0962763c0990136008a721ce430b6e36b270bc0990136385a761c1c5016a0afc74382b89d531c7c39386951b41056e0e280b502b536368c58d8c966f2cdc55e4e3d843a38d653789429c2f068431488369b4f071405a809b013206840ad883683c7325c67d81e705ca078a39dc73b0141339e4568f59222113166d38ce7005213125e5c04b1795358659b821c898b369c71e8ce7098a38d267dc2471fbe115c78b91371ac236fc70b8cfb1d623aa4014859f22893afe27f85131449283e217842d0152470a420ca0f1082011a75ccfdf0fc6165c90a82548fcf14d43f34eab831606140b34d6b85de09146b582cd06820b7c75c8a6f1d553ae675f8fdf1d713afe2ee81e09d73250c22c8f1719d733546d58e59040e33aa755d1c91405395e1808f10859729341654d6b8c32188472b4ae1987221c41fe487990f22b846b582fd064621e2753c39f1d813a1655e81df152a015c21a4e1f902210d2703c393098534be0988d2e902302944084641921619043b14dfb80ae10ca6fbc5b71d9537663478db69ba7341c4cd4dc99d9a16dc6ec4893886602944e642d98ea20b62072c52f0efe224c8b684b902f62e3c0c180e50dfe1bec246925307761152157c287055d27d6063827c8e8b27d43a2408f811e04826dbc3bb1a1936863b787be82bb1d7426a415782ba055c0cb488f8e4219cc4474d51888e253a69dc5bd0f9127ee15089fb17bd34b676484031aa1336e20d8902971f0064310858f0e712dee48285a30b3e3b6218ac31506261d345bd49f193e2146c28c8a8693e327f428b89f08927124c5c745d39a76336c2e98d2c9a773adc2e98f069a5b3c2c24e8ed495c32b8457f44939a5a12742494d2d9c3e3b5a66dcebb093a3a82663c10509aa2d1e3a78b46974330e48038315062619cc8b14a3ba2460c3a354ca3b0d512d1e3aa875b09bd0c3e0f088f1061e1dba594cddd1b42374c00d8db68ebb1d543ad875d09bd1916303864495eb34b46e484071ba5124e2498ed093f727ec87c4abb9a5237da29cc9cd0a721002504ca1d198d0dd60f0876f0e02071405a81e103be23c43b78015002e28220f6c37503da299617c8a6486eb07b43c182f90bbe193c30b871b05ea0dd43754a5d870e112a1bac37511e928a653a8a5d14f621cc4f746bf8e0613ea0f9cabb168d07b60f686bf0d06088457a867d03da088434186bf15ea2954514919d03e52bd651481ed19b528a60f686bf04421a0c5298a288d7f0be435f901a945307b41108e071285280e6e78d3a91b3280c1688a288f17154c3c58b6690b306a43c4856484132364104885890332e8440c41ed8cae07b2463c831032e231c0528022956f2adc57a82d1165120661a08818974303a45d04875985e406a0f6c21903da193c32a88751d82250a40cc0e910312e8604d80990b163ed23fac0850fe9216646c8dfa86e71f1c2cf885886bf0efc1e0858517410d761b9835d06bd346e00f83c5002a02a44e687d899731adc68d4c8f997207e24c9c07d191d26064c08992833b25344968953033a24fa6b3c08d1acd2d164a0894d168a254a678c941125a0c944a941ad8a2206b21b9ce8506e633c26f4c4451299297e5408a8713e2067452f4de7810e065a14ec8e111ea0a7230dcb710e3e1f5c30d447b88f642d25ffd11b17fd34c64f691d899b73a6c67a83d91d01230647e809c83e707cc1c388c098f7224c7534c778b7e16f463d916b09a231dc0c184e30ac9009663d8583004a37a2386c8f70909113e47a844e846f18d46984209846e160a0fcc29b227e0a8a0f9c1f903e6082466d41f999d207e46f3415b81c2056a02cc059003d189e3138e8085030a043864e2f8a4a38ba753c5231f1517562ea89ee9d1b1f8c7464d4f8b7e10d2573c1851f1119f633e89508553353c5738d4f04120aa2493c8e70b0507b60f68926859330bc1644e8d95860efc7ff85c70591346e35c83c487ab475c7468d1b07aa3412746c3db07ae3b52739c387094137ee827858299db0c3426f4cd78b4e3f4a636c01502862452162cc2f05891a2e8dc8fae8d0b43e425e456f8d1615bc34242a999da080c6d641ed83da0aa2587cf5910de134426985c922a12b9e6fd8cd685530aa466b4adb8d1e10b22e9c9ed141e31b42e9870c95af13bc25e470d9d1a2b6c1918b1c816302c40598e728dc31b8447a870c943b2cac57a83251439282e5738a0b161e0c8c56b4ea594f6299c74bc32114b900b60168d829d273f9c39c4d4b864a0d82636c9ed141e174c1404ae794160c9418f8ae695a30cac8b9498193c60c844c04401880231b45688d4a947b242c1bd470d8e1a2fea231c4630b8628f269ac40d1a6938667378ed11d8a006c70c4aa7a3be2a9a746c28114353a2e393871f18b13a1e8f3878f12152b462088ad08fab06243ea4e638c0e3dfa6e8c13b09f513de38184f696d3090c14c40c7818e3742593c6a70545) (q (ReplayFast.packedGroup 6 0x116c22a877f045224842b282bf1212000c39885d310790e7e046811d05f21864310839f0efe20bc2b2800305ed0e7e04681e308b6341c1cf8e54837b43fc0de464185f21154210863f0e763fb22cccd291cd90af62cf8bda83c7166415e877f105e47143bf808d08aa046c08e82291242159415f81e28ba71c345ef459988b6112472a8fad05de09921dbc2f90f4e0aca15ec3b70efe023402a86190c4216641778073116e047401c85650e6e1b3415e459980aa355c2e1875f07890af639b801905790ede1db845b08923952242c35106ae461a1dbc08d073f0bbc06b42f780aa47fc15ec7210e56137c3eb910282b70d9c3c740e58b1e4442046c08d073e40b4046815b073e3a9c07282cd057a0bdc553823f1d82163c121831d0e6e16644e88d07228e1b5c4c442bd811a056c1cf85a701ca22542f6898f0b7e16f415e889106f50e7e0ad839f0dba1b941db8485000628f2242c0e502b60e7c36e86e5011a08fc59487370e46116c2b281870c8246321dbc39f01ca08fc5948afa873f056c44a8b1302b6169c2f680e50b7a263c39b872d112229e422d415b811a0f540468f1b073e023422d815b245e47041c6439f9ac2056e072823f165103960ad808d01ca0e7c75342bd99020af41e483d717490e7e178815b011a03942d385ed0b7e3b0215ecc81076e2ea2072c15b08b6023407285a7073e3e1c461909d071a4632072c0e502b60bc444a8b1281cb023422d82bd02b63e1c2d382f10bda16fc8c685a70bda16f42c3898f0efe186417c8a9d0006293c3e480e518ee1214249883c82b7056c55d8f87011a174c1c6922e8ba7056c046821d166e3c6a2c7cfdf159d056e0ad83d50119029e56c80a701560f0215ec35705f2188430c877f08aa423c31f80ab03a618dc2c78b710e72137c29290a282b72aec42081a50ba62bc4070c35705f217741f184551fbe423c0558241045e0af43e1877102b62eac02f88ad05421d9407045d3834a0b7410e81d103a62c4417c83e308aa3f7c05582410ee2174a594cfdf08a921060468abb23162bc47c384551fbe08bc917884123b12bc617c8455213a3f7c754824115e12c460e9835705f2188430c877f1d52163c5c784550a4a428c31f84de95f70bc45584acf9d721f8c2bd91529577023422d83d4954f0bc47274a9d8efe248437f818711cd29e60c38564908f2d9c2838b8c8ecb08c43b2884694ef2a9c12d490b8006242a527c5a714971c7c39388fe922b347424b8d16908f03cc2c48156898b062c21a408da4760232042c085086911de1808254811b0bac04644499ba6269c22489a4881f3ae455e430f9e7e09120adc0ab20e60afa046c15b0526023400c815b08ee238c2ee840f03520bbc14a830f0132026c41b4477811a0dd40ad440f82b602341ab918b06ea238c120840e86eb1cc47e3415b82b6023423b918b04860dd471a4477811a056c26285dd047e090c0d483571fbe11548c58265128629bc23b82df108e07946ad8cb11cc62452262c1a90efe2a72187ca4f059a0bcc16f81e114de071c5338a7713de29e453d8dcf18b638ca0adc15b1c79071e0e38a831bd9056e262808d1496071405a81a905de0b7c6c6815b192e1dfc074830f0541292e262808d06eb071405a81a905de0b7c0f08a950bba17243bf87c924360dd2262c4c51496090412a8aa78e0e4072525c4c5211e462c00c808d03520914537822f04623cfc55383570e0e03a452581a9022602fc8048921159d13161ab808d098a09047ef8aba898b462c04682df10de09940d48afb07c60914262822f10f203a46974afb811a2bc60ba877f05be0d5c00c81a9048a094c128823113ea0a8407480ed01ba248463680229577115455d882f203a2c4255dc1a9022600fc59688c0954f011441b484785220a146d990371b46211c6b64a9f850e2e22525c9ed154d056e2ee83e303ce005c02b805b192e06940ad88dd1271103e1228fdf11f60234144913708aa0994207831521320e9c157440f8512103c8f385311e7a27ee43c8e3890e3157471f46139b8241bc75040e18482094c07045d3848a34bc098823118d111f62db8dc0885f10bc2db8e191d4110be5948dc082eb05d419942659286269c1328986857f3f7c5e6882a83c71cc48c38cef133d02360f18241047e0afc2178943011a29ba217c2bf03c6090411f821d011b10bc8c3860908b6479c4cd8d5b1962023430990e5050e35ec25f899e885f461c3048241047e188422d899b1ab632c4390872b1efe1dbc54f42bf857e10bc22d82e104f23c5c438442f85e20afe8c582bf03c608bc3048241047e177431191e71c6a0af45d58251085e03c4150442f86ae0a844cf842f2436174a15fc1e31c7a094c23e81e304a2116c31081b71d5221c478b8431086609e45e68ad91ec2172c15f8c3d11f121c672a8cd5128511f631081e3046209040db821d03a61efc0db821d03a6163c128825308b621c45ec8bcd08662b645ff86bd08fa1cac7a184d490e3116c2188f1715750386070816e88ef36a4723820719d110be0ab853e81c30384079866287270f8c2ee85ad072618bc21a42af90f22df20f1cd6b1c7a071405a824300320abc0f1842f081e0ae44fd440f8bba103c263442f9ad60abc0f183e30bba116c71e81c5016a090c00c848f08ee461c59b8edf15f63b0c78b81e700b6) (ReplayFast.packedGroup 6 0x477c539428785d610dc04e861f0c3a0bbc4e2839d050e0a44166921b0477280c8ec922f13da08bc7108903089502166b09119010a08ea1bcc66306f223c231cc6390c25293e52790b91a65293e6c08d4702963ada476c8ed1e5d174e5b685d2948f16bc0464a458e0205ea521c13d004528fe29d879d865e3462363ccef245e1e72337c4cb0b8e19bc3634a3d88fe008a314c629024528d607f8a3e846b0cac11a8244895312a429e4a338fae0f123cecaf70f3a2ce24b1c0191712258c35f4a1794a638aa4f1c4350c23022c4f1807a8623022403d86110621283e57b8ab914423dcc59d49e9969a2bfc1688abe93cf06d402f802293cb3a0c1d68d7e93c713c41fe48d58daa136215fc0a7057d143e28780d7016d0de646a84f106f125ce351815287f313a41fc40ef8b1603ba465c7fd024603fc0a940ef81de048a360cc3f224e1b047cc467f94c235747004197832e031c33f48a19e063c2c6c888a11bc107c66d68e2303e235d2059cd8f1e02377c78380b321e90eae358897281a30644068881086ab232c8bc848c85970eac6d4859f1c8d041e1aa8763146a041c16549dda492181c88683fa836736d46e18dcd1b8a06cc6cf49db9fd6315412b49d7972e1b1c5ce49c581e203a429f49c38b5a2a92420c8411ac5125624a8e7e90e3331c43884de938322fc43a49b3800623d24c2c9851cea29124c2ce591b560814715433d8c3e0cf4399822892d71c9c38f86190b5a32a443a866d1b4124e63b781e68e271d9c3894679879e19e44fe48b380062a92197c32f116628cc523850514850c3e58f830e920b046401f811301d22302471c76f0e3523162e5871a86f3078454a8f8b06f1140628089d711c626d2280c8c50a01238e28289e29013276c4cb89e9130a26e440489c48cf3144c54b44798a7611e433c48c58a2213fc4ee48bf8ec232a2447c1d70ec1222e618822890e319cc38d485b9d763ad46e088a11b010af615e8eac908f18642c848419a6a34b23f3c4b122611f4e74c8d4508223a0223ec47d1d411906349871f0e4e3682306c6d50c190ede64b83b6865f0cbc320467f811219fa0bdc77f02f51f4617c8df48f93168c3e941e380ae078a31dc63b1b6d1f0e302888e88f714ac23d434985f20d220dcc1b915e51e3e0db8be289531c0c2544765891e349a2a5c1b517250d4e1a9854a8ec306e45d746538b52194a3afc0190f7d1d767098ac28eb33384692475794da295a0b6c79f02d914964e08af487cf1dfc29283e68c8b19146f389cc83b742840ed875b0ead1cee7308b748dab1d3c3ae439f9a8216241cf4685820630bc36a42d385aa0b4c4b54647871a1eca320d1cb108d0af615e8d8a8bdf003c0218938857b3bdc0598dd71abe0af477d45d58b5e17161ce87e688bb161c3ac8d9a84530bcc04e412180a60ea204ec08d19c208a411f82ef013a02342d782df06862e7c43e8aa11596181412885ef09ea0be42d7901d1f2e3c446fc838d03c229bc0908e55128a0c2e6a889428243216c2d7845b0352431c09086c701fe21c422e4229811a338432085c505de027404685af045217bc8d587d1205e407453b8433071a050a114c2df0c821714177809d011a16bc1668a6f04a2328c79782450016003c304862304521f9c581830b1a7239646b98e3702921752185ca6f16060e344f28265211e05d41858bb91226298c44585d10c8e22fa320c08d0b5e328c3208db88b8b0b7c1778251038a02d404e82a10e76014c65a906d123e17142ee83330f921a1239dc2df038a02d417c873b048240746d38c9704b11cee16f808d0b5e09146278f2f045e002c007905703c9198e437882b1d0919066128398889310c455e8a0e855f341c2244047808e279a128d0170119078e12881de838f074433141af8fc610c467341439e2e3952070c66303cd027654d808da4761e4c046400980123a82046c2ef011a22dc0708293003216b416f82f3023a046c0a181e30bba479c87b8cb50c120d24122838d012200e404e8fed035e01cc0e388ef002e056439d83a681c30234177814303c6038411f82df0236177465a875f211e095c22a8751016e20bc132864081c30234177811b0286038405b82651ab10386157808d05de078c08e811b028603843af42af811a0bbc16f81e30bba32d445b8143037e1d848478aef08aa02dc1228265045e32c41574761811a0bbc08d81430ebf0e34724473b85f200e422a881107250f761ee84348b372dec4828dcd0b36372a39cc4470872270a396c00311b51c8e12b825b04823aaa386c81108651b9672385b71b611b766b382448c83112472d448780aa47fa1cfc74f02b9050e0a1808d03c60bbc1498e5f0072238a0a1c143011a046c17782df116e035c72f886f007233bc3208487073d190667784628ba737dc6eb439f99623592185c8c5211e48541cf4143811a0bbc72f8039001e0b7c43780d7116e047408a811b08b601540f185dd08aa42741e28423142e33bc185832b0682000c79981431366118e3ee894886170a84366830b1e650e7e2c7822f047e24e217bc7db0489078e0f186190c42023417c811d1f5a0e7c3b082f708b6174c23180b685ef1d843a882f9105e159422a864105ee18fc1c68fec8ba7116c68380b71caa355c06b863f01410e7e7d6808d023a046c17c81e30c3218841cf80b71fda))) (q (q (ReplayFast.packedGroup 6 0x194432c82df018e0d0417781a1023622dc09890ab011d031e0098ce1011a185c32c802d08a60b7c16682eb05de047408d80c7050a08fc1958fdf06f2032c67781f0819722dc554844b01962bb44ca8e7312bd031e00981150236047417782eb19c2023401682df059a194432c845319c20be412280c70542423c0cb8423083e3924065c44b108a2d12056ce930541026602780ac805b004c670808d0cb2026401640b3932226644bd898b22fe256204cc03905de06a408a856511de056446040858ece1dcc583402d8026338404682f32382114430e86170ca2196430f82f9010a0a4c1448295078e1aac143830f0e36123c17781a90aca129c36080990fba00b204cc1a90aca0b7c45c906d174631ea016c0991ad228745f68d551a3e246c0164099a3be2bd436d80990b3e02c45ed8d550a49021617780848133348c6c484071b05023e13e83771c1a0a82042c01319c202348e084510c3a185c32886590c3e0b7c16682f9116e06a408d8bd90aca0214142823f06820cac04c853d0166023c38d88f717be118a059c59b117221bc83686f30f86091c5ef866f1c9222841008d6f17da37747c781b2811f0be40478c3f08c62f7c0668e0918c102662b2861d0c2e0be425f8c8b0a4629b426188bd09be0d52042c65903521594228861d0c2e194430f8ce1018e0a845cb82450e3634bc042853d011e30fc24485b516461d5413e80cb09f5023e66384e51a19021625f8a4d0a4643e4676848c8027023c21b808521a2023432c83c70ca2004c22982411fbe0be4868808d0e36185c30f85ad05120a4c04c82f105d208740ec8d610d561dbc24786391e3602cc7c5887901c63b1a059cae1098a0c4a04cc2411fbe4344046861f052a0a2414982cd05be0bac7cb831301322d5c64b81df14c1026617c80b3013602640af88368167325c91580b2819f0dcc0dd40b38a76280c5c48d308027023c04290d1011a0f1c30b86510cb2187c12085ad08a244dc22891c121a20a24149801303d20bc410e86ab0fc6123c3cc80b3062a240a059c48f094e10ba009d0d1052a0a2414982cd01661a8c1708bfb0de6004c64b80cf0aca0c540c28feb04b229bc4f6866f23b227c45548e3a8027004c21486e0819f13f4379853d171219fc4f691d913de299c1b08a7a8167434414a828905261aac3cc8c9705be40747cb8259062629bc6988942810b023c14a8293019e116c12283c705f21c6c30b86510c3e114c2d68289033a2cd405982dd043a074c888808517121e72059c08f0b5a033c22d861f078e194430b82f90e3602cc0ce82f3052a2cd4149845b048a0be438d86590c3e114c2d68289086e0b3435584bb05be0bac11d8a6f0cc61dbc2768bcc833b0674179829320ca1aaa0cec293048a114c144853b1712067410e81d30109067633f819c8167023c14980cf08b609141e382f90e36194432c861f0b5a0a54144823d089a281c9258b35091e003405982dd043a074c88885c91c420c444b18a3e81672cd430f82cd05d619fc0598a4f05ce0f3c4fe40cf811e16b4067808d0c3e0f1c328861703c60a1e14a82931d561f547289071034a237437086aa83c747041498245052a011417c82f305de06a441b86ab002a08c42478d8d14de33c48ec847c820f29744af40cf8b5a0a4c11e844d0d4e36e432c8fc2811f0bbc04782871946023432c82430ca22e5c1508241019e0ae40f1810708a5078e3318fdf0fb6077c00b8508820f40740d48feb1475033e0478ca3011a19441208257050e19641218b9705f2185c30e85830542078c2298dd90eca17bc1e080cf0576041a1e0c2eb12bd078e04686590c3a185c5378651172e160c30f82a1059a47040f18ad118b23e2c37984c3085219bc4f6907a83c7194432c901d1f2e06a41e089f50d860c620f0c82b086a062c0c2819112561cba063c2a1048a07840f180c68cdf387453e8a6b13e61db4545430d8c761c0a0f0cb9711c609141508b9705720c34141408f85be0bbc047886f050e3e5c80e82eb05e610dc16682f90452187c32c86510c2e1874484866f0fae0be430e886f0c2e242430f8f97203a08fc1a0832b1fd6096453681e111e2005c2c381a91f622f7c4af86a90d8d1f5e5e482a1048a275c3b2876f061a130c87c8a0b10b519be32886592496313c00790231fd609f45c245efa45e29bc721408f850e0bbc17582f305be10dc16682290c3e17bc18e8285047e0d041958a6f0fae0114337808f1e36280a047c65905f211440d4808f0aca31044b284e117be2522337c6510cb210dc33783c108a614fc66d8a6887833e5c0d4883107811f5e537901d1e8e405c24781f1089625044a9892d127e298c72541f19bd607c4732460d877618321e0c4510352431c1e045ef85d608a4143901d1e8e194432c861f1f2e0bbc16f82f9179209145cb8a6f0e3617bc6788a788bdf194432c8b9705423e5c5e4924b0bde0c343eb8cf119f929e68ec8aa91c7119be25f84c30cde1d8a536cc8b11c6130e26187c3097d298e4a9851d125924164ce897d130e26ac5cd899a850f24141434a6194de34c450149039e3621e431c442f9e3610ba143c29105f2240c32c86170c3a0914373867f050d240e114808d08b631d47c64287850e470404e861f08a218741ce82ef1205295e4c383251355240e79f8291120603a46784903a3b2) (ReplayFast.packedGroup 6 0x9600186570caa193c2d382f90c2e01943aa80250b7e1c6c38188f71f32346a012c1b3004a0cd432b85690c9e41640c28433050900960d9818d0006185c032861f004a195c32782f904d2078c0438241055a10b493787db06521c2c71c8433030a21e404d89830e190ab68fe8b1f1c8238dc6d58e111c9a26ac4c383210559021e01280030c2e01940c681b304d2078c30f8657010e0a168fe8e54810f000c32b864f086610b40c28191010e1914194870b1e3a27ea0f1c61f0cae193c18e823f0486078c219842d010e0ca46ad8e0e83c71bcc8fe8d391b56390470885a500ee0a145958b2516b2078a142ccb104c2356a134c65703dd06ee07a8b96836715040dd865703de06cc0c68aa9214a47f4074818d1552195c0f780030c2e019430f864f0b4e0a142ef8cad04d23fd411f89da850b2aa47e98a7684d31d5432b86550c9e169c17c85df074a1c74656870310f223d423c83af1d5d06ee2d381b3031a049480e854115523d1c1798fd283671504327818d0366195c0f7861f0b4e2aa44c690a523fa09a40dd88bd047e08bc3918879128637c40f58dbe84d31954327826914023d1a134c5a70b820a147e941b3916e032c08d803b0d061e94554418d8006185c03287550c3e009432b86550c9e169c17c81b3031a09a476080cb116e046c01d815503de044408b85f90d061e940c58611089610040ab84ea84d3169c32786550cae000c012861704d206ce17c902d23a606cc215418d804a0634134c0d7035d0636001861700ca187c01286570caa193c2d382f91d82032c45b81ef121206346308269037e14fc15d8417154a0a8436b89ae8577195c76081bf0006195432785a705f2177c38e870311ea14e4143cbdf135d09a6001861700ca187c01286550c9e0be4134871d11ea0bcc5f242698676169c7e98417154a2f7c4af8597049308fc391418d8caa193c30b80250cae3b0400180650eaa187c6458249031a0d040d082bb1791092601286571d820be430b86550006193c645861f00ca169c48480cb0b06170424781ef116e06fc73e870b1cf631cc5c191fd049207ac2e685728493245c52f40658caa169c17c88cf11ce0bd42f940258c2e169c797800b202e195417c82490cae430c012864f0caa01947a081850866499480b85230a5e4044451825b128625144a9894b128e24b449d84390259019632b90c30b4e00947979017001609a44518943128a33fc6f48e551a223814024806484d3185c32a85a705f209262e08fd310920b8456641bb8b82302a012c5bf0b4e195c32a864f05f21c6c30f861703762af40c981ed035e00941df8d1b0e06092455740258b4e17cc012824988de250a012c6e30d6a169c17c88d311ee23840128703233641040c887d90fb61b745e784930972267a0c9c5bf0b4e3cbc80b800b18220f1423a8191032610943ec41bb86ae0a1c05388f7161d06be00186571d8216fc32a864f0b4e0be412486090f1e23dc47a88e103760a1c05381af168e30f444341bba29a3b041208ce711461fcc1b081bb07ae332c48a840d123506ee44e8ed11cde341476b8d4d037602f402485a30f8a0cfc3f48ec508320bf488c42498cae4534001902d1d8216fc32a864f05f2190c1b988a30fe60d84671824904d21f9438d87c711ea008468287c91dad0dce2c786550c9e169c2df840f19ce22b407282132462132c3b082c686c345347658d110b4a36621aac4a312190d460ff87948407080c3784315957a0c4e120858e86230854180c053102d081e2cf8207176e0f4c2a842e98b3e154488e42e787a21e52153ce0b04b5068e2708bcc830f137c51940f38dee0c8c5ac40db855e414a056c0db21bd01ee056861f068e006480486210c3203cc39887270e3e116c15782db018e068c0ec9241131e23fc2de83a11d1601ec0c380b518a205ac1478c2d18860a9c4aa41d98d1a1f02079c2db03b2026c17380f285b70b6c80b42e7815a07641a3803b042e0a8a0ecc347104e031c8fc41bd9d6636fc74f85a1037902b630f900905ce02b431080c70482068c897845b055e230c12b838d185a0762056c5a7015a0d1c29a8956815b0b9c30f9009018e44bc22d82af03b232040568c2c85cf3e7402085ab0b890b6e65185d4857700e447742b98076048a150c48f1f62124a079c0f3008904ce088813285271df42d4871f0c2a193c5b88926851318fc2188bcd1e210a1e84791cc850b06d47dc8e67138109f62b185650f12115212cc215211d08ee038830083e3338404641e380621ebc8284093805e1eac04941d98bea18842f885bd0ef61d8c38f86ea83670414012419d8b4e2e420cac5bf0329065e46d814682bf148c23987ef0aca1d548b84159885a10cc0c8864482633ec47d980c9024504761488a9e820f44446fd81e681c747f42cc40cda3fa2f642bb40ad86ae0d440838aa8811f000c047865708b6023c32b808d11ca209c8858f9d0efe0d0c00786a70a5e08a416d80ac811f004c016808f08b6114c328861700720bbc08e811500e6397c47788c1009e3c7a047c013011e0bcc2d6829505120a4c670802d05be0be404680c708a619643288617078e2a9438d80cd0156423c31b867710de278c5af40cd85be0bbc08e88b720da1cec1bb863b171239f4065c00f002e01ca047c01319c2023c063c61f0119023e0098ce1011a)) (q (ReplayFast.packedGroup 6 0xcfe30e8a46867723ec1c9432d88763c720b6c01902d909a62c38268862f1df430d4227836e23e209ac7850dde27ac63240f585f2461c554824f230e03d43be81351552009430b861d05f224d4104c34105de070c07481a10d0a18c490482091a1104d64c3918701ea1df44d5833f134a04d48c38aa90c2e18740d6c2f90d0904d6574916e81eb461c09a897d035a0e8c4c3833f134a0d044d48aa905f2092c4cf80f505de20640d080710413398419d41ad826a25f48c38aa90d120de421b833f134a24d430f80f3135504d68c38aa90d120de421b8135126a187c4c3833f134a0cac55482f91356295c28a9003059a2ba411391eb062e075466f4135930e0cfc4d2832b230e2aa43448379086e067c4d482f9026a0cb410483690c3e1c6c10d899b1356075c3b78ae912da1bcc2ab81ad133e19ec89a433f930e26a43b9918715521a241a5878913360de421b84510742256c4ce89350a9218b480489ab06ae268c83086f50a0a210c8c1833f0e9625f41b9896c8413179c2f082088743461c55486890f120de421b845107420e8e30f89aa8743266c1ab895b133a04b44d142dd85ba089a1bcc0250cb90dce35782dd20b626821b4c08f0cb90d5e4c391870f120d5c1b0c1a923690d5e17c918715520d5c127c8b1049d0d5e4d48773230e1e240d4856509fa24845908f231552256c4cf8935133a26ac34085490c5a0bbc2c08ae91d1a1e0484b897d235a26821a7c63308a50cfe1a787670d621d2a19dc0eb15d50cd65238622863717d49129240861b0e641ce8b2685ef009482142f599460232171c2e31bb616746e342e38b3e169476740078072001a170ccdf05450b1e01c88a8858b0e34046836885874414270858d04de122c85b88da819b2f0c7a680cc8577106c89b42b98c0e1384872860b003a122c1d1857f0e56196487b42ad855a14742888a26855b28ac5a442a5861a137a149c5a7131e17b469d85dc816b00941ea405b838a02d464b805700b62e62138c21b0ede4822134c6bd1879084e6648d03080e343a0f1cbcd05ed07260c882c718a906ee2c488d4836746a46a785ec8217042c161415580060552041c0831c8906be0eb8874833316b41498a4a83271e247f9418d85f2385a0c0c3411cc1058e0b18a970a0a2a020b1c4ff1175037e3b0829a81a304ec24540cd805e447a059c3db128502563c382e3012902b649b897f063e2622043c18503220ae202cc0b7224e0f52012c6550cae009417c88af01a2193c00188e100b23d040c0831b030a066404380ad0bd615a48089265042622f447a88f70c3e078c10b82cd0bc2169c2e780b3035e21e4066853d141e1afc5ef86f9166103362478c8b0522184a059c5690b9e0be46519017032609142918433063a241440483ab18d626244c584390165016632786550cae009417c88af0c2e02b410b85a700b203341ce8f2f032600341fd901d086503360dd80590c9e195c01285e103c606340d991fd07e6195400182f9115e23d447088f70c3e02b410b82130b4e06bc0b180df1ef603320b1c99f09263dec29f81630db906ee32786550006195c01282f9115e23d447b80ad042e2f7c64581af133d06ce32780030caa195c01282f9115e23842f081e300b2063447a88f70c3e02b410b821303d2169c0dd81b3035e174a0ddc5e105f21c0c06f90b509261aa477c41b38df2033614886dc80b30094056821301a2193c32a80030cae0be445788f511ee187c0f185e10b4e01645c191fd036606ec38186bf178204fc0668f79166103368fe80cd1ca906ee29d81bb194647c20ddc53b0a6e23d447b8c8b179e058412241b38c9e19540018657004a0be445788f511ee169c06f81c881a3193c32a80030cae009417c88af11ea238447b86170c3e078c05682130bc2169c11f8d6700b22e0c06891fd04d206ec06f81b284d31afc0c5825b164633120ddc537037614ea068c1e3004a178432b864f015a084c001865505f222bc470823f1ace01645c188f70c2e187c10b85a70ad23d040c08b970d7e2bf41ce8ec1120902b601280030cae195432785a705f2185c45788f711ea02b406f8cc701a1037e25c839d0979034632a8657004a0be4457864f015a169c04385e101a2000c47b88e124ca47f406f821913ba072622e81b3a02e2d5206fd0c307be3a446eb8e551dee39c47028ecb08e2072413840d1815a000c32786550cae009417c88af11ee185c04385e10b4e041c10c842b00e201bc5c18ab509ee0632056c64f0006195432b802505f222bc47088f70c2e187c04385e103663dfc0f1818d03de09a41f98107043210ac03884330e1a162c06880ad01be14fa134c0250cae178417c864f0366195400188af11ea23840438bd913ba0864564829e820f22b4852810683c7185c32786550006195c01282f9115e23dc2d38cc68367169c32b80250006193c32a82f9115e23d447081b3073a0a7a0d9c657004a178432785a70c3e000c32a82f9115e23dc47a88e10366090c14d41b385f207bc0d987030d7e2f140c0813f0bc906ce29d8537179e03ac0d5418d9a3605664498c40810f063415280250bc207a400186570caa193c2d382f90c2e22bc6178c5911ee238447a82c719ca1c0c7ac82c5030643ac0ac82151e8247f40438d10831b0b7401240879ce23bf46eb8ef7017a1762032cb4709a1) (ReplayFast.packedGroup 6 0xbe466f401f810a01c4037801f05f2028c099809f0c6a071c00e8aea8147007c17c8085015a028c04f8025032201c410d81d3031601bc09e871a815b000c042801f013e009410d81d300e218d417c8feb015a1e240d481c70e3608fc05f829c815b027c30f801f010a027c7f58241004a1ee410d8635015a17ec042801f03a63384038806f05f2038c08284d71f32449c144843107e628f2071c085003e074c0f480a7020e02dc92480e2815b027c04290d9004a007c3dc8feb05f218241d080ad19c207a432c817f014e47b4313417f8006007c17c8085013e3fac30480250436074c31a861d10e105d600187f519f102b61128ce1003e2adc117823f015a36744dc817505a22b5450a8b0110e62c1a0bacaad140a2b044398ac482e7000c0d08af8827b337c86a412b800604940388cf881fb11044d6409f936e007c042879300c2073c0f4898912fe25bc3bb809f01a6037407680e901e2071c0568937135e189431e863f033626b42a480fd025626ec1a1862105b21d7c41984fd1336197c409845508820b440de412b83360d2c37b87bb0a36204c7ec82ab0f7903f6095801f0cf6192c4dd86f7203d027e00f80850f26073c030896f1312027c1a18209164e0a6415189b9089a26bc87c82d11201027e3c98085003e01844cd89890eee073c4b7897f13760c8437b809f0cf603f44dc86b10ba20b443698897113e05cc4468815038a1c5c236908f09fa26d422a925681fb007c04286910d4207da04fc97f0dee0c843bb834b12de021400f81c3194e24dc13590f90256066c85e880110061ffc40287f71016479416889b9103a26c42a386b301fa22d40bf82b70c4a027c92c406185f20cac0ba822f07c6177409e81390b1e018466f8023054601c44e5877084130d0c62e41c7838e19d20fbce0b0c6d073e89981cf0eb6086412d84650475051617c80e910320d041044085810a1e4c1bf40858a82021400f8145058207dc13c808f050d07de22980251fe505160a28944839b337c0924145810a05144c481cd028a262416a8085136a1df43a6874f003e18d4125906703ee26c2125c0d710de29da0e6c9b50efa1d3400f82d51376073449b833112fe092c43489af09fa140423d8137046e026c80641f7803e067c4dd896f039a24dc198897f064247848b2880f03ee4082143c945004a12b2002c103000902160a286c9003e021491a8cd7211d02164a2801f0f1218d430e808521c600941b490ee810b007c8e081450d920b0452a894513361e2431a808505621f74437836906b9021600f86170c3a187c160808505fa25143c48635028a1b2406b80cb074a00ec01287dd1f7222e433b85871f16419c1b08fb1180e0a1a160c945028a1b2417c861d0c2e30bc1608fd30e8d0b0600f82f90c2e18743ee81dd07550ac68e68c90849f06a43fe4085928a007c31a82f912fe08bc8118257031606140c8824f003e18d44bf808504d60cac1b64085803e47040a286c914aa18d4199822f04ae07144cd80850bae25bc7a282b0849f077412787050e35093e0ee846705820d4a0a2c145049e00941bf424f986226e20a2c9b9049e05121bcc7911809093e00f824d8c2e0be430e87910f0618d41b486ee828b30c41bf401f8f26445c001844b05f2051400f8989004a187c4dd918b05de093c07a806f043624dc19286170c3a33840d69209222209344da8789035248d413e8b1500120cac63d424d864a14548a1824d05a211e2139c78906c1093e075918b06820bbc104c07108c5051612789b8803f262430f89bb135e000c12789b908960bbc3b982f901421c3c3408273136a1e2400f806f004a185c30e89c3041224dc0cd83250a3605140a88478803f000c225824f01421e241bc84510e1e03d4177918b1e4a3e74227801f1dcd09ce12789b90d02112c177877305f2067c8ba824b10d62264139847900de20648c589370b9e0c9421f873f0da111e64bf896f05ba47ac66f424f85f2112c127911688ef187430b8783004a0be437344758c660de21afc41b06bd016e00187dd03d211dc72984791c8e30842028e6900b6205c23a447999c2083c0018ce1002511de23b8e470fba07a4090867e88ef36c43ee81e908ee014c3038385036a22dc92f80cb00e60acc01d8d3d082239a48728d791fda41ba23bc00308eb004c107446f800600f48719077116e23bc2be85b107fa3dfc56b43dda2320f72231c2f91619117600185a9004a1cc42a7862f0c0a2344149443b893a364a21cc3cd23b510be2d591d487d7104c1f540cd882a03320a8d0d702a2229406987ff1b2a0a7a216c1d108ed10a613b89e6869f0d3c22d441980de01c401144178b821a2a1fdc8e70ddd0d963bb836487b7328c0b741f5809616e40fa8c4c84bf24cc497825f12590f462508c35093e3c22028c00300a10f3e00188c087830f5c44d430d80320c34114808d0dc6328c4138199001a1b32186c5a7061a18644cd85a7078209041e780f51c4a296c40d8d3708b62f342088e2e879f08c42a58aef211e115449443c18b4e38b407a84850782161c2e08596878318642d380190bda06740948c7c875f3f6c50b43ab960a160a1d2c98d00e507962c38b0503c90e8e2ae87290a7d0cb60c5832c8743009458443938b3a47ba1b9c1b50c8109a62ca826886af0d6407a427b814a48ca09cc13904f5)))) (q (q (q (ReplayFast.packedGroup 6 0x15142048861012502e600f8c36812715142a184090a3d00c600f8bdc805b30dc0188303005a181c116924b001a2f644e68011202e16bc2a382b91046114429190f71f1a0f9c70d8960805b00b45e88ca10062330c61b90172496007c2d790e30812024c5e38bad094a2ed2049c01f08122a6c80b848f012632bc2528cba812701e42a4854524ee215442787b70f9e20d488983ef0ada024c5eb81ff2241024e5f98bd317e208fc5f54031860630dc1598093003e101c65080310496315c63782f7186e0d6c65f86071986064404982f7049630dc10586cf054a325420d83f70dda15242a18b6f16ee453c58540318496315c17b8cbf01260acc61b801f080e104411f831d05ee092c0c88cc30a92150c10586cf054a00c45fc8c0317ee181c20d83f70dda2dbc2918b7680631b3c00f841100621d0c0bc873d037602e42b887c50f9615d479a88830ade1c6445287ff060a3e8460e409385ee0acc1258191186e330c0bb873d1912312c10586cf003e053c18e823f17ea304c0dd80b900ee1f143e585751e6a220c7d0856f012614740a8414f998630dc159824b18960bdc6448191005a15242a28c63029e32145fa8245037602e43e285750cc23cec63f81a318f201e41f7414f8a8a150c388814f03c2218c29042f7986e195c15982f7003e0a4c12e8c8285ef0bdc32b85a70496188c3bd83378dd60cc617c879085ef30dc159824b1986181c30482f7189631e4609911303c220ea17bcc37003e181c15982e7880e328215cc6d521610ace0168bd0854b0f2c52483b084bb104465d424b811e0c0a0b3c34b054a139c38184e30b96059a0c8c02d198630dc0c88c8283c31f3c5fa81bb8b4607f48904191a4f62f4424b8303091e007c2038ca1057232ba057cf65076100b60578bef1986090c22f8241181e00b4651819108b6309c61d82670b4e1f1479d911318561f6c1f390f6815f090c01682410a8e150c651808d03c20fa41f2844307da099c0fe87c51e76444c1c78607226e1f6c7ef81bb13a202bc4a641bb994602341218f8707ce0e344b0837b03750786651808d0486116c22a8f871fbe0e344b081bb03c208642e0924103d71e1442b41e188b6328c04681648377088c0b2c155123900b61208cc302ca195c0168c0f187606466518bef184e00dc42f87c51e723cec8898c2b057630a408ac3cb076100b61208165005a114c7ef8ca30cb2195c32885470a86090c30e86170c3e2ef461c89cf05f20d2c36a82a50e06172c4c9811501ea064404d81bb08fe13b470f4191837e3c6a08ac99320b20cdc0c181850f4e3de426c8331086900b60b285490a8a11444df861f0c2e1874121816508a2007c32c8241012215240bb873d0a8e30e4791802d146e2b944368b72805b325c32c865105f20d2c36a8703005a172c833402d9946195c08a802d03d905960b287891946110c12083e919860f9401b885f0f8a3cec889838f08ea44da0b2cca3088609041f48cc30a86090c1f28165006e217c3e28f3b22260e3c3ed8c390c3e260417b9136831f114c130855d0581045600381a9037e092c08a82c6831b16fc32b845b138e490410b893d217d06262a4854700960f341d941738a92151c0f583b882cf2e9c0f0415782aa026c231413380960b9a091cc7d0c061a64317410183860a7a075c3bd0801001e00380eb011a07bc3c486510cae0da2073c82b07b9001e0d084c90342059c003810101ce048c0c4813300721562099c0070202059c0d080e7024603fc17c81810045040617c800b002a04040ab8aea800f0be4003817300160054099417382ce068413e800702fa0be40738123119a03fc01c8ab281cf0be4073811102e505f60d082f90322013c0528628800f06840b3811b02fa062c027800702d105f60b38115034210c409b83bd17023e3411481670236045492b81a104fa15943a8843502fa00e412e816e81d7059c0d09077007a306c29890a90f3203ac13e8751022a05f40c6806f015211bc21a418d8342059c83b8531183600f407582f9000e207a0bec2f9084601540b9416781d205f40808f9703420d040c6816681df1154847883c81d70be40d085310f3203ac48c818f0e9a1d4409281230072040407f80ef0566403c432827d11da264a220c7150c3e1adc88a443f8d4a1a5431b443b8ed221b2161c7330032066210ec21d166e088a001c00305850fee00183fa8863000c5af42b980060ae2152c0030549066600181988527000c149442580062b220c3c003030d019600180648027000c009402d800600b20cec00303390fce0018a32832f000c0cb41e1800607821e3c00313850f0e0018846877b000c32241578006055a1d5c003198d0dfe00189f4862f000c18b436d8006231a1b0c0030ed50d76001889086a7000c1de434b8006137a199c0030c1d0cc600184c08643000c67c42d980061c9216ac00318bd0b0600183c28563000c5b842ab8006164214ec0030ca50a260018830850f000c212425380060f1a125c00311f908ee00188e883ef000c47241c3800623820ded09f08e62c620bfc055102d04f600182530dbd04ce0748aea820f00e464d4105893e10ea07bc0e90355038e00780f712e5027e1c6824108aa027c13240bf82aa088a042c00d003a071a00fc08505de007a04fc58f1a01007e04f8085003e02b601282228147) (ReplayFast.packedGroup 6 0x396416d80c700ca0be44b58731068e3e0c35683af150622dc1d3852d139901961a28065012603da032c09b00ca024e7c180838c3e08a2032c0e9068a118a018c917003d00b625083d1020a363a015d0550725006e00d8b49144e146c59c401b8a1a34ac59e4003804a299400184770b5a1e0c17c86e30d220e42001c2f90c2e023c1d040018062000465d800308ba00b2000c0930606000405c400380363254181824b00ca018c01680310006315c600820f195e080c5f3828f188e008442980bc80073004016866b00ca00c4015824b00c6083c0418cbf19760f6425380030b5a44c436480211ede1f142d98f3b0f1e444c60e40838062019465f83d90d960006000840505763282032c03101062ec404980010072397c1088c0d186e30040328f6d08e1024e00d8c948107315c5d88031197e30041028065169e20ea032c0010606006c64a808301263282018c02d190616c40008f491905006e00d8065006200b465f8be7022a20b460087cf052a32dc62b401b80ca00c400d8001195e0c0c65f8115015e20a4247849f106a000c049d11304823072018c02d006219ac012808181261ccc04080190d0d024e47d85dd00f10206161871f1a8501e634385a9248205dc2c14031803600c463f8079175a06244148835105a1e841be8001005a09046198c1903ea444c6048179193901e6012801b005a16a400082410fbe30645fe8c0902e630ca001c0011976000c6504065990600c601685b10036000478784ab195d006e000802d21a2320c000802d006212642488be719760a3c14b8c4718de3dec37c80811942006c60e4031806211ac05e802d17ce0a3c6234031909a1fac0c48093022a00045d88c0d062232fa000c02d00620c0c03c815d029232540008be7093211ac057884d197e1fac049817918190006016830302ba0194000855f01aa32ba0a4c3030002057420d819900c90356270826f032d019603c8be719760004016830302ba181c0c88ffd00ca00c45e885450a8e10440a58a2d1462042451740658062019424f8cba80cb01e45f34001977a15242a1815f16a6151c5ad801f121e05a406a84fd00ca0c0c016867b00021d243a1873d164a059c0a784210776060c5918ae3029214a45b383230e2e22ac44286970d462d94326871b16c50526016806501aa05a403c8bd10a7e1cd45f3814918dd060e25384e309960e8c64c414f81aa0194016814f094e1cc429f414f82be053a0b3c54302be15245a980d50606138420d814e82bf0354181802d0a8e150c0af82f9034a059c4e7415f8606114c06a802d02be0fc42a741698606116c032854311e6152451c854714820354181802d02cf18cc2d686590cae185c0b340d597a200c42a1825d1369019603c8b35005a1cc42d681a500622f442a2854301aa2d7429b8407094e019487b8ca080cb150c2a2854716fe248c01685ad0606094c30b871b0776019206ac02d034a0c0c018852b01aa116c39885ad0cb218cc01288b3011e13720afc03105ce2f4203cc07902bb00c45e882e70171053e5c3814e8213057c3a7816880f30424181802d0b5a181c0c88079095e068c17c81b502ba01940c1841b0aca114a0dac03117a2151c2a181b504ba2d6a0dac3030a92151c22889bc834700b430391e70d4e00b203cc02d0606181c03c81918b5a1c9c32c862280f300c4181802d0322107403c80d50c0e16b40d187330e3e00641a540d58a8e150c06a41a3860600b40c8841d0c0e16b43118b130cb20be41e3829506f1064679f8297048901e63038303005a16b403c845123ce0be43bf87330e3e0ac42c1876f0db90426181802d0212064422887310c0e479a0c8c02d096a00c42a385430322035606a8b4083230c0c084841b005a21745c34109805a12d442e81a30322042421386672261068e0d181a588a60c0a0d1c30303330fe4130855f0aba0a241604191806215242a38b6b16a20e1c59740d58a8e150c5ad838716f101e6147802c806300c464180d517a20c0c01685b1073212c424790e3096e2f9c5d88cbb197e01e41e98ca1045a3252018c02d190600c40c7c5b10c0e0e644138025002213d434d8198806300b464185b117a200c40c7838f0cae1ccc8b0862f0c0a350c44a418f805a12dc0c88bdd047a063c5f44191805a08f40c8848f095601e4659846b109e20d4889823f183d0646226802c806300b464185b1096e2f4411e8399140e123c0c881a300f2102401841a38a8a2f846338bf9070232720c8c54518062fa463883811965063e204801e82f317040da8657222a490430381d906f505a63a681bc82a3195c047821a826f106c02a818e81ab320c18180d5005a15242a285470a8616c40a8817909fa06440d18b4316662d044838cd3026e1ec43478169077638a20d1c1511d7a06940b48137005a16c42a28547167e0e645038a0d0f3106460a884fd1d7a00b42a28547045a06440d28169026e2cfc50384d2832308b40a884fd1d7a00b42d885450a8e150c1cc8b4310962d020bcc02d047a32ea0a8cbd1005a16c411e83991e5e281c008815117ce052c65d4151805a08f42d885490a8a151c2a18a1f144e288c5128151077608b427940d5805a12dc64140bd8cca02f406a40af879602bc66641778c0a350a0a8d0b10e9e057a0a7c5470a862d6a049c5490a8e25da03cc0790a92)) (q (ReplayFast.packedGroup 6 0x1f62059c53f0f59025e37185f48117022c5df4093958610a485d4087933603f44db408192160cd203bcabd152a10ca03ac04901e9013e02a804e80d700340834019824a00640d5803915d5019e2998a00807f0a54175822901e2323407482eb0522495c08c81130236009401f83d500363adc43c811d01d6287201fc03f079d018e310812f00ce01a410d87370e561cc403180de80d3169c0b440678e561c843988c7d11d5018e30181ac809b1dd47fc88890c910126024804d0c6a07c2026c0490236035c1d28257049200f4117823f011a031c2a080250fba250c4f680088093021c6708048809717447584049a3ee18d431e834905f2012409486e880931d447ad875b2036057431a87511eb609948fb80d7182a18d484e40279c5a007c0138cf500ce438c7168dbb004e33d4740804b1a8a1f4c203840d1d1e3a4409b8e890092190c0128b611d35012e740804b048639dc1208e151c5a36ec0138cf500ce01240df8c97076e190c30b802502aa01d41638e8f1d3612b46be860116c21bc43f08e891d2a39ac2e591968097090c013815719e901260138cf500ce012c03190e31d02012422a8105009a47b402a841b1d1e101c6a282c702ca22b2026c04b00ce009c67a806321c63a04082838b07120e1c02484550fbe05246f78e89009a16e47168371211e03bc3cd8dbb00d61de412090cb0a5e1f4a024ce9100923d9a031c105004e33d4033806321c63a02031c04b00ce0e140318d450fa610342038e911d1e11542af855d0c0e43dc20e8e63083e2484412854f0e4240242978737179a0d8491e831915ba288473b831f15ed018e1208dbb1c5a0dc470a826701ea1f141238fdf1e6a06c489b8e8e8097116c0bb4049804e33d402490c31d010126716802719ea00940248e91009607a46f78dbb08e21f143f6806305f201a474485bf08560abc01292410d7241040bd90be80d336ec23887c51e720e141e48c870c4e03d420983710bed018e6f7802719ea091c8478c23225a3a22025c0d7158e42942fa920d1e2d012610a85c12229009e0248e9b004a009c014c08104da1a341f1402780923a6c012802700963a4412080291d02018c0348183079a086474485c10b26017c0b1924080d33a740248e9b004a009c12080291d0236ec03182a900421f3441085b706aa123c24e923d1afa3a640b08243218a39dc5d0830d10f1012e0248e9b004a00a47408dbb00c60aa401087cd10421694013843707ae0f042db840b07fe3a64303854f220a149a014c02700923a6c0318df30051009e0248e9b004a36ec6a28063055201a470a8027222a46fc03b8e9100823a042d2843922b2012c744407780c6012474d8027004a445410c91bf00d238541548dbb1a8a052c74080771d120a1c3f183eb1d1d01de0348e151b7635140a58e8100923a6c03182a9026603342d18e8f031e3a72013cd4500d2385403b8063055238b46dd802700923a6c2df85c11bfa37bc3bc81ca80d3012474d802500c60c6c11f8e2d00923a6c012806306d601a42f1818304c901a60248e9b004a06dc033812300ce18240db80251baa432a025c5bf1d0235143e9840701263a3a024c0491d22173c0318e2d041a088c05940498b9e018c03380491e923514111804a80933a041ec85cf00c6083c6dd80491bde2edc31387c51e7201a4747925f1d12081c5dd8bb280d336ec2e78063009237bc2038d4504460c5404b8e88809307142e780630442060c6dd8e2d0092167c1a8404b9d36060c67a80671e5e012c0068dbb1d1e159c5ec8bb71d12104c5e5404b80ce04142048e9909660492014c18d19ea00942178e890096060c6dd8029055204cc69f80690ad63a743d18f39076a10540c78e8e831b010474841838306062654d8124830733d474083d90306009474d418380ce0f341ec8e8923aa3a6a0bdc66b00f105e64f283ad092905de1578e9082eb00d478841098a4604220a7c5850afa05a2071c5ab21c6327a020c5ab1e5e05d41cc8657029e01048b081f7112a116c85f86bb01c501062d58f2f002205d434383990cae053c00680410f7e17042de909d06ba0ddc522845a82eb16ac1cc8657029e3cbc00885870b1a09b435a83e30df60aac1a790bf067a05ea0b1c45b08aa42fc3c28fdf0d7624e2057c16314fe02bc54841738a162a5c28b8a8882db37a44a1416b8b4e088a08fc11f04b5057633e82d302b905a601285ec82cf16ac58d90130bd9057e012824c810f0e94043825a819f0804067415d92a2265c1678978829f020434983e2819b100c066414b80ee169434f41498b7e063424392411a8619a4040412f85f215ec2c281ae822b465c655410d816e33846854105803e38b207bc7091f35035622a920c817f25744a640bd8fce1cc41f140b984f2077a057c511151d027e22988b7000e06fa027c04f0869026e08b817481270d7c0ca841b0016005c086845307f2157c1b6407b835227fa01bc421077d00d6123812f0bf90006000834c806700cc01a8da8806700dc0198d7080cb0be404d807b012618c4111821b00a61e7c0d0834700ca1cc40b680bf02d5024e04d81a1012601ec16d834700ca0be47c19009003e1cc4393871f0c3e18644b582c508b609e418784010482027c19688b904a9026e16d80c6812701ec16d82f9018e18643108a190c3e4024157807b08b6) (ReplayFast.packedGroup 6 0x42e54d8eca82131b64348813d039205d2082c0ed037103ae12c912c80d31bb43ee82550c8e2542020c04100d2009480b89d90bb9031622a902e817f045c01d811b05f2109420f8320817b0e1c76a86cf033102e646c8a12814f00ec08d8fad014e02e4053811b08821bb205cc07300a617d43ee89510f6601241c640a7807601cc0298e5f0196046c25b828f02161a7435286951f5a17d43ee8167129e098c660409d82f235f2016c2a109260314016406b88b601aa046c6bb1f5d0206179844114a101d666f8a0080db30fc05b405785de015a035c2af1ca9015e02b807500d606440369129045101b603586a7032101ae03a808d09ea0cfc02b81a90bba18bc1ce8f2f19c21d6480e800b078a10d422a836f04fa15a405e809c80af029c03a808d024201b4035845b19d6395417a833f05f2405c797839d003e123c005891f017208a40408057248e0af2040c33d06ce020205cc33f06e61774865808106a6056c12240a780ea116c053807503e1029e053806b00ea01b466e8e55003e0234023823d1df1029e03a80a71f5a08a2053c075011a0cd46518d870451025e3288e54811f196472a407780aa0fca03ac08f007e01b601285f5012e222a035c2af004a0abc21b803e80af055c0238ef8808b02140e3841901da01ac022403f85f2187c30b861d0a82053403a803f00ae01b400f8633246a01dc6519017091e029c07a80bf088a33ac091831d0212129415e40a7a14a18340534077829a01d4036839700ae150430e86170c3e0be403b87dd089202e48528fdf014e09e402f8f61044e18345e68161030502e655e80ea80ef053403a806d0c6648d402b801f059a150430f815702ee01da03ac54119c205dc03a8ce1116e05343ee8ccf0602014c32e80b9020a2f6400f85ff13a502e616f80b8829b150430e8617029a33840f7817700ea1f74667805301b2261403991fd00222804219407583de33840ab8a731caa03d403a80d70c6a42949248301122d053630e8c9f07aa050e1078942826f08bc8248fdf08a61972091c94d008e0b34801894082130b3403b80470212250405f8953063a0b346a4808f04be0f6c6cb4109863a3f7c0559023048205bc4f6407781ea29ec5338a750156408c74b883e80db009404781ef23fa01b42d78f2f001a2f6430f9017194600fc7cb805705fe007c084834100ed04267cb906500ef13e429d8e5c80db00fc2a08057011e07bc8fe864307aa03d431a87531fe603d49248247003e33ac171810913a6084c03680771a41042607a831319d603d412190490212462c75241099d623a7c6df8b611d4501de171884113a607ec174806d0b9a1f8c6a94057804a023c03b8f0d0f12015a082c789050901de0f7828480af0bbc72a81570fba0b7c13c8056807f023c30f803f03de271202bc1df00ae01da06fd1031f260b5206ccabd10de22b43ae8f5881a30094018407980d21a4403c4029804a00a2018c2f901a2085c01885a70b76048c8d4403181b200a406882170b4e0be401886190efe06744648a9d0b7a0a4c1ae85650ac2078c0c281b308a900c608280d90052034410b80df0b4e430c1bd85dd07c643dc0a790bf127a04240c2843508aa00c465880871ca9042685f893d03d60be4911920708aa10d40c58a0100ce12a2082c00701b3036406fc0d1042e090c0aa80de81b30be40688217020a17a4014810908b6036486189168213181c6ff90f6820b116c06c90c305261b5a068d0c3011a034206cc2af003e04a2068c5f5197a0dec88a80290ef61adc37540af93aa099c8698d8481072efc39680d080cb16fc034404b8aa6378c0824047808e0194023804b000e05ca025c04b008e050c057404b800e011e49680830096147428380471521020e02589f113e614745454047925a012c33c91c10096147433c84db021213f45388c93035209cc07889510ffa2a640238a5906ca203c44c80d914f5012e1a181a3034204dc0d284fd0e8a146454486ff02e2020c4a8861f14ea05b42fa845b00962a4a041c6ff09fa05c40a68913171209d407886a70eae020c6be4137834a06840d187450a3204dc54441a5834227dc0d1c4fd1f8d0686289892c82132a440848a8c80f73e4c573807a8333405c76b419782be03d20bec17d15cd065600581da8323187c128418f85e208220c6c00b0859052635b83fa819303240a440378b8600da0c1c57f04d104be172812e8303007c2ad417b803e28220bbc50f07a905a631083c282cf0be443b4163840a2e54234416183ca1aaa0abc16d1289052e2e5876f0cb210ca0a4c4cd18a648c20a1c34105d904c648e8911094e1fe42418130826f1bfc2948338803306841a080e903020062099c6910d4218da094c45b1ca9047600f8fec82332a0454380af0a2a42d449b411386e2150422d41079a8623ac64c86b502a504163c586a881c7038c66886ec802716bc1ce8105008233840098124820b041c082801f1caa16bc4a282af010e0e644ec8e4f09ea11243ee4107820a007c72a85af05f20abc04390e30732276431783e3219613d44288adb0b1e059c10e4105820a338417780ac820b251467080250cfd03f620d819908a503be03f8155059a2da2075c0b701e9037e01482a280ff06fc03f807d0862009a066c459028500460058011001a337a063c42519bd022e40880230116))) (q (q (ReplayFast.packedGroup 6 0x4c00180210a82032c67084510cae00ac7f6801f005e2504023916906b627e40048995028e14fc14680b1091e1ed45f6402f9fda07f45f6402b803a000c303800d004218742a0805705f20e8445b8ce108a2196432b86330c860004529817b055a21d40488c5919ee250c19485b30596016c6d781631aed0076303800d0cb2004c17c8003004218cc30e88b707fa150402b83a119c2107c2288657047602fc73184f109de014c62c87dd003a009c4fc8ae88043015c010800d0cae004c78d81428043015c0c4400d804a0034009810c803b011c08c400d80023952001c003001a000404780971caa195c02b80ad041e000430b861f05f20e844a887b3233a0f1a006c0030c3a015c64f800300260c2405a40038082195c67080130c86015c02181e9001a0004001801d1c4a38c46d28e270056008200ec04100ae114c1b88043001a195c10d86590ca2185c30e861f003a2ba417c814d02220b7200ec2f915d2241462c81d70e050036020865719c2004c08e80410cae3384009805723da3fb402084530cb23f0c020804300ae0be432b821b0172014c229855f001a028c04c812a801b010402180570c2e0be403e861d0ca2196432b821b002633845f680b90072355401780530c86003400e809f01c224e42d98261019e1b6a01cc07d0082195c02b80430436014c22983710cb2194467086170c3a187c00982f90006090c01c8165000e027c0df87a701c202143b78859001215e4140835b0fe22c2c50d8b1d154604b458b407d8082195c02b80430436014c0e281e908a619643288ce10c2e187400982f9017a090c01c81550352001c04f81bf079e1e9c070807d01f21dbc5f6885900121bcc27e835b015e03bc3e5826b06fe1fec40382a305fa0b5c193867b0d620adc05d8712817b010432b80570086086c02986590ca20be405c80bd065608d405181011b7a1dba05ec0b90d92195c02b821b00a6114c1b886590ca2338430b861d0c3e0be404f81e71272161c7c58273180e02f44b840b98cae015c10d80530ca20be40428136813f015c09789c08087015c020845306e2195c67086170c3a004c17c83a10352010c8f68fed17da07f44a0835b0012057461790ae808722dc5ec8041013e3384000887b1335010667080131caa000401280b68027009402b80130436009400980410bf6185c30e82f900ae172c02f88ad0fc61c6c319822300e2010c1d5848101c1010e81d810f0a063d62020c6590ca2185c30e82f90082172c02f88ad0e36061c33983aa80830544009c05705f2185c1d080130c3a009406c80410ca219643ee895101d2015472f80d7116e05fc0c3803b0f6619a450087d11b790106012803e80270094020803f004a010c00988ac8083009402080b900ae034e456821a8173010421b831d004a02e402a88ad0752035c45b817f187e1f742a08567246a21ec0c040b980ae187411f840f0171010606980250086004e0208f590025034e012805701d201540698cb9180903a602b861d0c2e036405cc1ed153602e2069c6590ca20be402b8e5f01ae00ec48e80d30b5a0c5c4d986ab0c2e183422940d38cb2194401282f900ae1ecc14f8951038623143ee404380ae009410d4041899a00942e580570c3a004c30b81148027015c10d823f01c9003e21b800f055e276480b400f8b5e492c31186050c5e004c021803d001e0abc02b80d300821e1408340d38446083c18540b980ae3384092409d816e000200bc2f301c5001600e800d0ce90006000854100ae000405c8005002e01863ee8942802f00940004005800202e417c8061000a007400b80cb0399018600080f50c6a02e40af82f90f12185c30e80610123077445f400581ea00040af80b9000a01865298026800b000405c8025007e10dc31a861f05f208dc85080ed000a28047f59023044a12b4514400180021e4c4c34023827a086a000c35904ca0bbc0a2801f06ae0d64132806112fa0bbc0e780d3134e24d401180910f4e10ec4d58343029e0a0c34a867105462e2c0004023803e0d5c1ac826500c225f417781cf134e008c7ef8245133a11541a1843d135603cc37b851d134a352c9068ae880470d6413282ef06ae0be41188023002203a466f402386ae0d6411882f904ca01844be82ef039e055c0748023027226ac1a1814f031e2c9c15190f904fe2ba44cf9131073602720abc2ef207104e617781cf06b20be41128233060e1ffc405915b15d204e491b81d31072196a09cc5e30f8209fc60b40e9802e01bc0e388d703190186177806081a7067c0cd89a5000e24d2000c35912da2ba400080e91269000617c835706b20994008813912fa26a43588b4b01a6066c18f881323c213f4405800101ba071a000c6250ea218f400089ab0686192c5c74139845e0cac09c818d1485053e1a182ef05360a64383843e81730bbc30f879301ea18d401282f90172064c04282230436014c09bc0a303a6040205cc79301ea02e431a8025065604da05cc0b90f2603d4012863505f202141a082230436014c05181d305c20a64336871a817302e4012879301ea480c68a8ae9004d02e6012879301ea345421b814f004e07cc0ab89e901e602e20abcad315be0b4455541018cb21c6c1298100829f1e4c0cb414d80ae185c30e8cab111e0b2209ec025024700c410c411780ae0c6a07ec0fd1e35) (ReplayFast.packedGroup 6 0x3c40d480ed00660064149801595ce3c940d480070f0a483400a86ed18fa42fc35a800308aa09ec21a853d07ea00fc0404019835200440768033000e03c479280190f0a483400a869d0a7a007400fc00308a90076020827a803303c401a40118352001c08d803b00060044028823b01e228d4705808f008e115413e80d5018a15a4417853d0e9e1d340338019225634248cf401988aa006401889c912ce3952008c11b0006044401d81a9000e00444178fc308aa007c00e80a701e201cc0298e5f031600c429e814109d2039c027914b005601a200ec0111f8620bc08d800308aa062c0188007003a04fc0448fdf01e214f4012872104e1007e08d8011022620ba008c0c10316046c088803b03521d3c3a8878d0f0a007c01c8011086a109405f809300a6406c0ae8026802303c401d80550352044408d877f0e9e062c00d801101be020c26a403980960154045401f8f0a1e343bf874f02aa00ec00180310352001c22a801904fa357c63a83f901e214f401c801f00aa014c49280b720362ba200fc03b0072015400f91d31335005606f85bf0b8e1bba005c00b002a06a4019404380060cea01ac00323d100ae00184c68053000c149402580ae018a010c00310f9006e00185dc8033021c39c809f134d004600183e2801f00d4917400d80ae003c00686210ef6186403a8029066d003605680a50002003c0088057001a026c00c87e3004a085404a400d801a015c00780a5002205140568c31000627444b4893101e6237c07d808d003600a48a580208037003c052801100ae000c618800d13a225a40a2893101e6237c07d801b0dd900860088d430d46086c31890452222027200cc00f00ae010405280110136382c7ef8043010a017c099823f0055003e00180190bea000c035845b001e000200cc0190006015c024857b0b5a169c2d7816b04364824035845b00a6000405b805901ca02ac11f8021054501260018057009a086c035845b0091013600c800300ae01ac22d8001009218c479780b70fc622b402f85cb2222039401180e1010a18243c7848100f90126001805700ca00c40928a9b013100960018057004a0492011c63f234100660018019009a000c011845b001f015c0bb8385001e042c72a8125006a048402440238006116c02d8057009a086c0ea812f0c621ee47978057016e0f541e286c50f2e008c048405b80ae013410d81d5025e18c43dc8103000616b42d782af00d6116c05080b700b227241e2896704ee069c045404d800602a2012c0cd1e2e115c08583850131008e00187e319ce465c22d8460803730c42d385cf0046000c02b80250b820f7c461807910ce0bec8db8c7d01da005c06e855500b6071c88880a3000600044d3895b003618ac026409b854e025e31e8096804b000c012800300ae048a011c0030046026c054c031022d026e00189df134a008c4f085d100ae036c04d802313c2000c3c9806b0006015c4e887b912e9026e01180030bea253402b82af08b62612011c00300460096008806a8047269400180570046009402180cd1e2e115c04a809b01a23b0204dc3852186042c092409580ae1bb405b8de50135009661880030151008e00180250046025450880a8812b000c0148095015327440354023804a015c8888022804b015c2c786090152009437640a98b1e08c411f8057005203ac10c81d100550296001806a8087000c65240358f26000c1c6401180062ac417980a51fbe423c01a8043002209e2021c23303ba010a008c011014a423c05480ad8006116a054c7851f8627ac4178f9b002e198c45c80fd0001029601a801122963e6c052878513d6052462282330085029600184570022452c05280d715ce1f8c12d40a58022038c04e403580221bb2015c29b020a0a8a008c003005600d400880c3014a457472b40a5805600d4145828f000608c41178105032a1ea40fc4035800600c491c402b814a0a7c2d48691005600d415340a5800600442d391f711860e9408f40a388b63b0204fc087087a267204dcd0b000102667608000812f0be4267402585f2009200ec2f90039024e17c841880f30be403c404585f20112041c2f90105024617c8092811f0be4063408b85f2022a046c2f901ed01f617c839e80eb0be450c406785f2374202dc2f902d1012e17c870c808f0be4408404385f220e2020c2f9114d00fe17c87c080730be409d403385f21bf2017c42b01a500ae01585c1021100ae046841680330abc00c4025a46e172c41c400f8006003a010c2f9022200ec04d401d80e206a403783208033000409440138012003600182ae801326a48448773000e00044d5893513360c941b1819b0a3a20344468003134e1c641f087410d9e2f52001c05705f2187c0128003086e004c17f803f001a47f43198433001202a40be86310706019c059400d800610dc0f74009800610dc009863302b22e0a001c61f000618cc0098009086a02a405282f900ae01d2004c003001a007467080130cae006402b82f90012107c228863302a2014c05f81010296051401089f9065e39e4025402189ce14ea00cc003001a0074670805705f200240f484510cae18cc321800102a2014c05f8101006616cc00c848f150a051429f401d80ae02b4004401985961b942ed887f110220843e78395038236a2004c057004e015c00c801d001a)) (q (ReplayFast.packedGroup 4 0x7c00982a3053209142d6866d00361e3a009c015123a0044065802102a62804021401180aa006c1e2400f8352001c9068c931eaa0ad4007813100390026006891d000e0dc4068806f043600bc0018011001201fc0df8ae90032008c4c94009923a00bc10d806f03520054000801f002603fc00480ab0a9a0afa009c06f004601c400d80e0802306a451a80110269000e127800c800302dc00080031caa004c4c440098036079a001c00114b600040018e550012005a00ec01f09361e1400a853d1f361bbc03b82390661004e0098026800b015c0024019803e01b200bc447130d0056005805706ea08aa008c017012e0112001c003134d003e17986ec800b0014092400b80ae001654d80f100223c940d481271f2601ec0028c9310b23f1c92b8f8d004e25c4574800b1e360b540648d090925002e136829d00590016001801101e206a4076803300320054005807b01ba003c417902f0ea200a400d80e1043e0012007c01101e206a407680330032005403d8f93024e2a6c792855d003a003c7d689211892009478d8ae9247a267a012c0370666017416c8701191d003e22a801d002203c40d480ed0066001c0058a9b1e4a14f40128037115a086c002c1a9002203b40198a9b0fba00140078942804b01ec78d827b0046086c030401d8022) (ReplayFast.packedGroup 1 0x34002800100160032000c057000200f400681a921c633cc2bf88ca8003003400a80d106e2001c48e80091c06003c00180110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27395 : (runProg 6 (evenMask 217) (s27395,get4 s27395 0) p27395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,Z5115,Z983,Z983⟩,⟨Z1926,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1926,Z1926⟩,⟨(R u49 Z2719 49),(R (R Z7372 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R Z5281 u102 102),Z1273,Z1273⟩,⟨Z2125,(R (R Z6550 u44 44) u108 108),Z2125,Z2125⟩,⟨Z2977,(R (R Z7647 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4454,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,(R Z5721 u102 102),Z1464,Z1464⟩,⟨Z2351,Z6839,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4845 u8 8) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5855,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R Z5150 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2009,Z6346,Z2009,Z2009⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z7479 u44 44) u108 108),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5457,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2155,(R (R Z6611 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u90 Z3006 90),(R (R Z7692 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4672,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1504,(R (R Z5755 u100 100) u102 102),Z1504,Z1504⟩,⟨Z2371,Z6894,Z2371,Z2371⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4862 u8 8) u72 72) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1763 u102 102),Z5982,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5179,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2036,Z6414,Z2036,Z2036⟩,⟨Z2855,(R Z7524 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3982 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z5621 u102 102),Z1382,Z1382⟩,⟨Z2187,(R (R Z6686 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z7738,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4773 u8 8) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5775 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2401,Z6974,Z2401,Z2401⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z888 u26 26),(R (R Z4879 u8 8) u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1813 u100 100),(R Z6046 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩⟩,⟨⟨⟨Z139,Z3742,Z139,Z139⟩,⟨Z1189,Z5254,Z1189,Z1189⟩,⟨Z2087,Z6494,Z2087,Z2087⟩,⟨(R u49 Z2920 49),(R Z7556 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4038 u8 8) u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R Z5671 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2326,Z6776,Z2326,Z2326⟩,⟨Z3110,(R (R Z7782 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z715,(R (R Z4807 u8 8) u72 72),Z715,Z715⟩,⟨Z1629,(R Z5810 u102 102),Z1629,Z1629⟩,⟨(R Z2501 u108 108),Z7018,(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z965,(R (R Z4899 u8 8) u72 72),Z965,Z965⟩,⟨Z1874,Z6139,Z1874,Z1874⟩,⟨Z2680,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2680,Z2680⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R Z5128 u100 100),Z987,Z987⟩,⟨Z1933,Z6271,Z1933,Z1933⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7383 u44 44) u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1318 90),Z5294,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2133,Z6559,Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R (R Z7655 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4596 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z5726,Z1478,Z1478⟩,⟨Z2358,Z6849,Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4850 u8 8) u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1724,Z5863,Z1724,Z1724⟩,⟨(R u113 Z2532 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R Z5155 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2019,(R Z6367 u88 88),Z2019,Z2019⟩,⟨(R u63 Z2814 63),(R Z7504 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,(R Z5478 u102 102),Z1344,Z1344⟩,⟨Z2169,(R (R Z6635 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u90 Z3011 90),Z7705,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4714,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5759 u100 100) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2380,(R Z6909 u82 82),Z2380,Z2380⟩,Z3215⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1772,Z6002,Z1772,Z1772⟩,⟨(R u113 Z2569 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z5190,Z1130,Z1130⟩,⟨Z2044,Z6454,Z2044,Z2044⟩,⟨(R Z2881 u54 54),(R Z7530 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4002 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5636,Z1392,Z1392⟩,⟨(R Z2214 u44 44),Z6724,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z7745,Z3071,Z3071⟩⟩,⟨⟨Z688,(R (R Z4777 u8 8) u72 72),Z688,Z688⟩,⟨Z1553,(R Z5785 u100 100),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6993,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3244 63)⟩,⟨⟨Z939,(R (R Z4886 u8 8) u72 72),Z939,Z939⟩,⟨Z1819,Z6066,Z1819,Z1819⟩,⟨(R u113 Z2635 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5259 u102 102),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2104,Z6507,Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z7561 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z4046 u8 8) u72 72),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1431 90),Z5693,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2330,(R Z6796 u88 88),Z2330,Z2330⟩,⟨Z3119,(R (R Z7798 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z719,(R (R Z4812 u8 8) u72 72),Z719,Z719⟩,⟨(R Z1653 u88 88),(R Z5814 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2505 u108 108),(R (R Z7028 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨Z970,(R (R Z4903 u8 8) u72 72),Z970,Z970⟩,⟨Z1893,Z6155,Z1893,Z1893⟩,⟨Z2688,(R Z7313 u88 88),Z2688,Z2688⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5136,Z1004,Z1004⟩,⟨Z1942,Z6310,Z1942,Z1942⟩,⟨(R u113 Z2744 113),(R Z7404 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3849,Z247,Z247⟩,⟨(R u90 Z1326 90),Z5306,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2141,Z6578,Z2141,Z2141⟩,⟨(R u90 Z2995 90),(R (R Z7668 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4608 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1493,Z5738,Z1493,Z1493⟩,⟨Z2362,(R (R Z6864 u44 44) u108 108),Z2362,Z2362⟩,Z3196⟩,⟨⟨(R u79 Z751 79),(R (R Z4854 u8 8) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1733,Z5919,Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),(R Z5160 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2027,(R Z6378 u88 88),Z2027,Z2027⟩,⟨(R u127 Z2837 127),(R Z7509 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z5599 u102 102),Z1363,Z1363⟩,⟨Z2179,Z6658,Z2179,Z2179⟩,⟨(R u63 Z3025 63),Z7715,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4756 u8 8) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1534 86),(R Z5763 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2387,Z6922,Z2387,Z2387⟩,(R u118 Z3220 118)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4870 u8 8) u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,(R (R Z6011 u44 44) u108 108),Z1786,Z1786⟩,⟨(R u113 Z2575 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z5213 u102 102),Z1167,Z1167⟩,⟨Z2064,Z6466,Z2064,Z2064⟩,⟨(R u118 Z2888 118),(R Z7542 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z455,(R (R (R Z4012 u8 8) u72 72) u100 100),Z455,Z455⟩,⟨Z1401,Z5648,Z1401,Z1401⟩,⟨(R Z2236 u108 108),(R (R Z6750 u82 82) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3092 u44 44),(R (R Z7754 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4782 u8 8) u72 72),Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨Z949,(R (R Z4891 u8 8) u72 72),Z949,Z949⟩,⟨Z1825,(R (R Z6083 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2664,(R Z7265 u82 82),Z2664,Z2664⟩,Z3498⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3763,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1259 u26 26),Z5267,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2109,Z6519,Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4164,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1435 90),Z5706,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2341,Z6819,Z2341,Z2341⟩,⟨(R Z3123 u108 108),(R (R Z7808 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z723,(R (R Z4831 u8 8) u72 72),Z723,Z723⟩,⟨(R Z1657 u88 88),Z5826,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2514 49),(R Z7085 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z974,(R Z5064 u102 102),Z974,Z974⟩,⟨Z1911,(R Z6191 u82 82),Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z7346,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5145,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,Z6327,Z2002,Z2002⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R Z7448 u44 44) u108 108),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3860,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5311,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2145,Z6598,Z2145,Z2145⟩,⟨Z3002,(R (R Z7678 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z603 76),Z4628,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1497,Z5748,Z1497,Z1497⟩,⟨Z2366,(R (R Z6874 u44 44) u108 108),Z2366,Z2366⟩,(R Z3201 u54 54)⟩,⟨⟨Z758,(R (R Z4858 u8 8) u72 72),Z758,Z758⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5962 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2541,(R Z7181 u82 82),Z2541,Z2541⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5168,Z1063,Z1063⟩,⟨Z2031,(R Z6390 u88 88),Z2031,Z2031⟩,⟨(R u127 Z2847 127),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,(R Z5610 u100 100),Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7724 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4765 u8 8) u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R Z5770 u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2396 u102 102),(R Z6952 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3226⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4874 u8 8) u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z7231 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z5246,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z6476 u44 44) u108 108),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u118 Z2899 118),(R Z7549 u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4028 u8 8) u72 72),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5660,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2241,(R Z6761 u82 82),Z2241,Z2241⟩,⟨Z3099,Z7767,Z3099,Z3099⟩⟩,⟨⟨Z706,(R (R Z4802 u8 8) u72 72),Z706,Z706⟩,⟨Z1606,(R Z5801 u102 102),Z1606,Z1606⟩,⟨Z2478,(R (R Z7011 u44 44) u108 108),Z2478,Z2478⟩,(R u127 Z3256 127)⟩,⟨⟨Z953,(R (R Z4895 u8 8) u72 72),Z953,Z953⟩,⟨Z1834,Z6110,Z1834,Z1834⟩,⟨Z2669,(R Z7274 u82 82),Z2669,Z2669⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1265 90),(R Z5275 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2115,Z6539,Z2115,Z2115⟩,⟨Z2961,Z7643,Z2961,Z2961⟩⟩,⟨⟨Z512,(R Z4216 u100 100),Z512,Z512⟩,⟨(R u76 Z1439 76),(R Z5713 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z6830,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R Z7823 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4836 u8 8) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5839,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7092 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z978,Z5070,Z978,Z978⟩,⟨(R Z1919 u102 102),(R Z6203 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2712 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,(R Z5117 u100 100),Z984,Z984⟩,⟨Z1928,(R Z6219 u82 82),Z1928,Z1928⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7374,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5282 u102 102),Z1287,Z1287⟩,⟨Z2128,(R (R Z6551 u44 44) u108 108),Z2128,Z2128⟩,⟨(R Z2987 u26 26),Z7648,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4480 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5722 u102 102),Z1465,Z1465⟩,⟨Z2352,Z6841,Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4846 u8 8) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5856,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5151 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2010,(R Z6354 u88 88),Z2010,Z2010⟩,⟨(R u118 (R Z2800 u102 102) 118),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5462,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2156,Z6630,Z2156,Z2156⟩,⟨(R u90 Z3007 90),Z7698,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4694,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1510,(R (R Z5756 u100 100) u102 102),Z1510,Z1510⟩,⟨Z2375,(R (R Z6896 u44 44) u108 108),Z2375,Z2375⟩,(R u118 Z3212 118)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4863 u8 8) u72 72) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5183,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨Z2859,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5623 u102 102),Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R (R Z6687 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3062 127),Z7741,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,(R (R (R Z4774 u8 8) u72 72) u100 100),Z669,Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5779 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6975,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4880 u8 8) u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),(R Z7248 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨Z1191,Z5255,Z1191,Z1191⟩,⟨Z2089,Z6495,Z2089,Z2089⟩,⟨(R u49 Z2921 49),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,(R (R Z4040 u8 8) u72 72),Z492,Z492⟩,⟨Z1427,(R Z5676 u102 102),Z1427,Z1427⟩,⟨Z2327,(R (R Z6788 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3112,(R (R Z7787 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z716,(R (R Z4809 u8 8) u72 72),Z716,Z716⟩,⟨Z1630,(R Z5811 u102 102),Z1630,Z1630⟩,⟨(R Z2502 u108 108),Z7019,(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z966,(R (R Z4900 u8 8) u72 72),Z966,Z966⟩,⟨Z1875,Z6147,Z1875,Z1875⟩,⟨Z2682,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2682,Z2682⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,Z5131,Z988,Z988⟩,⟨Z1935,(R (R Z6274 u44 44) u108 108),Z1935,Z1935⟩,⟨(R u113 Z2738 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1320 90),Z5297,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2134,Z6566,Z2134,Z2134⟩,⟨(R Z2991 u26 26),Z7657,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4600 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5730,Z1490,Z1490⟩,⟨Z2359,(R (R Z6851 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u127 Z3166 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4851 u8 8) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1725,Z5864,Z1725,Z1725⟩,⟨(R u113 Z2533 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R Z5156 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,(R Z6371 u88 88),Z2022,Z2022⟩,⟨(R u63 Z2815 63),(R Z7505 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3877,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,(R Z5588 u100 100),Z1345,Z1345⟩,⟨Z2170,(R (R Z6636 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3012,(R (R Z7707 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z621 15),Z4718,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5760 u100 100) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2381,(R Z6910 u82 82),Z2381,Z2381⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨(R u113 Z2570 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,Z5191,Z1135,Z1135⟩,⟨Z2047,Z6455,Z2047,Z2047⟩,⟨(R Z2883 u54 54),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4006 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5638,Z1393,Z1393⟩,⟨Z2229,(R (R Z6726 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3073,(R (R Z7749 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z689,(R (R Z4779 u8 8) u72 72),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5786 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6994,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨Z940,(R (R Z4887 u8 8) u72 72),Z940,Z940⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R Z7254 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3760,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2105,Z6510,Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4048 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5694,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2331,(R Z6799 u88 88),Z2331,Z2331⟩,⟨(R Z3120 u108 108),Z7799,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z720,(R (R Z4827 u8 8) u72 72),Z720,Z720⟩,⟨(R Z1654 u88 88),Z5817,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2509 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z971,Z5061,Z971,Z971⟩,⟨Z1894,(R Z6175 u82 82),Z1894,Z1894⟩,⟨Z2691,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2691,Z2691⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R Z5138 u100 100),Z1005,Z1005⟩,⟨Z1977,Z6311,Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3854,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u90 Z1327 90),Z5307,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2142,(R (R Z6582 u44 44) u108 108),Z2142,Z2142⟩,⟨Z2997,Z7670,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z594 76),(R Z4610 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1494,Z5739,Z1494,Z1494⟩,⟨Z2363,Z6865,Z2363,Z2363⟩,(R Z3198 u54 54)⟩,⟨⟨(R u79 Z752 79),(R (R Z4855 u8 8) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1735,(R (R Z5935 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2537 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1053 86),(R Z5161 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2028,(R Z6379 u88 88),Z2028,Z2028⟩,⟨(R u127 Z2840 127),(R Z7512 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5601,Z1364,Z1364⟩,⟨Z2180,Z6659,Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z7717,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4757 u8 8) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1535 86),(R Z5764 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,Z6925,Z2390,Z2390⟩,(R u118 Z3221 118)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4871 u8 8) u72 72) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,Z6014,Z1787,Z1787⟩,⟨Z2594,(R (R Z7214 u82 82) u88 88),Z2594,Z2594⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R Z5237 u100 100),Z1168,Z1168⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6467,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2891,(R Z7543 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z459,(R (R (R Z4014 u8 8) u72 72) u102 102),Z459,Z459⟩,⟨Z1403,(R Z5653 u100 100),Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z6752 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,(R (R Z7759 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z695,(R (R Z4783 u8 8) u72 72),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z7002,Z2454,Z2454⟩,(R u127 Z3252 127)⟩,⟨⟨Z950,(R (R Z4892 u8 8) u72 72),Z950,Z950⟩,⟨Z1828,Z6090,Z1828,Z1828⟩,⟨Z2665,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2665,Z2665⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3764,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1260 u26 26),(R (R Z5268 u100 100) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2110,Z6530,Z2110,Z2110⟩,⟨(R u113 Z2955 113),(R (R Z7618 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4174,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5707,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2342,Z6820,Z2342,Z2342⟩,⟨Z3124,(R (R Z7809 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4832 u8 8) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R Z7088 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z975,Z5066,Z975,Z975⟩,⟨Z1912,(R Z6194 u82 82),Z1912,Z1912⟩,⟨(R Z2697 u100 100),(R (R Z7348 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5146,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2004,(R (R Z6330 u44 44) u108 108),Z2004,Z2004⟩,⟨(R u118 Z2790 118),(R (R Z7463 u44 44) u108 108),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3861,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5312,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2146,Z6603,Z2146,Z2146⟩,⟨Z3003,(R (R Z7679 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z605 76),Z4656,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1499,Z5751,Z1499,Z1499⟩,⟨Z2367,(R (R Z6875 u44 44) u108 108),Z2367,Z2367⟩,(R Z3202 u54 54)⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z4859 u8 8) u72 72) u100 100) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5970,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z5174,Z1075,Z1075⟩,⟨Z2032,(R Z6391 u88 88),Z2032,Z2032⟩,⟨(R u127 Z2849 127),(R Z7518 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R Z5613 u100 100),Z1371,Z1371⟩,⟨(R Z2184 u108 108),(R (R Z6675 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4769 u8 8) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R Z5772 u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2398 u102 102),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z4875 u8 8) u72 72) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1808,(R Z6034 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z5247,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6478,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2902,(R Z7551 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4030 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 Z1421 90),Z5661,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2295,Z6769,Z2295,Z2295⟩,⟨Z3101,(R (R Z7771 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z708,(R (R (R Z4803 u8 8) u72 72) u100 100),Z708,Z708⟩,⟨Z1617,(R Z5803 u102 102),Z1617,Z1617⟩,⟨(R Z2479 u44 44),Z7012,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z960,(R (R Z4896 u8 8) u72 72),Z960,Z960⟩,⟨Z1837,(R Z6114 u88 88),Z1837,Z1837⟩,⟨Z2670,(R Z7275 u82 82),Z2670,Z2670⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1267 90),(R Z5276 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2116,Z6542,Z2116,Z2116⟩,⟨Z2965,Z7644,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z4354,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1440 76),(R Z5714 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2347,Z6832,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z7824 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4838 u8 8) u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R Z7094 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z980,Z5071,Z980,Z980⟩,⟨(R Z1920 u102 102),(R Z6207 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2713 49),Z7359,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z5118 u102 102),Z985,Z985⟩,⟨Z1929,(R Z6222 u82 82),Z1929,Z1929⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7378 u44 44) u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1315 90),(R Z5283 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2130,Z6555,Z2130,Z2130⟩,⟨(R Z2988 u26 26),Z7649,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4538,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5723 u102 102),Z1470,Z1470⟩,⟨Z2356,(R (R Z6843 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3163 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4847 u8 8) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z7134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1023,(R Z5152 u100 100),Z1023,Z1023⟩,⟨Z2015,(R Z6362 u88 88),Z2015,Z2015⟩,⟨Z2806,(R Z7502 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5464 u100 100) u102 102),Z1341,Z1341⟩,⟨Z2167,Z6631,Z2167,Z2167⟩,⟨(R u90 Z3009 90),(R (R Z7700 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4696,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1516,(R (R Z5757 u100 100) u102 102),Z1516,Z1516⟩,⟨Z2377,(R Z6901 u82 82),Z2377,Z2377⟩,Z3213⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4864 u8 8) u72 72) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3352⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3686,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5186,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2041,(R (R Z6430 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2878,(R Z7527 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3992 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R Z5624 u102 102),Z1389,Z1389⟩,⟨Z2189,Z6706,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R (R Z4775 u8 8) u72 72) u102 102),Z671,Z671⟩,⟨(R u90 Z1545 90),(R Z5781 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6977 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨Z917,(R (R Z4881 u8 8) u72 72),Z917,Z917⟩,⟨(R Z1815 u100 100),Z6054,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),(R Z7249 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3756,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1200,Z5257,Z1200,Z1200⟩,⟨Z2090,Z6498,Z2090,Z2090⟩,⟨(R u49 Z2932 49),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4042 u8 8) u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u76 Z1428 76),Z5681,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2328,(R Z6794 u88 88),Z2328,Z2328⟩,⟨Z3115,(R (R Z7788 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z717,(R (R Z4810 u8 8) u72 72),Z717,Z717⟩,⟨Z1631,(R Z5812 u102 102),Z1631,Z1631⟩,⟨(R Z2503 u108 108),(R (R Z7022 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3264⟩,⟨⟨Z967,(R (R Z4901 u8 8) u72 72),Z967,Z967⟩,⟨Z1879,(R (R Z6150 u44 44) u108 108),Z1879,Z1879⟩,⟨Z2684,(R Z7309 u88 88),Z2684,Z2684⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5134,Z989,Z989⟩,⟨Z1937,(R (R Z6275 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u113 Z2739 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1321 90),Z5302,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2135,Z6570,Z2135,Z2135⟩,⟨Z2992,Z7660,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R Z4604 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z5736,Z1491,Z1491⟩,⟨Z2360,Z6853,Z2360,Z2360⟩,Z3175⟩,⟨⟨(R u79 Z749 79),(R (R Z4852 u8 8) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1726,Z5865,Z1726,Z1726⟩,⟨(R u113 Z2534 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),(R Z5158 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2024,(R Z6374 u88 88),Z2024,Z2024⟩,⟨(R u63 Z2826 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z349 u72 72),Z3878,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1355,(R Z5589 u102 102),Z1355,Z1355⟩,⟨Z2171,(R (R Z6654 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3018,(R (R Z7713 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4751 u8 8) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),(R Z5761 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2384,Z2384⟩,(R u118 Z3218 118)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4868 u8 8) u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,Z6007,Z1774,Z1774⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨Z2051,Z6458,Z2051,Z2051⟩,⟨Z2884,(R Z7539 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4008 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5639,Z1394,Z1394⟩,⟨Z2230,(R (R Z6743 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3082,Z7750,Z3082,Z3082⟩⟩,⟨⟨Z690,(R (R Z4780 u8 8) u72 72),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨Z941,(R (R Z4889 u8 8) u72 72),Z941,Z941⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨Z2645,(R Z7256 u82 82),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3761,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1256 u26 26),Z5264,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2107,(R (R Z6514 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z7581,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4142,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1433 90),Z5698,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2338,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2338,Z2338⟩,⟨(R Z3121 u108 108),Z7800,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z721,(R (R (R Z4828 u8 8) u72 72) u100 100),Z721,Z721⟩,⟨Z1655,Z5820,Z1655,Z1655⟩,⟨(R u49 Z2510 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z972,Z5062,Z972,Z972⟩,⟨Z1896,(R (R Z6178 u82 82) u88 88),Z1896,Z1896⟩,⟨(R Z2694 u100 100),(R Z7317 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5139 u102 102),Z1006,Z1006⟩,⟨Z1978,Z6314,Z1978,Z1978⟩,⟨(R u118 Z2781 118),(R (R Z7429 u44 44) u108 108),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3858,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1330 90),Z5308,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2143,(R (R Z6583 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u90 Z2998 90),(R (R Z7673 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4616 u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1495,Z5743,Z1495,Z1495⟩,⟨Z2364,Z6866,Z2364,Z2364⟩,(R Z3199 u54 54)⟩,⟨⟨(R u79 Z754 79),(R (R Z4856 u8 8) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u113 Z2538 113),(R Z7178 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),(R Z5164 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z7513 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3882,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,Z5604,Z1366,Z1366⟩,⟨Z2181,Z6662,Z2181,Z2181⟩,⟨(R u127 Z3045 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5766 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2393,Z6929,Z2393,Z2393⟩,Z3222⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4872 u8 8) u72 72) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1788,Z6015,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z7217 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5238 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z6474 u44 44) u108 108),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2896 118),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4018 u8 8) u72 72),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1412,(R Z5654 u102 102),Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R Z6757 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3094 u44 44),(R (R Z7760 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z702,(R (R Z4800 u8 8) u72 72),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5797 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2476 u44 44),(R (R Z7004 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z951,(R (R Z4893 u8 8) u72 72),Z951,Z951⟩,⟨Z1830,Z6098,Z1830,Z1830⟩,⟨Z2666,(R Z7269 u82 82),Z2666,Z2666⟩,Z3503⟩⟩,⟨⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u90 Z1262 90),(R Z5273 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2112,Z6534,Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4176,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u76 Z1437 76),(R (R Z5708 u100 100) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2343,(R (R Z6824 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4834 u8 8) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5828,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z976,Z5068,Z976,Z976⟩,⟨Z1913,(R Z6195 u82 82),Z1913,Z1913⟩,⟨(R Z2698 u100 100),Z7354,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5148 u100 100) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2006,(R (R Z6331 u44 44) u108 108),Z2006,Z2006⟩,⟨(R u118 (R u86 Z2792 86) 118),(R (R Z7469 u44 44) u108 108),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3863,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1337 90),(R Z5454 u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2153,Z6607,Z2153,Z2153⟩,⟨(R u90 Z3004 90),(R (R Z7681 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z608 76),Z4658,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1500,Z5752,Z1500,Z1500⟩,⟨Z2368,(R (R Z6877 u44 44) u108 108),Z2368,Z2368⟩,(R Z3203 u54 54)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4860 u8 8) u72 72) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5974 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R Z7185 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1110 86),Z5177,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2033,(R Z6398 u88 88),Z2033,Z2033⟩,⟨(R u127 Z2850 127),(R Z7519 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5615 u100 100),Z1375,Z1375⟩,⟨(R Z2185 u108 108),(R (R Z6678 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3056 127),Z7734,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4771 u8 8) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R Z5773 u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2399 u102 102),(R Z6956 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z4877 u8 8) u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1809,(R Z6035 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z7235 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5248 u100 100),Z1181,Z1181⟩,⟨Z2084,Z6482,Z2084,Z2084⟩,⟨(R Z2910 u88 88),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4034 u8 8) u72 72),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1422 90),(R Z5665 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2300,Z6772,Z2300,Z2300⟩,⟨Z3106,(R (R Z7777 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z710,(R (R (R Z4804 u8 8) u72 72) u102 102),Z710,Z710⟩,⟨Z1623,(R Z5807 u102 102),Z1623,Z1623⟩,⟨Z2494,Z7013,Z2494,Z2494⟩,(R u127 Z3259 127)⟩,⟨⟨Z961,(R (R Z4897 u8 8) u72 72),Z961,Z961⟩,⟨(R Z1843 u44 44),(R Z6115 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2671,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2671,Z2671⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),(R Z5278 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2121,Z6543,Z2121,Z2121⟩,⟨Z2966,Z7645,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4444,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5715 u100 100),Z1447,Z1447⟩,⟨Z2348,(R (R Z6834 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R (R Z7826 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4839 u8 8) u72 72) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z981,Z5072,Z981,Z981⟩,⟨(R Z1922 u102 102),(R Z6211 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2717 49),(R (R Z7365 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z5127,Z986,Z986⟩,⟨Z1931,Z6255,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7380,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1317 90),(R Z5284 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2131,Z6558,Z2131,Z2131⟩,⟨(R Z2989 u26 26),Z7653,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4574 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5724 u102 102),Z1471,Z1471⟩,⟨Z2357,Z6845,Z2357,Z2357⟩,⟨(R u127 Z3164 127),(R (R Z7843 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨(R u113 Z2531 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R Z5153 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2016,(R Z6363 u88 88),Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R Z7503 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z5470 u100 100),Z1343,Z1343⟩,⟨Z2168,(R (R Z6634 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u90 Z3010 90),Z7702,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4710,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5758 u100 100) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2378,(R Z6907 u82 82),Z2378,Z2378⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4865 u8 8) u72 72) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1771,Z5998,Z1771,Z1771⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z7204 u82 82) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨Z2042,(R (R Z6431 u44 44) u108 108),Z2042,Z2042⟩,⟨(R Z2880 u54 54),(R Z7528 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3998 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5626,Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z6721,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z7744,Z3068,Z3068⟩⟩,⟨⟨Z685,(R (R Z4776 u8 8) u72 72),Z685,Z685⟩,⟨(R u86 Z1546 86),(R Z5784 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6987 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3242 63)⟩,⟨⟨Z922,(R (R Z4883 u8 8) u72 72),Z922,Z922⟩,⟨Z1817,Z6062,Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z7250 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3758,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1204 u22 22),(R Z5258 u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2093,Z6503,Z2093,Z2093⟩,⟨(R u113 Z2940 113),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4044 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),Z5692,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2329,(R Z6795 u88 88),Z2329,Z2329⟩,⟨(R Z3118 u108 108),(R (R Z7790 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z718,(R (R Z4811 u8 8) u72 72),Z718,Z718⟩,⟨Z1645,(R Z5813 u102 102),Z1645,Z1645⟩,⟨Z2504,(R (R Z7027 u44 44) u108 108),Z2504,Z2504⟩,(R u63 Z3265 63)⟩,⟨⟨Z969,(R (R Z4902 u8 8) u72 72),Z969,Z969⟩,⟨Z1891,(R (R Z6151 u44 44) u108 108),Z1891,Z1891⟩,⟨Z2686,(R Z7310 u88 88),Z2686,Z2686⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z5135,Z990,Z990⟩,⟨Z1939,(R Z6295 u88 88),Z1939,Z1939⟩,⟨(R u113 Z2743 113),(R Z7400 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨(R u90 Z1324 90),Z5303,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2136,Z6574,Z2136,Z2136⟩,⟨Z2994,(R (R Z7662 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z557 79),(R Z4606 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5737,Z1492,Z1492⟩,⟨Z2361,Z6856,Z2361,Z2361⟩,Z3177⟩,⟨⟨(R u79 Z750 79),(R (R Z4853 u8 8) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1727,Z5866,Z1727,Z1727⟩,⟨(R u113 Z2535 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),(R Z5159 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2025,(R Z6375 u88 88),Z2025,Z2025⟩,⟨(R u127 Z2834 127),(R Z7508 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1356,(R Z5598 u100 100),Z1356,Z1356⟩,⟨Z2172,(R (R Z6655 u44 44) u108 108),Z2172,Z2172⟩,⟨(R u63 Z3024 63),Z7714,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4753 u8 8) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R Z5762 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2386,(R Z6914 u82 82),Z2386,Z2386⟩,Z3219⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4869 u8 8) u72 72) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1775,(R (R Z6010 u44 44) u108 108),Z1775,Z1775⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7211 u82 82) u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R Z5212 u100 100),Z1142,Z1142⟩,⟨(R Z2052 u8 8),Z6462,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u118 Z2886 118),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4010 u8 8) u72 72) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,Z5643,Z1399,Z1399⟩,⟨Z2235,(R Z6748 u82 82),Z2235,Z2235⟩,⟨Z3086,Z7751,Z3086,Z3086⟩⟩,⟨⟨Z691,(R (R Z4781 u8 8) u72 72),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6997,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨Z948,(R (R Z4890 u8 8) u72 72),Z948,Z948⟩,⟨Z1824,(R (R Z6082 u44 44) u108 108),Z1824,Z1824⟩,⟨Z2647,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2647,Z2647⟩,Z3496⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3762,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1257 u26 26),Z5265,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2108,(R (R Z6515 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4156 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5704,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2339,(R Z6803 u88 88),Z2339,Z2339⟩,⟨(R Z3122 u108 108),(R (R Z7803 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z722,(R (R (R Z4829 u8 8) u72 72) u102 102),Z722,Z722⟩,⟨(R Z1656 u88 88),Z5821,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2511 49),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z973,(R Z5063 u100 100),Z973,Z973⟩,⟨Z1897,(R (R Z6179 u82 82) u88 88),Z1897,Z1897⟩,⟨Z2695,(R (R Z7338 u44 44) u108 108),Z2695,Z2695⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z5141,Z1016,Z1016⟩,⟨Z2001,Z6323,Z2001,Z2001⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7437,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R Z272 u22 22),Z3859,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1333 90),Z5309,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2144,Z6586,Z2144,Z2144⟩,⟨(R u90 Z3001 90),Z7674,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4620 u102 102),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1496,Z5745,Z1496,Z1496⟩,⟨Z2365,(R (R Z6869 u44 44) u108 108),Z2365,Z2365⟩,Z3200⟩,⟨⟨(R u79 Z757 79),(R (R Z4857 u8 8) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1737,Z5958,Z1737,Z1737⟩,⟨(R u113 Z2540 113),(R Z7180 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1058 86),Z5166,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2030,Z2030⟩,⟨(R u127 Z2846 127),(R Z7515 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1367,(R (R Z5608 u100 100) u102 102),Z1367,Z1367⟩,⟨Z2182,Z6670,Z2182,Z2182⟩,⟨(R u127 Z3049 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4759 u8 8) u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z5767 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2395 u102 102),(R Z6947 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u118 Z3223 118)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4873 u8 8) u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1789,Z6026,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),Z5243,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z6475 u44 44) u108 108),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 Z2897 118),(R Z7548 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4020 u8 8) u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5656,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2240 u108 108),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3096 u44 44),(R (R Z7762 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z704,(R (R Z4801 u8 8) u72 72),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5798 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2477 u44 44),Z7009,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z952,(R (R Z4894 u8 8) u72 72),Z952,Z952⟩,⟨Z1831,(R Z6103 u82 82),Z1831,Z1831⟩,⟨Z2667,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1264 90),(R Z5274 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2113,Z6538,Z2113,Z2113⟩,⟨(R u113 Z2958 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4206,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1438,(R Z5710 u100 100),Z1438,Z1438⟩,⟨Z2344,Z6826,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R (R Z7818 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4835 u8 8) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5833,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2521 49),(R Z7091 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z977,Z5069,Z977,Z977⟩,⟨(R Z1918 u102 102),(R Z6199 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u100 100),Z7355,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1020 u82 82),(R Z5149 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2007,Z6335,Z2007,Z2007⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z7474 u44 44) u108 108),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5455 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2154,(R (R Z6610 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3005,Z7690,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z612 76),Z4660,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1503,(R (R Z5754 u100 100) u102 102),Z1503,Z1503⟩,⟨Z2370,Z6891,Z2370,Z2370⟩,(R u118 Z3208 118)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1762 u100 100),Z5978,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),(R Z7192 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5178,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2035,Z6402,Z2035,Z2035⟩,⟨(R u127 Z2852 127),(R Z7523 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3978 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R Z5616 u100 100),Z1376,Z1376⟩,⟨(R Z2186 u108 108),(R (R Z6679 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4772 u8 8) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,(R Z5774 u100 100),Z1542,Z1542⟩,⟨(R Z2400 u102 102),Z6972,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z887 u22 22),(R (R Z4878 u8 8) u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1812 u100 100),Z6042,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R Z7241 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z5249 u102 102),Z1187,Z1187⟩,⟨Z2086,Z6490,Z2086,Z2086⟩,⟨Z2912,(R Z7554 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4036 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5670 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2319,(R (R Z6774 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3108,Z7779,Z3108,Z3108⟩⟩,⟨⟨Z712,(R (R Z4806 u8 8) u72 72),Z712,Z712⟩,⟨Z1624,(R Z5809 u102 102),Z1624,Z1624⟩,⟨Z2495,(R (R Z7017 u44 44) u108 108),Z2495,Z2495⟩,(R u127 Z3260 127)⟩,⟨⟨Z964,(R (R Z4898 u8 8) u72 72),Z964,Z964⟩,⟨Z1873,Z6134,Z1873,Z1873⟩,⟨Z2678,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2678,Z2678⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1271 90),(R Z5280 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2122,Z6547,Z2122,Z2122⟩,⟨Z2968,Z7646,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4448,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R Z5716 u100 100),Z1452,Z1452⟩,⟨Z2350,Z6836,Z2350,Z2350⟩,⟨(R u127 Z3153 127),Z7827,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z7114,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z982,Z5090,Z982,Z982⟩,⟨Z1925,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1925,Z1925⟩,⟨(R u49 Z2718 49),Z7370,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27395 ok27395)
