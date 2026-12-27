import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 74768132964360) (lf 57349)) (node (lf 10920940896786378440712) (lf 16643981347) (lf 909820588183748650) (lf 10920940896786378440712)) (node (lf 12175328519691862294538) (lf 7379508371979579588652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266859) (lf 1080987063388209236) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033517067) (lf 3457327) (lf 1044909887320686600) (lf 5033517067)) (node (lf 102816619602099) (lf 9664364560) (lf 891813887195267128) (lf 102816619602099)) (node (lf 51133264076821) (lf 105564793733166) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194345) (lf 127558314950668) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 3359063) (lf 1044943972181000204) (lf 5838659603)) (node (lf 12953526453) (lf 9150404801462079504412) (lf 1062958370959065158) (lf 12953526453)) (node (lf 53332555817045) (lf 864791189650931766) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130743) (lf 882810541734133802) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319063) (lf 3416479) (lf 1044942872669356052) (lf 1319063)) (node (lf 1153027620231119008) (lf 864790088797028392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 9150666030031676768320) (lf 7852630117) (lf 7852630117)) (node (lf 114852675792889672658288700) (lf 945863686705791044) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3293449) (lf 801715503818244104) (lf 1597579)) (node (lf 1053937981860438154) (lf 1135030264486920288) (lf 1062942977796276266) (lf 1053937981860438154)) (node (lf 16040714439) (lf 837764094328520748) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930605) (lf 74773166129160) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973575) (lf 3440955) (lf 5905743884) (lf 1140973575)) (node (lf 64325524299827) (lf 774704900767809564) (lf 107758045659196) (lf 64325524299827)) (node (lf 103367511432038939215151174) (lf 7084369478396991160372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255332403) (lf 6375833620) (lf 8255332403) (lf 8255332403))) (node (node (lf 12349341846) (lf 3375457) (lf 1099008059235991564) (lf 12349341846)) (node (lf 138001260044443) (lf 9150449837458353291292) (lf 9003074072938827055186) (lf 138001260044443)) (node (lf 139103322218653) (lf 9150548930943806783542) (lf 139103322218653) (lf 139103322218653)) (node (lf 66527500640313) (lf 1004410480989077554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830173) (lf 1008913528579162128) (lf 120952453791764) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 12482723880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1080973869248577608) (lf 7047274535) (lf 7047274535)) (node (lf 1056887) (lf 945864779774967878) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 765686709349597192) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 819734300642836496) (lf 1098976173398392882) (lf 11142328850567594852366)) (node (lf 131955221397648) (lf 9298059827641410191404) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135039063399366828) (lf 1044940126038065160) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1224996691971784716) (lf 3227973) (lf 1098971775351734284) (lf 1224996691971784716)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 129749620555836) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 8265006135112823734324) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306045013) (lf 127556167467028) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12550627467) (lf 3309929) (lf 1062942977795899412) (lf 12550627467)) (node (lf 35738221977629) (lf 138548935098396) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 131953878499386) (lf 1843297) (lf 1843297)) (node (lf 1153058410315284664) (lf 105015709204536) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148121733) (lf 11543273516) (lf 8707691956389057855526) (lf 12148121733)) (node (lf 7896134315035445444742) (lf 1117002666804314152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 136353267253326) (lf 66528037642343) (lf 66528037642343)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 1062924286098374664) (lf 40134926016521)) (node (lf 16174817453) (lf 98965710602256) (lf 8707908135768241799218) (lf 16174817453)) (node (lf 981902380672499858) (lf 8265105209906579554348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943791) (lf 12818284556) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 3260747) (lf 1098979471933243404) (lf 14161207443)) (node (lf 35737953558581) (lf 6862999529118679597084) (lf 8117513256112264724548) (lf 35737953558581)) (node (lf 121510733439179) (lf 136351522422836) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135043461982863588) (lf 882796792805621798) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736280076) (lf 3228021) (lf 1062950674377408532) (lf 85837127663781805736280076)) (node (lf 516143) (lf 819749693805658152) (lf 516143) (lf 516143)) (node (lf 942147) (lf 117660629778496) (lf 942147) (lf 942147)) (node (lf 16846315739) (lf 6376063036) (lf 16846315739) (lf 16846315739))) (node (node (lf 56628540137479) (lf 12885426211) (lf 1044926379995103270) (lf 56628540137479)) (node (lf 12101532535098123534344) (lf 1008923970718318632) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132506789404873) (lf 136354475212896) (lf 132506789404873) (lf 132506789404873)) (node (lf 8658034753) (lf 129749620613208) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 828737101985054728) (lf 90119)) (node (lf 90067113590792198824411146) (lf 1008919579315667022) (lf 1098971775351881770) (lf 90067113590792198824411146)) (node (lf 1053962173398212802) (lf 8264952087519248678956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 1135039055815114836) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3227955) (lf 9003001974662858768392) (lf 13624369291)) (node (lf 133603213615283) (lf 136349106503696) (lf 8560235107285029503032) (lf 133603213615283)) (node (lf 64327672045637) (lf 9298059828740921819182) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952557) (lf 134148203995148) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237127) (lf 3178841) (lf 115454627168268) (lf 1237127)) (node (lf 1116998273120780468) (lf 102265050841116) (lf 9003074066341757288518) (lf 1116998273120780468)) (node (lf 51133398294557) (lf 900819986669961270) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781943) (lf 105014769680426) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269911) (lf 3359103) (lf 1044943972181000212) (lf 1269911)) (node (lf 614467) (lf 1080962874132037672) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 13422461000) (lf 16443580645) (lf 16443580645)) (node (lf 139105067245805) (lf 122608700555332) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 872488965) (lf 3260685) (lf 891787497707831304) (lf 872488965)) (node (lf 33538124898317) (lf 6862891436130552741904) (lf 9003074050948594499626) (lf 33538124898317)) (node (lf 15101190345) (lf 7379562415175108132908) (lf 15101190345) (lf 15101190345)) (node (lf 13429788193594314407980) (lf 860280996443275272) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892722831) (lf 3277117) (lf 765703198936973324) (lf 13892722831)) (node (lf 64325255864341) (lf 837755296490520604) (lf 1098986069003108412) (lf 64325255864341)) (node (lf 135804116164807) (lf 8855256909476329340980) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 122608700391444) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 3490145) (lf 945847186716147732) (lf 1269787)) (node (lf 1126004372998013082) (lf 8043681221830785957916) (lf 1099005860212703320) (lf 1126004372998013082)) (node (lf 1135030266232520860) (lf 105565599039546) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643491687329514818043960) (lf 122607492595762) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319069) (lf 10469269532) (lf 1044956066809085972) (lf 1319069)) (node (lf 125357547602052) (lf 12885426216) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214782563847118569510) (lf 9150548940839411433544) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1007727) (lf 990900776048754758) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 801715504489578504) (lf 9597689991)) (node (lf 16040452267) (lf 79170474672144) (lf 8560172053591711318066) (lf 16040452267)) (node (lf 1728595) (lf 119858310889516) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 1098983321566609416) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187977) (lf 3162439) (lf 945853783786012684) (lf 1187977)) (node (lf 101717107957911) (lf 94568469331996) (lf 1098999263142838332) (lf 101717107957911)) (node (lf 66526963769417) (lf 900818887158333492) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676557187077582389300) (lf 129755190755348) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1286173) (lf 3309933) (lf 882803388063301652) (lf 1286173)) (node (lf 68723839311901) (lf 1116978477548601372) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 9298167921729048674362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056315) (lf 1062950674377728056) (lf 2056315) (lf 2056315))) (node (node (lf 15302295724) (lf 927848737299611694) (lf 91265371176998) (lf 15302295724)) (node (lf 1646665) (lf 14362001448) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 15033172052) (lf 66528037642341) (lf 66528037642341)) (node (lf 2023647) (lf 115461539430482) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740205152083120300038) (lf 3375401) (lf 7748515291257270468616) (lf 9740205152083120300038)) (node (lf 131954281660588) (lf 9297978747454954586128) (lf 891813885987225656) (lf 131954281660588)) (node (lf 51133264076883) (lf 9150593961442522431532) (lf 51133264076883) (lf 51133264076883)) (node (lf 8855513644349823500462) (lf 107758515421196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 945853788618670227) (lf 3440975) (lf 5906071564) (lf 945853788618670227)) (node (lf 66524816023607) (lf 7600869292068403839004) (lf 990899676335767620) (lf 66524816023607)) (node (lf 121510733373595) (lf 9298086853637220974644) (lf 121510733373595) (lf 121510733373595)) (node (lf 1135041812513980596) (lf 91265841168422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 120957017759898) (lf 3252619) (lf 111055640952852) (lf 120957017759898)) (node (lf 1564847) (lf 11543085096) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 136352327729216) (lf 1990885) (lf 1990885)) (node (lf 16846119099) (lf 127558314950716) (lf 16846119099) (lf 16846119099))) (node (node (lf 127005875364007) (lf 963880284506996808) (lf 9003074048749571244070) (lf 127005875364007)) (node (lf 13490512009) (lf 1135030259721961512) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 138555109113976) (lf 136904835899593) (lf 136904835899593)) (node (lf 17249050873) (lf 1044956066809110620) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 909801896485683208) (lf 1106053)) (node (lf 102816082665643) (lf 138551552344148) (lf 8560172049193664806954) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 100067101294636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 9298276025712291807322) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 3375413) (lf 91262015406092) (lf 15944059559941)) (node (lf 1089971177462849682) (lf 1116971880478834704) (lf 1062950674377670712) (lf 1089971177462849682)) (node (lf 102762974726248130400632900) (lf 123156980039726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974505) (lf 93464864047124) (lf 1974505) (lf 1974505))) (node (node (lf 14429642899) (lf 3391835) (lf 127550328864780) (lf 14429642899)) (node (lf 67624059232299) (lf 9150422815860589019164) (lf 1098989367538155594) (lf 67624059232299)) (node (lf 68725987057693) (lf 12214501430) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440393833) (lf 1098971775352168490) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237135) (lf 3473791) (lf 1044946171204288532) (lf 1237135)) (node (lf 1663171) (lf 900819985864507432) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 131954818023496) (lf 1941733) (lf 1941733)) (node (lf 139104664527069) (lf 1044957722250641476) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 1062924286098046984) (lf 4630618117)) (node (lf 1417387) (lf 702640712344371216) (lf 9002839868166017318962) (lf 1417387)) (node (lf 15101190289) (lf 9150449846254446313516) (lf 15101190289) (lf 15101190289)) (node (lf 139104127639725) (lf 882780300131205128) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706439) (lf 3408193) (lf 1044926379994693644) (lf 13892706439)) (node (lf 12416622771) (lf 85767544438812) (lf 111056580591676) (lf 12416622771)) (node (lf 1108007568553951382) (lf 837768492375031860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315731) (lf 122609103093780) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959644179) (lf 3195235) (lf 1098969576328445972) (lf 3959644179)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 9150449853951027707962) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 1098983324385181746) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 1008913529384468508) (lf 1099005860212703252) (lf 1319057)) (node (lf 98531217821735768226848834) (lf 1080969471201902632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 9150593976835685220424) (lf 15638257831) (lf 15638257831)) (node (lf 909375) (lf 1062972120894373958) (lf 909375) (lf 909375)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 9002812823478508863496) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 6641602564839673528336) (lf 8707755013380910923826) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 138550008840236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449927759) (lf 6375505932) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 3293511) (lf 1098976173398310924) (lf 1812111379)) (node (lf 135801968418983) (lf 8264916049926136627228) (lf 891820484265033796) (lf 135801968418983)) (node (lf 12691900403601495457864) (lf 8855337974269622157364) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676557187076642734132) (lf 134155384815636) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 33537319477269) (lf 3408241) (lf 1098976173398310932) (lf 33537319477269)) (node (lf 68723570745373) (lf 9150566931048665137180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 900825484228100160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8389615675) (lf 107758515421244) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 13087703092) (lf 1098969576328626214) (lf 1368103)) (node (lf 57730333745223) (lf 16643981352) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 119861129461846) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445859000902036996286) (lf 1044957723190165586) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9731907717) (lf 3522857) (lf 8707745983091911983112) (lf 9731907717)) (node (lf 1466419) (lf 7379562399781945344016) (lf 1062950674377441336) (lf 1466419)) (node (lf 51132995625029) (lf 98967723868206) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 115461539381260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931262867980292) (lf 3162451) (lf 891820483057057804) (lf 10182836931262867980292)) (node (lf 66524279119913) (lf 8264952078723155656732) (lf 8560280149878373056580) (lf 66524279119913)) (node (lf 138003407855771) (lf 8265105214304626065460) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147447) (lf 1062954526560845862) (lf 8121147447) (lf 8121147447))) (node (node (lf 270351) (lf 3449251) (lf 127550328635412) (lf 270351)) (node (lf 11806208975238779568160) (lf 1135001672419213352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 981890277923520576) (lf 1892547) (lf 1892547)) (node (lf 68727732084797) (lf 129757338239036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 126456052375686) (lf 688163) (lf 801734198066298922) (lf 126456052375686)) (node (lf 128106595131529) (lf 6641611587432091074604) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 8265105228598277226574) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 17249018097) (lf 1062977062656868447) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1044909887320064008) (lf 1138823)) (node (lf 129205167038635) (lf 1135024766928781398) (lf 8707755008982864412714) (lf 129205167038635)) (node (lf 12322920488879339913230) (lf 9297978762848117375020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930667) (lf 9298276037806919712880) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997286160605194) (lf 3473719) (lf 4026695692) (lf 9887652997286160605194)) (node (lf 33538930286643) (lf 9150593946049359642640) (lf 9003074058645175894072) (lf 33538930286643)) (node (lf 48934106587159) (lf 8265069182209072152622) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255348851) (lf 105015708942356) (lf 8255348851) (lf 8255348851))) (node (node (lf 12416376969) (lf 3178845) (lf 1062970465587003404) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 864776895999770652) (lf 1062964968028831826) (lf 94905178124558541550600218)) (node (lf 12839492374438441861148) (lf 138550679928886) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926621122649) (lf 97862910705714) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 8191210140627507527822) (lf 878301992559493136) (lf 990907372917112852) (lf 8191210140627507527822)) (node (lf 11953940565910847266882) (lf 1008906378532012072) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892455) (lf 8265069196502723313736) (lf 1892455) (lf 1892455)) (node (lf 1153060609606910172) (lf 1098986069003329604) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1613957) (lf 3522833) (lf 8707610875103090622472) (lf 1613957)) (node (lf 1433647) (lf 8855139796094808195088) (lf 97862440943666) (lf 1433647)) (node (lf 16174882961) (lf 900814489111822380) (lf 16174882961) (lf 16174882961)) (node (lf 1135039063399416036) (lf 909801897895477256) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 3522881) (lf 882798990016725004) (lf 9346855575561)) (node (lf 134152768102578) (lf 1080949679992406044) (lf 1062964968028782652) (lf 134152768102578)) (node (lf 48934106603593) (lf 7379562419573154644020) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306159701) (lf 6376062996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550643867) (lf 3342691) (lf 882798990016725012) (lf 12550643867)) (node (lf 33539064438813) (lf 119857237147676) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 113262180548666) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 882806688410271800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15101075617) (lf 131954482479144) (lf 801731999043043366) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 109956800512040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 117661569302606) (lf 16577781927) (lf 16577781927)) (node (lf 2105583) (lf 111063492919370) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 882780298319200264) (lf 13356032135)) (node (lf 12953444497) (lf 95667175669776) (lf 9002920932959310135346) (lf 12953444497)) (node (lf 133605361377491) (lf 9298086849239174463532) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 105014769303564) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 3490121) (lf 101160975794188) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 909834882774548548) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 117659824472116) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028069) (lf 860288695038050342) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51131384569877) (lf 3506545) (lf 945857082320945172) (lf 51131384569877)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 9150485886046581620800) (lf 827427) (lf 827427)) (node (lf 16980599027) (lf 111057050353724) (lf 16980599027) (lf 16980599027))) (node (node (lf 56628540153895) (lf 107214866645050) (lf 9002893904764476096550) (lf 56628540153895)) (node (lf 48933166948361) (lf 123151745450024) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 123159932829786) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 8658067553) (lf 127550328922200) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138699) (lf 3309867) (lf 8707754990291166740488) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 109960827043856) (lf 882806687940509752) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 100067235512366) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657395039200706664) (lf 14965997580) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83418980840616371454885892) (lf 3375445) (lf 1044942872669356044) (lf 83418980840616371454885892)) (node (lf 136901614297269) (lf 7084369465202851627036) (lf 9003056050843736145988) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 102266795671606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 860285396771553322) (lf 7986667575) (lf 7986667575))) (node (node (lf 188431) (lf 3187075) (lf 909834881834975252) (lf 188431)) (node (lf 11806492703664705568800) (lf 864786790262095912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 9150548936441364922432) (lf 1876069) (lf 1876069)) (node (lf 68727329366077) (lf 891820484734795844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999369) (lf 15033172003) (lf 7231952432688632627242) (lf 57728185999369)) (node (lf 58829174300683) (lf 9150368781461153497132) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 1080981565829988436) (lf 1925227) (lf 1925227)) (node (lf 17248952513) (lf 1099005867393450088) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 747672307484426248) (lf 90117)) (node (lf 1333122668064743432) (lf 16644595832) (lf 93464394432554) (lf 1333122668064743432)) (node (lf 129207314800843) (lf 98967589650476) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1117015860944044116) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3506479) (lf 1062924286098604040) (lf 11476787339)) (node (lf 100617462112403) (lf 117657408552976) (lf 8560181064089500958776) (lf 100617462112403)) (node (lf 64327403610181) (lf 864786791604420654) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974511) (lf 129755190755340) (lf 1974511) (lf 1974511))) (node (node (lf 5838921751) (lf 3408215) (lf 1098987168514752524) (lf 5838921751)) (node (lf 136902151184565) (lf 9297978754052024352796) (lf 1098987168514900038) (lf 136902151184565)) (node (lf 68725987057755) (lf 8265006136212335362102) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577880279) (lf 882798991828877354) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319055) (lf 3441021) (lf 1062957271447273492) (lf 1319055)) (node (lf 1597507) (lf 900818886352863272) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9298239982621621616704) (lf 7315693637) (lf 7315693637)) (node (lf 114852675792889672121417788) (lf 945863680263340100) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3326217) (lf 828737101985120264) (lf 1597587)) (node (lf 1053944578930204810) (lf 1117024662070427760) (lf 1098971775352111146) (lf 1053944578930204810)) (node (lf 13893165199) (lf 8264979109117012951084) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314408036) (lf 74773166194696) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3506491) (lf 127550328307724) (lf 3154255887)) (node (lf 64324987412501) (lf 783712100156768284) (lf 990899676335603772) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 7379517383576880857140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7718199347) (lf 14965768212) (lf 7718199347) (lf 7718199347))) (node (node (lf 12349259912) (lf 3408225) (lf 801731996492808212) (lf 12349259912)) (node (lf 855786745484361882) (lf 9298023790048298139676) (lf 1044956066809086040) (lf 855786745484361882)) (node (lf 138553499295962) (lf 9150593966940080570422) (lf 138553499295962) (lf 138553499295962)) (node (lf 113643749955258445950943320) (lf 891817741525762098) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362346513) (lf 85764591607836) (lf 127550328864788) (lf 4362346513)) (node (lf 125357748953282) (lf 102260219002920) (lf 125357748953282) (lf 125357748953282)) (node (lf 7986798663) (lf 1117002666804412488) (lf 7986798663) (lf 7986798663)) (node (lf 1056879) (lf 1004418178912763974) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 8560054936911655288840) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 837748699420753936) (lf 7305793456577180106802) (lf 11142328850567594819598)) (node (lf 131956429406352) (lf 113261241024556) (lf 131956429406352) (lf 131956429406352)) (node (lf 1957999) (lf 1044909887320743944) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784712) (lf 3260741) (lf 97860561813516) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 134148203937852) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 8855301945472603127860) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528305913909) (lf 127550328922132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111115) (lf 3178861) (lf 1098971775351734292) (lf 14698111115)) (node (lf 68723839311925) (lf 963856087936303132) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695256) (lf 136351925076026) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1121531563521933496) (lf 101161445818424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369412781) (lf 13087637548) (lf 882796790993616934) (lf 15369412781)) (node (lf 8486430125394151096454) (lf 1135017065582231592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 138552290541646) (lf 62129454243881) (lf 62129454243881)) (node (lf 2056415) (lf 1044957722653294666) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740205138888510980100) (lf 3227943) (lf 1098953083654209544) (lf 9740205138888510980100)) (node (lf 16174653585) (lf 810727103401459728) (lf 9003056040948131495986) (lf 16174653585)) (node (lf 1089988771729391762) (lf 9150548925446248644652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911055) (lf 6375833612) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 3293515) (lf 107756703416332) (lf 12013756563)) (node (lf 31339772813353) (lf 7084360458003596869660) (lf 8560235113882099269700) (lf 31339772813353)) (node (lf 138003542139091) (lf 138550545711156) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298276040563618513076) (lf 1004410480183771174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10738704538) (lf 3277173) (lf 1098979471933243412) (lf 10738704538)) (node (lf 1581247) (lf 837764092583575592) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 119859653066816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 120952655151164) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811084653856798556166) (lf 12885450816) (lf 1098969576328855590) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1117010363385823272) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 138553498501216) (lf 136904835915977) (lf 136904835915977)) (node (lf 8657969249) (lf 134153237332056) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 74770817318920) (lf 155655)) (node (lf 90068884532267570048622626) (lf 117660831105108) (lf 7305793452179133595690) (lf 90068884532267570048622626)) (node (lf 981897982089117834) (lf 9297969755648862617644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 1135043453861691476) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3277107) (lf 8707908112678497615880) (lf 13624500363)) (node (lf 133602945163411) (lf 138548129792016) (lf 9002956965054864048184) (lf 133602945163411)) (node (lf 51132995510293) (lf 113261375242286) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974509) (lf 134155384815628) (lf 1974509) (lf 1974509))) (node (node (lf 1499287) (lf 3211609) (lf 1062964968028782604) (lf 1499287)) (node (lf 1531963) (lf 837755298235498524) (lf 945866978328461386) (lf 1531963)) (node (lf 68725718605853) (lf 8265042165009354391606) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577650871) (lf 1044940128319766570) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269903) (lf 3383707) (lf 1062958370958917652) (lf 1269903)) (node (lf 680003) (lf 1135006070465789992) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 117661166649416) (lf 15638241477) (lf 15638241477)) (node (lf 139105067245789) (lf 990899676537126980) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 945830694041583624) (lf 1409359877)) (node (lf 59927477723179) (lf 7084252365015470014480) (lf 828760191998033970) (lf 59927477723179)) (node (lf 16174932169) (lf 105564659515436) (lf 16174932169) (lf 16174932169)) (node (lf 13429788191944845590572) (lf 105012487749640) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3326269) (lf 828753594659684364) (lf 11745222795)) (node (lf 64325524299797) (lf 864776894657396764) (lf 108857557303356) (lf 64325524299797)) (node (lf 135804116066455) (lf 7084387492795500675124) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 108858027065364) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946378259) (lf 3514795) (lf 91265370996756) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 8265042150715703230492) (lf 1099008059235991640) (lf 9224227823600260169882)) (node (lf 138553297944732) (lf 864793388674187322) (lf 138553297944732) (lf 138553297944732)) (node (lf 113643749955258445145505848) (lf 1044940128856637490) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805813393) (lf 13087506460) (lf 1062970465587003412) (lf 10805813393)) (node (lf 1630279) (lf 105558753935400) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8265123239698251857992) (lf 16040927463) (lf 16040927463)) (node (lf 1007711) (lf 1044943972181205062) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 7231925392399170682888) (lf 10134560903)) (node (lf 11745419407) (lf 981863889644093456) (lf 8707746006181656166450) (lf 11745419407)) (node (lf 50033618231379) (lf 123156845821996) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 1098953083654496264) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319057) (lf 3211591) (lf 97862440861708) (lf 1319057)) (node (lf 135802102669491) (lf 774704903452196892) (lf 1062977062656868412) (lf 135802102669491)) (node (lf 103972048137830297584173128) (lf 7896107282434980642868) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582258228) (lf 129749620613140) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15944730714125) (lf 3342701) (lf 97862440861716) (lf 15944730714125)) (node (lf 33538661785629) (lf 1134992876326518812) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450662432) (lf 9298239979323086733370) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389615731) (lf 1098979471933562936) (lf 8389615731) (lf 8389615731))) (node (node (lf 15302230148) (lf 1008913530592428078) (lf 990883183661121574) (lf 15302230148)) (node (lf 48933166964805) (lf 14630469672) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227497) (lf 16107044948) (lf 62129454227497) (lf 62129454227497)) (node (lf 2023615) (lf 115455096979538) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740205152083120300036) (lf 3424553) (lf 882780299661443080) (lf 9740205152083120300036)) (node (lf 131953073684624) (lf 7084387473004291375120) (lf 101160975827000) (lf 131953073684624)) (node (lf 48933972369477) (lf 9298167914032467279916) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 108858027065356) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 3457359) (lf 127550328635404) (lf 29139004465171)) (node (lf 66524279136297) (lf 810733700471226396) (lf 1044942872669519940) (lf 66524279136297)) (node (lf 138003542139035) (lf 963869282075836468) (lf 138003542139035) (lf 138003542139035)) (node (lf 1135043461982748852) (lf 122606687289382) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14765236378) (lf 3375481) (lf 115454224334868) (lf 14765236378)) (node (lf 1581121) (lf 94563637493800) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 138551351017536) (lf 1876163) (lf 1876163)) (node (lf 9298289549712696230074) (lf 129749620351036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100067236438150) (lf 1008916274136809507) (lf 801734196187250730) (lf 100067236438150)) (node (lf 128106595147913) (lf 1117024657037197352) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 963883575726997582) (lf 136905372803273) (lf 136905372803273)) (node (lf 17249050865) (lf 1044957723861254236) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 945830694041518088) (lf 1138821)) (node (lf 96218878664843) (lf 981902379597906006) (lf 8707746001783609655338) (lf 96218878664843)) (node (lf 1695823) (lf 819749695819005996) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 9150666047623862812768) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3424565) (lf 93461307097100) (lf 24740957921293)) (node (lf 1089973376486105234) (lf 8265105194513416765456) (lf 1098979471933505592) (lf 1089973376486105234)) (node (lf 102762974726248130400632852) (lf 131953073193006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105585) (lf 122606955347988) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 3440987) (lf 129749620555788) (lf 12282159239)) (node (lf 32439015923739) (lf 9297996768450533867548) (lf 9003074068540780544074) (lf 32439015923739)) (node (lf 68725718556701) (lf 123157516910646) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528440393817) (lf 1099000916034355242) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1564823) (lf 3506559) (lf 1062960569982205972) (lf 1564823)) (node (lf 1728707) (lf 12214255656) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 136352864600136) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131228) (lf 1062957277017636932) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 1098953083653881864) (lf 4630683653)) (node (lf 15906218155) (lf 7895909104260166680592) (lf 882803388063383602) (lf 15906218155)) (node (lf 16174932113) (lf 9298023798844391161900) (lf 16174932113) (lf 16174932113)) (node (lf 139104396091621) (lf 1004410478170505224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3440961) (lf 1098969576328445964) (lf 13892968591)) (node (lf 134702591025331) (lf 963856087935942684) (lf 1044946171204288572) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 8264979113515059462196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315699) (lf 115455096930324) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 3228003) (lf 801734195516096532) (lf 6107389979)) (node (lf 68723839311931) (lf 113260167282716) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 9298023806540972556346) (lf 778331) (lf 778331)) (node (lf 136905775456441) (lf 1099000916571226162) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1581217) (lf 109964249595944) (lf 1099008059235991572) (lf 1581217)) (node (lf 98530627489893313900199942) (lf 1116998268757737512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 9298167929425630068808) (lf 16040911047) (lf 16040911047)) (node (lf 115457138689183988937637950) (lf 1098987168514957382) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 828737104132898824) (lf 13355835527)) (node (lf 12953444525) (lf 94567664025616) (lf 9002902918560800620594) (lf 12953444525)) (node (lf 102157552558725185994768402) (lf 927836086876094508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449927727) (lf 14965440524) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 3342663) (lf 101159096745996) (lf 3422724115)) (node (lf 135801968320663) (lf 9150359765465805717532) (lf 8560181070686570725444) (lf 135801968320663)) (node (lf 12691900407449987498056) (lf 9298059832039456702516) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104933028083) (lf 860280998456541222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537319477261) (lf 3441009) (lf 101159096746004) (lf 33537319477261)) (node (lf 95507501207548606221221916) (lf 9150593952646429409308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 843877) (lf 7896107289032050409536) (lf 843877) (lf 843877)) (node (lf 8255332411) (lf 122608700391484) (lf 8255332411) (lf 8255332411))) (node (node (lf 30239724216359) (lf 1080971125033140276) (lf 7748515307749944885286) (lf 30239724216359)) (node (lf 48933166964745) (lf 16912449576) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 123159664394326) (lf 62129453998121) (lf 62129453998121)) (node (lf 2105473) (lf 1062964968028889170) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490004101) (lf 3162411) (lf 9002893888271801679880) (lf 13490004101)) (node (lf 32439284441139) (lf 105562780467216) (lf 1098979471933276216) (lf 32439284441139)) (node (lf 64327672045651) (lf 8855247898978539700270) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657386792662171752) (lf 122609640030220) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981046450943836164) (lf 3195219) (lf 945863679390810124) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 8855247889082935050268) (lf 8707854102468317904964) (lf 66524816023593)) (node (lf 138003407790235) (lf 8855401024664405458996) (lf 138003407790235) (lf 138003407790235)) (node (lf 7986896983) (lf 1098983323579875366) (lf 7986896983) (lf 7986896983))) (node (node (lf 778273) (lf 3473785) (lf 129749620326420) (lf 778273)) (node (lf 11806492703664705601592) (lf 810743593928343592) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1008911876090396736) (lf 1990891) (lf 1990891)) (node (lf 70926889558125) (lf 134148203995196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338833174537) (lf 1597524) (lf 8707664936990316838954) (lf 31338833174537)) (node (lf 15638012041) (lf 7379481350381815316524) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 9150548944137946316878) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 17249018081) (lf 1062977070374420584) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1062924286097981448) (lf 1204359)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 8707773023381373927466) (lf 102816082649227)) (node (lf 13893198023) (lf 7084387488397454164012) (lf 13893198023) (lf 13893198023)) (node (lf 68726792478765) (lf 107764958093380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652997285959254020) (lf 3506487) (lf 107756703088652) (lf 9887652997285959254020)) (node (lf 31339638579221) (lf 9150666003643397701648) (lf 891820483057057852) (lf 31339638579221)) (node (lf 65426915254343) (lf 9298086850338686091310) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679251) (lf 122607894986772) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416458889) (lf 3244381) (lf 1098999263142838284) (lf 12416458889)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 1098993765584666706) (lf 102816351084699)) (node (lf 139103322218715) (lf 9298086854736732602422) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528306077785) (lf 122607492366386) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 878304191582781456) (lf 1044950569250865172) (lf 1318945)) (node (lf 11953868501719538221060) (lf 1116992771199516712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449944167) (lf 963880277192114248) (lf 7449944167) (lf 7449944167)) (node (lf 1139548161054703836) (lf 1099000917779185732) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3391763) (lf 765686707470549000) (lf 1105927)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 990889780730888242) (lf 25841409253391)) (node (lf 16175079569) (lf 8043681230626878980140) (lf 16175079569) (lf 16175079569)) (node (lf 9298240007368016167084) (lf 945830694914506760) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18143082815497) (lf 3547567) (lf 93464394285068) (lf 18143082815497)) (node (lf 1499191) (lf 1116978477548240924) (lf 1098993765584617532) (lf 1499191)) (node (lf 66526426882133) (lf 105565196386356) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159669) (lf 14965997588) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14698127515) (lf 3457383) (lf 909820588183601172) (lf 14698127515)) (node (lf 68723570860077) (lf 123155772080156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 12482936890) (lf 1827035) (lf 1827035)) (node (lf 141303956185273) (lf 1004410481391730744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 319523) (lf 138546786926627) (lf 8560090982201348735014) (lf 319523)) (node (lf 118211393167559) (lf 981894675969933352) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 119860592590926) (lf 15503777959) (lf 15503777959)) (node (lf 2105567) (lf 111057050468426) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122313) (lf 3473695) (lf 74772696760328) (lf 1122313)) (node (lf 16174817455) (lf 9297942718657935556624) (lf 1044932977064869938) (lf 16174817455)) (node (lf 120410953375891) (lf 1008900880974118956) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 105015306240012) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3162443) (lf 990893079265738764) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 95667980976156) (lf 8707773037675025088580) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 119858847760436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104933028021) (lf 1004403883113906214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51131384569869) (lf 3539313) (lf 101160975794196) (lf 51131384569869)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 876647) (lf 9298059838636526469184) (lf 876647) (lf 876647)) (node (lf 16980599019) (lf 122609103093820) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724199943) (lf 963877535123947578) (lf 909818390100131878) (lf 30239724199943)) (node (lf 57729259970569) (lf 131948912214056) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 136354072559706) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 8658067521) (lf 127558314950744) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2885787659) (lf 3326251) (lf 9002902895471056437256) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 900799095949033488) (lf 8560172056890246201400) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 7084387489496965791790) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 120952655151116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645553156100) (lf 3424597) (lf 1062957271447273484) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 7379517370382741323804) (lf 9003074065242245660740) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 9297996782744185028662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130803) (lf 860288695306485802) (lf 16712130803) (lf 16712130803))) (node (node (lf 778255) (lf 3219847) (lf 945863679390810132) (lf 778255)) (node (lf 12953526433) (lf 11677319208) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 8855446067257749012544) (lf 7315726437) (lf 7315726437)) (node (lf 68727329235005) (lf 1004411581708681284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1333096278779019272) (lf 15033172035) (lf 828755795830571050) (lf 1333096278779019272)) (node (lf 12175328519692063694914) (lf 6715425585324827770924) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 1117010363385823316) (lf 7315742795) (lf 7315742795)) (node (lf 17248821441) (lf 1099008064269221996) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 765686706262343688) (lf 155653)) (node (lf 1400875) (lf 16913031292) (lf 990885382684377130) (lf 1400875)) (node (lf 120410416439435) (lf 810742496564248620) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1135030259721961556) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3522863) (lf 1098953083654438920) (lf 13624270987)) (node (lf 133602945179827) (lf 119856431841296) (lf 909828285704781880) (lf 133602945179827)) (node (lf 48933972254741) (lf 109962840309806) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 129749620613132) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044238822162438) (lf 3424599) (lf 1062960569982205964) (lf 10256777044238822162438)) (node (lf 16711622837) (lf 7084387479601361141788) (lf 8707908146763358076998) (lf 16711622837)) (node (lf 53332555816989) (lf 9150449851752004452406) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880247) (lf 891817740988891178) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564833) (lf 3506557) (lf 1098986069003108372) (lf 1564833)) (node (lf 565315) (lf 12080021544) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9298276011418640646208) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 1004418178778546244) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 873778601320824964) (lf 3178765) (lf 74770817384456) (lf 873778601320824964)) (node (lf 1053944579064422538) (lf 702640709391581200) (lf 8707908131370195288106) (lf 1053944579064422538)) (node (lf 16040714383) (lf 9150422824656682041388) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630956) (lf 122604673466376) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301739535) (lf 3522875) (lf 129749619998732) (lf 5301739535)) (node (lf 33538930286613) (lf 810733698323644444) (lf 1044942872669356092) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 100067638165556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 107764957872148) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165808402568) (lf 3440993) (lf 91263491948564) (lf 101165808402568)) (node (lf 1126004372998078634) (lf 109961632350236) (lf 1098999263142838360) (lf 1126004372998078634)) (node (lf 123160135155868) (lf 9298276005921082507318) (lf 123160135155868) (lf 123160135155868)) (node (lf 113643749955258445950943288) (lf 1004411580500721714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830161) (lf 85766403588124) (lf 129749620555796) (lf 6509830161)) (node (lf 109964384813188) (lf 1135009369000722472) (lf 109964384813188) (lf 109964384813188)) (node (lf 7986798631) (lf 1135017065582329928) (lf 7986798631) (lf 7986798631)) (node (lf 1056863) (lf 108858027212870) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3293461) (lf 8707628889501600137224) (lf 4764917767)) (node (lf 11745452199) (lf 900799095143464976) (lf 7453367409167124955186) (lf 11745452199)) (node (lf 1080987069697294480) (lf 11543412780) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7584211051) (lf 1062954524547579912) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971768328) (lf 3293509) (lf 882803388063301644) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 7084324429206577840156) (lf 1044956066809086012) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 9298023803242437673012) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 127558314950676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698373275) (lf 3244397) (lf 828760191729549332) (lf 14698373275)) (node (lf 35738221912093) (lf 981870486714220572) (lf 35738221912093) (lf 35738221912093)) (node (lf 12986944728738600517664) (lf 138550948364346) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153058410315186360) (lf 122607895248952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15369412741) (lf 837765192699297838) (lf 891803990382575654) (lf 15369412741)) (node (lf 8486466154191170060422) (lf 13825065000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 14362001492) (lf 66527500755017) (lf 66527500755017)) (node (lf 2056383) (lf 1062960569982378058) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 7305793433487435923464) (lf 79791760605864921497911300)) (node (lf 16174817425) (lf 7896017190651223769104) (lf 9003074055346641010738) (lf 16174817425)) (node (lf 1089990970752647314) (lf 9298122878036193493036) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040911023) (lf 14965768204) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 3342667) (lf 108856349261836) (lf 14161240211)) (node (lf 66524279136309) (lf 7379508363183486566428) (lf 8707809066472044118084) (lf 66524279136309)) (node (lf 121510733439131) (lf 927840484922605620) (lf 121510733439131) (lf 121510733439131)) (node (lf 1135043461982863540) (lf 1004411579695415334) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120957017759898) (lf 3309941) (lf 107756703416340) (lf 120957017759898)) (node (lf 1564859) (lf 864785690750451752) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 123158187999296) (lf 1892581) (lf 1892581)) (node (lf 16846250203) (lf 127550328660028) (lf 16846250203) (lf 16846250203))) (node (node (lf 88859811120682653817520134) (lf 13087801408) (lf 8707908129171172032550) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 1080987063388209192) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 136355548954736) (lf 136905372803301) (lf 136905372803301)) (node (lf 8657969217) (lf 134148203995224) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 882780298318807048) (lf 155659)) (node (lf 90068884478223274941366282) (lf 123158389325908) (lf 7748515309948968140842) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 7084369473998944649260) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 9150593984532266614870) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820593553129611) (lf 3309875) (lf 9003056017858387312648) (lf 909820593553129611)) (node (lf 837769598330101906) (lf 963849490866536464) (lf 990893079266000952) (lf 837769598330101906)) (node (lf 64327672045589) (lf 11677630510) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952553) (lf 105014500835348) (lf 17248952553) (lf 17248952553))) (node (node (lf 1761431) (lf 3277145) (lf 1098993765584617484) (lf 1761431)) (node (lf 33539064487979) (lf 8264979100320919928860) (lf 1044946171204403274) (lf 33539064487979)) (node (lf 68725987057749) (lf 9150485880549023481910) (lf 68725987057749) (lf 68725987057749)) (node (lf 9150697582724241866934) (lf 1062954526829281322) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564827) (lf 3408255) (lf 1098987168514752532) (lf 1564827)) (node (lf 1614019) (lf 837769590141796392) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 119860189937736) (lf 1908965) (lf 1908965)) (node (lf 141304224719085) (lf 1044942878508122180) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 990866690986377224) (lf 4630585349)) (node (lf 59926403964941) (lf 7379400270195359711248) (lf 7231952437086679138354) (lf 59926403964941)) (node (lf 13893181585) (lf 864785692092792876) (lf 13893181585) (lf 13893181585)) (node (lf 13429788193594314358828) (lf 122604673794056) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3350935) (lf 91263491948556) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 900805692213231644) (lf 1044943972181000252) (lf 11363716799950966136882)) (node (lf 1108007568553951430) (lf 7379535397975390371892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 122608834625556) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 3539297) (lf 990883183660941332) (lf 3959660571)) (node (lf 35738222026805) (lf 8855337961075482624028) (lf 9003056064037875679324) (lf 35738222026805)) (node (lf 138553499295900) (lf 8265006138411358617658) (lf 138553499295900) (lf 138553499295900)) (node (lf 113643749955257345633878072) (lf 1044957721042681906) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12953329821) (lf 107212853379100) (lf 1098999263142838292) (lf 12953329821)) (node (lf 47834058006599) (lf 963875879145439272) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 9150566955237920948296) (lf 16577798375) (lf 16577798375)) (node (lf 974959) (lf 1044957722384859206) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 7748434226463977652232) (lf 11208302727)) (node (lf 16040452263) (lf 1008885487810969616) (lf 9002893911361545863218) (lf 16040452263)) (node (lf 63227757748243) (lf 131952938975276) (lf 63227757748243) (lf 63227757748243)) (node (lf 7449960527) (lf 1099000913752653832) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 3227975) (lf 1044932977064558604) (lf 1204243)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 1099005860212703292) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 8043681235024925491252) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 112434528969722038816768052) (lf 129757338238996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 33537051025421) (lf 3285391) (lf 1044932977064558612) (lf 33537051025421)) (node (lf 68723570810925) (lf 8265105201110486532124) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 9298276008120105762874) (lf 17248821469) (lf 17248821469)) (node (lf 8389615723) (lf 1099000916973879352) (lf 8389615723) (lf 8389615723))) (node (node (lf 15302295684) (lf 12080021539) (lf 1044926379994873894) (lf 15302295684)) (node (lf 57729259987013) (lf 15033172008) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 16643981396) (lf 66527500738601) (lf 66527500738601)) (node (lf 1958111) (lf 122609640079442) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9731907719) (lf 3457321) (lf 8117450172732132589576) (lf 9731907719)) (node (lf 131954281660560) (lf 102264245534736) (lf 990893079265771576) (lf 131954281660560)) (node (lf 64327403610195) (lf 9298276000423524368428) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 122608834625548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801122323) (lf 3490127) (lf 129749620326412) (lf 46732801122323)) (node (lf 35737953542185) (lf 7896017197248293535772) (lf 1062957271447437380) (lf 35737953542185)) (node (lf 138003407855819) (lf 1008905279020630068) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023543) (lf 990883183862710310) (lf 2023543) (lf 2023543))) (node (node (lf 14765260957) (lf 3408249) (lf 5906071572) (lf 14765260957)) (node (lf 35738222010401) (lf 1008900880973791272) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925351) (lf 927847081992372288) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 129755190755388) (lf 2072701) (lf 2072701))) (node (node (lf 126456052433063) (lf 1008916274136809539) (lf 7231925411090868355114) (lf 126456052433063)) (node (lf 15638012101) (lf 1135039055815114792) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1008919572671791182) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 17249050849) (lf 1062970465587028060) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 74772696367112) (lf 1204357)) (node (lf 129204361732267) (lf 1008923977362178134) (lf 9002893906963499352106) (lf 129204361732267)) (node (lf 43435743043599) (lf 8264961094718503436332) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 9298240000213807661152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 97859890479116) (lf 80999653353768227677749252)) (node (lf 1089973376620322962) (lf 9150548910053085855760) (lf 8707908139066776682552) (lf 1089973376620322962)) (node (lf 1761367) (lf 136351119769646) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 105015306240020) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 3473755) (lf 134148203937804) (lf 14429642887)) (node (lf 67623924949035) (lf 7379562406379015110684) (lf 990907372917162066) (lf 67623924949035)) (node (lf 12839492374438441861204) (lf 131953610063926) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66528440295513) (lf 860288695843356722) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1826967) (lf 3539327) (lf 1098989367538040852) (lf 1826967)) (node (lf 1613893) (lf 100061195714600) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 138551887888456) (lf 2007269) (lf 2007269)) (node (lf 1153060609606975724) (lf 1062957271447494724) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1122437) (lf 3457297) (lf 747672310840082440) (lf 1122437)) (node (lf 15906218155) (lf 8043483056850111528976) (lf 891810587452342322) (lf 15906218155)) (node (lf 16175079625) (lf 109962706092076) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091565) (lf 891787499385962504) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842263877932630150) (lf 3473729) (lf 801734195516096524) (lf 7600842263877932630150)) (node (lf 16443154611) (lf 981870486713860124) (lf 990907372917112892) (lf 16443154611)) (node (lf 9076798001593970114710) (lf 8855274923874838855732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 122609640030228) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 3260771) (lf 828755793682972692) (lf 10537361555)) (node (lf 33539064504349) (lf 10469670940) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 109963645616186) (lf 778327) (lf 778327)) (node (lf 141303956283625) (lf 122607895019576) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1843361) (lf 327715) (lf 765703200144965670) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 1135012667535654952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9298276015816687157320) (lf 16040911015) (lf 16040911015)) (node (lf 2105595) (lf 1099000917913403462) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 8560117987306438590472) (lf 11208417415)) (node (lf 11745468561) (lf 8264916043329066860560) (lf 909824987169898546) (lf 11745468561)) (node (lf 102158438002440724053245970) (lf 8265069181109560524844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 105014500835340) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3375433) (lf 882806686598234124) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 8707755023276515573828) (lf 7010591510958326464662)) (node (lf 12691900407449987481672) (lf 113261777895476) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905641320629) (lf 860285396503117862) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537050976269) (lf 3457393) (lf 882806686598234132) (lf 33537050976269)) (node (lf 95509714830349899919687724) (lf 9298167905236374257692) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 876645) (lf 8265042170506912530496) (lf 876645) (lf 876645)) (node (lf 8255266907) (lf 108864469516348) (lf 8255266907) (lf 8255266907))) (node (node (lf 56628003282983) (lf 1008913531129298998) (lf 882796792335859750) (lf 56628003282983)) (node (lf 57729259986953) (lf 1117005965339246632) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 131955757547606) (lf 66527500509225) (lf 66527500509225)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13490069641) (lf 3244331) (lf 891787498916200456) (lf 13490069641)) (node (lf 63225878437907) (lf 8265006115321614434320) (lf 7305793459875714990136) (lf 63225878437907)) (node (lf 51132995624981) (lf 9297969756748374245422) (lf 51132995624981) (lf 51132995624981)) (node (lf 1657395039200723052) (lf 12818513932) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10182981059645553156114) (lf 3277139) (lf 107758045659148) (lf 10182981059645553156114)) (node (lf 106115288719541) (lf 9297969746852769595420) (lf 9003002007648207601732) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 9298167918430513791028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986896951) (lf 1098969576328912934) (lf 7986896951) (lf 7986896951))) (node (node (lf 221207) (lf 3506553) (lf 134148203708436) (lf 221207)) (node (lf 96718788228421268288241696) (lf 819750793317302312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 1116998268757901376) (lf 1990851) (lf 1990851)) (node (lf 70926889558077) (lf 134155384815676) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 57728185999399) (lf 14362894422) (lf 9002812842170206535722) (lf 57728185999399)) (node (lf 1044945627757707400) (lf 783720898799976492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 9298239990318203011150) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 17249018049) (lf 1099005865245966440) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1098953083653816328) (lf 1597575)) (node (lf 837765199746654346) (lf 1080987068958376032) (lf 9002920928561263624234) (lf 837765199746654346)) (node (lf 16040714443) (lf 7379535393577343860780) (lf 16040714443) (lf 16040714443)) (node (lf 68727060930661) (lf 122609640030271) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997286160605188) (lf 3359035) (lf 111055640625164) (lf 9887652997286160605188)) (node (lf 64325255864371) (lf 9298239956233342550032) (lf 909834881834975292) (lf 64325255864371)) (node (lf 48934106488855) (lf 1008901980485746734) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679219) (lf 4228349972) (lf 7852679219) (lf 7852679219))) (node (node (lf 101165808402568) (lf 3277149) (lf 1062977062656868364) (lf 101165808402568)) (node (lf 138001260109995) (lf 8265006121918684200988) (lf 9003002015344788996178) (lf 138001260109995)) (node (lf 123709890977949) (lf 1008906378532257846) (lf 123709890977949) (lf 123709890977949)) (node (lf 66528306077753) (lf 882810542271004722) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214830097) (lf 927848735286345744) (lf 1062964968028782612) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 1135007169977434152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 981894675970031688) (lf 7986815079) (lf 7986815079)) (node (lf 1153060609204256988) (lf 909835982755938374) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 7231889363602151653384) (lf 1543577607)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 1044932977064640562) (lf 61026049810471)) (node (lf 131956429406408) (lf 8265042159511796252716) (lf 131956429406408) (lf 131956429406408)) (node (lf 1080994218402152620) (lf 74773166751752) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035172900632860393480) (lf 3178821) (lf 1044928579017981964) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 1134992876326158364) (lf 120952453791804) (lf 31339772796967)) (node (lf 53332287348809) (lf 864790090139303988) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867093) (lf 120952655151124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 3178857) (lf 93464394285076) (lf 12550627475)) (node (lf 68723570860061) (lf 131951865233436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 117660227125306) (lf 1827031) (lf 1827031)) (node (lf 1153058410315284712) (lf 1004411580903374904) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 352291) (lf 138546787147816) (lf 9002812839971183280166) (lf 352291)) (node (lf 127008023060679) (lf 1008916274136809512) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 123159127523406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105535) (lf 990902975072010314) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541129293831) (lf 3490079) (lf 990866690986704904) (lf 22541129293831)) (node (lf 16174669969) (lf 7084360451406527102992) (lf 1062947375842787378) (lf 16174669969)) (node (lf 133605361344659) (lf 1116987273641623596) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194287) (lf 122607492284428) (lf 16175194287) (lf 16175194287))) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 1044936275599491084) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 9297942725255005323292) (lf 9002920942854914785348) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 123157382692916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641205941) (lf 105014501015590) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127537679366701088780) (lf 3178869) (lf 990893079265738772) (lf 85837127537679366701088780)) (node (lf 516155) (lf 783720896249823272) (lf 516155) (lf 516155)) (node (lf 942183) (lf 113262583201856) (lf 942183) (lf 942183)) (node (lf 16980599003) (lf 122609640030268) (lf 16980599003) (lf 16980599003))) (node (node (lf 56628540203047) (lf 1008913531397734458) (lf 9002956955159259398182) (lf 56628540203047)) (node (lf 57730333745161) (lf 136347495596072) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205353373736) (lf 138553095848026) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 8658034801) (lf 129749620555839) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 5033271307) (lf 3359023) (lf 9002920909869565952008) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 8265042144118633463824) (lf 8707746009480191049784) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 102266258800686) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194349) (lf 127556167467020) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 3473749) (lf 1098986069003108364) (lf 1237015)) (node (lf 136902151184567) (lf 100066027552796) (lf 909835982286176326) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 7379562420672666271798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 105014769451050) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614215221262) (lf 3375485) (lf 107758045659156) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 819754091852234792) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 9150593972437638709312) (lf 7852597349) (lf 7852597349)) (node (lf 68726792364093) (lf 909834889686761540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1333122668064743462) (lf 15033983072) (lf 8707691958588081111082) (lf 1333122668064743462)) (node (lf 12175256455500754599946) (lf 6862999537914772619308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 1117012562409111636) (lf 7315742763) (lf 7315742763)) (node (lf 9482761497348356702400) (lf 1099008059235991647) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 801715503818178568) (lf 286725)) (node (lf 32438747504683) (lf 963883583041880142) (lf 1044928579018129450) (lf 32438747504683)) (node (lf 129206509461643) (lf 7896017206044386557996) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 1117024657037197396) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3162419) (lf 8707854069482969071624) (lf 11476885643)) (node (lf 102816485367955) (lf 123154966773776) (lf 945857082723811384) (lf 102816485367955)) (node (lf 64327403610133) (lf 8265042160611307880494) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177961) (lf 134153237331980) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237139) (lf 3490135) (lf 1098989367538040844) (lf 1237139)) (node (lf 16711688377) (lf 7379535384781250838556) (lf 9003056051943247773766) (lf 16711688377)) (node (lf 68725718605909) (lf 109963377180726) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 1004411579963850794) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826977) (lf 3539325) (lf 108857557303316) (lf 1826977)) (node (lf 581699) (lf 98961684070440) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 113263120072776) (lf 15906709733) (lf 15906709733)) (node (lf 114852675792886373586534460) (lf 107758515585092) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 3244301) (lf 882780298318872584) (lf 1089541)) (node (lf 1417261) (lf 6641530507245635469328) (lf 9003056036550084984874) (lf 1417261)) (node (lf 8781650092016033906830) (lf 9297996777246626889772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 1004393985495842824) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301985295) (lf 3178813) (lf 134148203380748) (lf 5301985295)) (node (lf 64325524332597) (lf 819740897712603164) (lf 1062957271447273532) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 819754093865517108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846332147) (lf 107758515421204) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341832) (lf 3473761) (lf 882796790993436692) (lf 12349341832)) (node (lf 1126004372998078618) (lf 900805693018800156) (lf 1062977062656868440) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 7379562422871689527354) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950812216) (lf 105015306551346) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6510092321) (lf 810733699330375708) (lf 134148203937812) (lf 6510092321)) (node (lf 1026930679425286276) (lf 900825483422728232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 8265105225299742343240) (lf 6912794663) (lf 6912794663)) (node (lf 1007735) (lf 122608834773062) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 9002776794681489833992) (lf 4765048839)) (node (lf 11745452175) (lf 9664004112) (lf 882803389405626418) (lf 11745452175)) (node (lf 131956429357200) (lf 117659287601196) (lf 131956429357200) (lf 131956429357200)) (node (lf 7584211047) (lf 1062924286098661384) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187983) (lf 3342661) (lf 891810587452260364) (lf 1187983)) (node (lf 101717107957927) (lf 7379472334386467536924) (lf 1062970465587003452) (lf 101717107957927)) (node (lf 66526426865737) (lf 109963242962996) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389332) (lf 129749620350996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8043618171440365453450) (lf 3260781) (lf 97860561813524) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 1008892084881096732) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537184) (lf 1135009369000935482) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058410180968632) (lf 1062954527768805432) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12081004676) (lf 13087653934) (lf 945847186716327974) (lf 12081004676)) (node (lf 8486466157489704943750) (lf 688168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 14630469716) (lf 66527500754985) (lf 66527500754985)) (node (lf 2023663) (lf 1098989367538212938) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740205152082650513412) (lf 3326247) (lf 7453367386077380771848) (lf 9740205152082650513412)) (node (lf 105564794618000) (lf 9297969740255699828752) (lf 882806686598266936) (lf 105564794618000)) (node (lf 8929206034056095482002) (lf 9298140892434703007788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 107764957872140) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 3359055) (lf 115454224334860) (lf 14161436819)) (node (lf 35737953558569) (lf 98966515908636) (lf 9002956971651933814852) (lf 35737953558569)) (node (lf 138003542139083) (lf 7896134304032744914996) (lf 138003542139083) (lf 138003542139083)) (node (lf 1117027414004498612) (lf 1004418176765280294) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 120957017759898) (lf 3342709) (lf 108856349261844) (lf 120957017759898)) (node (lf 1564855) (lf 900814488306286632) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 131954281152576) (lf 1925349) (lf 1925349)) (node (lf 16846250171) (lf 127556167467068) (lf 16846250171) (lf 16846250171))) (node (node (lf 100617059360903) (lf 109964249694280) (lf 9003056034351061729318) (lf 100617059360903)) (node (lf 15638012103) (lf 1117015860944044072) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 138554572243056) (lf 132506789388489) (lf 132506789388489)) (node (lf 8657838145) (lf 134155384815704) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 891787497707765768) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 136352529055828) (lf 882798991359115306) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 7379517379178834346028) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 9298276023513268551766) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3326259) (lf 9003074032256896827400) (lf 15944059559947)) (node (lf 1089973376620331187) (lf 1008885487811330064) (lf 1044936275599753272) (lf 1089973376620331187)) (node (lf 64327135043605) (lf 117659421818926) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 105014769303572) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 3359067) (lf 120952453791756) (lf 12282159251)) (node (lf 67624059232307) (lf 8855274910680699322396) (lf 1062960569982320714) (lf 67624059232307)) (node (lf 53332555767837) (lf 9298059833138968330294) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 1098983323848310826) (lf 2039929) (lf 2039929))) (node (node (lf 1826971) (lf 3441023) (lf 111056580591636) (lf 1826971)) (node (lf 1630403) (lf 864791188308672552) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 123158724870216) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719069) (lf 1044942872669577284) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1044909887320129544) (lf 1409392645)) (node (lf 59927477723149) (lf 85771570872336) (lf 828760193877082162) (lf 59927477723149)) (node (lf 16175079631) (lf 8265006130714777223212) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091627) (lf 882810539452432392) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 3375425) (lf 990883183660941324) (lf 11745222791)) (node (lf 11363716799950966136852) (lf 10469310492) (lf 1062958370958917692) (lf 11363716799950966136852)) (node (lf 999917328870719638) (lf 102266661453876) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 111057050353684) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 3162467) (lf 1062940778772611092) (lf 6107144219)) (node (lf 35738222026797) (lf 9150485866255372320796) (lf 9003074085033454960744) (lf 35738222026797)) (node (lf 1826911) (lf 8855301948771138011194) (lf 1826911) (lf 1826911)) (node (lf 136905775554793) (lf 1062954527366152242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15100813469) (lf 963877533110681628) (lf 1062977062656868372) (lf 15100813469)) (node (lf 47834057990151) (lf 1008911876090232872) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 8855446071655795523656) (lf 15638257863) (lf 15638257863)) (node (lf 909407) (lf 1062958370959122502) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 8707664918298619166728) (lf 13355786375)) (node (lf 16040452239) (lf 1134986279256391696) (lf 891810588660383794) (lf 16040452239)) (node (lf 63228026183699) (lf 136350985551916) (lf 63228026183699) (lf 63228026183699)) (node (lf 7449960495) (lf 12817956876) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 3260743) (lf 1062947375842476044) (lf 1543675923)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 1099008059235991612) (lf 100617327796375)) (node (lf 12691900407449987498068) (lf 8265042163909842763828) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676543674628493180980) (lf 134153237331988) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143888187405) (lf 3375473) (lf 1062947375842476052) (lf 18143888187405)) (node (lf 68723570810909) (lf 9150548916650155622428) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 109964048269376) (lf 15101304993) (lf 15101304993)) (node (lf 8389615707) (lf 107764957872188) (lf 8389615707) (lf 8389615707))) (node (node (lf 125356406571140) (lf 12080144436) (lf 1062940778772791334) (lf 125356406571140)) (node (lf 40136939708425) (lf 16107044904) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 16912449620) (lf 66528037642313) (lf 66528037642313)) (node (lf 1958079) (lf 1044950569250971730) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13490004103) (lf 3506473) (lf 8560172030501967134728) (lf 13490004103)) (node (lf 131954281644176) (lf 9297996761853464100880) (lf 1044936275599523896) (lf 131954281644176)) (node (lf 48933972369429) (lf 7379508373079091216430) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084186217) (lf 111057050353676) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801187861) (lf 3539279) (lf 134148203708428) (lf 46732801187861)) (node (lf 66524816023605) (lf 8043591149838238384156) (lf 1098986069003272260) (lf 66524816023605)) (node (lf 120410684874907) (lf 1135006070466052148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147479) (lf 1044957720237375526) (lf 8121147479) (lf 8121147479))) (node (node (lf 270359) (lf 3424633) (lf 120952453562388) (lf 270359)) (node (lf 70922862567481) (lf 1116987273641295912) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990887) (lf 963875879145603136) (lf 1990887) (lf 1990887)) (node (lf 68727732084845) (lf 129749620613180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 126455515504774) (lf 13826023502) (lf 7453286339975785627690) (lf 126455515504774)) (node (lf 13490495625) (lf 1135043453861691432) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 1117005965339295822) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17249050817) (lf 1062977068226936936) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 990866690986311688) (lf 1597573)) (node (lf 102815948431499) (lf 1117010368419266646) (lf 8560181056392919564330) (lf 102815948431499)) (node (lf 12322920488879339945998) (lf 9150404810258172526636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 9298276029010826690656) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 101158828015628) (lf 9887652990688889487364)) (node (lf 1482805) (lf 9298122862643030704144) (lf 9003056044246666379320) (lf 1482805)) (node (lf 48934106587207) (lf 138550143057966) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 122607492284436) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 3490139) (lf 1044956066809085964) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 105563585773596) (lf 1044950569250914386) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 136351656640566) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926621122665) (lf 97860763222066) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1564815) (lf 109964249595939) (lf 115454627168276) (lf 1564815)) (node (lf 55531042054213) (lf 963870381587218472) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876165) (lf 927851480038883400) (lf 1876165) (lf 1876165)) (node (lf 1153060609606975708) (lf 1098986074036666436) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 8560036922513145774088) (lf 13221568645)) (node (lf 1941677) (lf 8264843985735028801552) (lf 909824986230259762) (lf 1941677)) (node (lf 15101141137) (lf 7600959372857044434988) (lf 15101141137) (lf 15101141137)) (node (lf 139104127590573) (lf 1004411577682149384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 3506497) (lf 828755793682972684) (lf 1187857)) (node (lf 16443187381) (lf 1008892084880736284) (lf 1044950569250865212) (lf 16443187381)) (node (lf 53332287348821) (lf 9297996781644673400884) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 12818513940) (lf 2007157) (lf 2007157))) (node (node (lf 10537361547) (lf 3309923) (lf 93462515236884) (lf 10537361547)) (node (lf 68723570860085) (lf 117658213859356) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 9298059835337991585850) (lf 778319) (lf 778319)) (node (lf 141303956283577) (lf 882810542673657912) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12953329809) (lf 123158389325864) (lf 801731997163995174) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 13422362664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 13825114190) (lf 16577781959) (lf 16577781959)) (node (lf 2105591) (lf 945866978798223434) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 8707691939896383438856) (lf 13355901063)) (node (lf 16174669997) (lf 9297933711458680799248) (lf 8707773027779420438578) (lf 16174669997)) (node (lf 102158438020455122562727954) (lf 9150512896649229615148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 122606686879756) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422740499) (lf 3424585) (lf 891813885987192844) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 6641611578635998052380) (lf 9002902928456405270596) (lf 9076653869361651925158)) (node (lf 1794139) (lf 12080283700) (lf 1794139) (lf 1794139)) (node (lf 139104664576181) (lf 1004400584578973734) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237020685) (lf 3482023) (lf 909828284765110292) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 9150666010240467468316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942181) (lf 8855337980866691924032) (lf 942181) (lf 942181)) (node (lf 8255135803) (lf 122608834625596) (lf 8255135803) (lf 8255135803))) (node (node (lf 30239321546759) (lf 1080971125167358006) (lf 8707745999584586399782) (lf 30239321546759)) (node (lf 57730333745221) (lf 117653516222504) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 136353804124246) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8658067569) (lf 120952655151192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 900799099506311300) (lf 3260715) (lf 8560181037701221892104) (lf 900799099506311300)) (node (lf 92484965266054652776169490) (lf 9298023783451228373008) (lf 7748515317645549535288) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 6863008546213539004462) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657395039200723048) (lf 6376062988) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182981059645083369476) (lf 3342675) (lf 990899676335603724) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 6863008536317934354460) (lf 8707908145663846449220) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 7084387493895012302902) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986798647) (lf 1099000915765919782) (lf 7986798647) (lf 7986798647))) (node (node (lf 221199) (lf 3539321) (lf 891820483057057812) (lf 221199)) (node (lf 11806492703664705601568) (lf 837765192095219752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1089999768121016514) (lf 1135012667535818816) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 68727329366109) (lf 891820491177246788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 57727112241161) (lf 14631329882) (lf 828755793951522858) (lf 57727112241161)) (node (lf 1663051) (lf 8264925065921484406828) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 1008923970718318676) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 17248952545) (lf 1099005860212703327) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 747672307484491784) (lf 1204363)) (node (lf 1053944579064430763) (lf 1117015865977405536) (lf 1044928579018358826) (lf 1053944579064430763)) (node (lf 13893197967) (lf 102266124582956) (lf 13893197967) (lf 13893197967)) (node (lf 62129722662957) (lf 105012487356424) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1171471) (lf 3391803) (lf 115454224007180) (lf 1171471)) (node (lf 33538661834773) (lf 9298275985030361579536) (lf 945863679390810172) (lf 33538661834773)) (node (lf 65426781003799) (lf 6863008549512073887796) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896947) (lf 12818284564) (lf 7986896947) (lf 7986896947))) (node (node (lf 10738647176) (lf 3318163) (lf 1099005860212703244) (lf 10738647176)) (node (lf 138001260109979) (lf 8855301932278463594524) (lf 9003056058540317540434) (lf 138001260109979)) (node (lf 139103053766813) (lf 1116992771199762486) (lf 139103053766813) (lf 139103053766813)) (node (lf 66528305946681) (lf 882803389875388466) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4362346525) (lf 963877532305375248) (lf 1098993765584617492) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 864793387331960872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1008916274136907848) (lf 7047274567) (lf 7047274567)) (node (lf 1056891) (lf 1004413780866187334) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 7305676339897124077576) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 810727101253877776) (lf 1062947375842558002) (lf 11142328850567594852390)) (node (lf 123159128375440) (lf 9150485875051465343020) (lf 123159128375440) (lf 123159128375440)) (node (lf 1135039063399415980) (lf 990866691188293640) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1224988445433233416) (lf 3195205) (lf 1062942977795899404) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 6420241642551826022428) (lf 127550328864828) (lf 65424633258023)) (node (lf 66526963769431) (lf 7896071253637961613364) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 122610311200788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698111123) (lf 3211625) (lf 1044928579017981972) (lf 14698111123)) (node (lf 35738221977645) (lf 136349911810076) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 123157785346106) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360888) (lf 101160975851576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 417827) (lf 11543085091) (lf 828753596807315494) (lf 417827)) (node (lf 8486466157489772093634) (lf 1080973869248479272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 131955220676686) (lf 1908841) (lf 1908841)) (node (lf 2056439) (lf 1044946177043005514) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541129293829) (lf 3162407) (lf 1044909887320457224) (lf 22541129293829)) (node (lf 12953428113) (lf 7379508356586416799760) (lf 1098976173398622258) (lf 12953428113)) (node (lf 1089990970954113218) (lf 1135001672419541036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943823) (lf 105015708942348) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 3244363) (lf 1062950674377408524) (lf 12013723795)) (node (lf 1515577) (lf 6715425576528734748700) (lf 945863679793578052) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 131953475846196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664461493) (lf 882810541465698342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280084) (lf 3195253) (lf 1044936275599491092) (lf 85837127663781805736280084)) (node (lf 516151) (lf 810742494416699432) (lf 516151) (lf 516151)) (node (lf 942187) (lf 12885590080) (lf 942187) (lf 942187)) (node (lf 16980598971) (lf 12818513980) (lf 16980598971) (lf 16980598971))) (node (node (lf 56628003266567) (lf 1135014320964337722) (lf 990883183661350950) (lf 56628003266567)) (node (lf 12101532526851584983048) (lf 138546787287080) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905372803303) (lf 131956428636256) (lf 136905372803303) (lf 136905372803303)) (node (lf 8658034785) (lf 129755190755416) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2885902347) (lf 3440943) (lf 9002956938666584981512) (lf 2885902347)) (node (lf 92487031319406406267060242) (lf 9150485859658302554128) (lf 9002893914660080746552) (lf 92487031319406406267060242)) (node (lf 64327672078421) (lf 9297996778346138517550) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194345) (lf 127550328922124) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691175955) (lf 3539285) (lf 108857557303308) (lf 3691175955)) (node (lf 16711622839) (lf 819740899725983772) (lf 1044943972181147718) (lf 16711622839)) (node (lf 1810525) (lf 105565330604086) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 122606955495466) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319067) (lf 3391869) (lf 990899676335603732) (lf 1319067)) (node (lf 17248559265) (lf 837768490630152232) (lf 17248559265) (lf 17248559265)) (node (lf 7047258181) (lf 9298167925027583557696) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792889672658419804) (lf 909834883244310596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1333122667058085896) (lf 16107724912) (lf 882798990016872490) (lf 1333122667058085896)) (node (lf 12175328513094792527882) (lf 7084360466799689891884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960491) (lf 1135026961187029076) (lf 7449960491) (lf 7449960491)) (node (lf 3162371) (lf 1099008066416705644) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p35934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc2ca92930c4607142e885c1136a20349e741c5874a414c9cb88c9250a0e242c892910b2e49e42fd83db0af20e7445e880111b6071403c83ff0826100426b801f003223c42df85950e864a4c2b585690aca364c1fa83c727aa15e41d29053272e232494283890b2e49e41ed8591252217ec1ce88bd1002236c03c840109ae007c2ca92930ad615a49cd41c5874a414c2cb927907b64e5c4649285071215e42c89291073a23044048945117a200449785fb0b7e16543a192930ad615a42b28f411e8a3cfc7a185dd03ee46fc363939d0c4617443368a011b2637a49e783f50d2e1a6434e93cb00b21bac9178025038a1d1c0f782d105260934402c75f0fa11d1e3e987ef0fda35a46f087b3034e152c9c689888e871d1c3db87428d8f0e9482985dd0b2e49e41ed939711924a141c485790b224a441ce88c1101225142fd85952526170c9ce86228bbb0e94829859724f20f6c9cb88c9250a0e242bc859125220e744608809128a22fc402893f0bf616549498f3f1e86177440b939f0b821b1a9cfc3a50b2e414c9cb88c9250a1644948927907b6165494983890af20e7445f8805127e26d445e8801125e4f3c2ed880d8d722f1a363c579074a414c9cb88c9250a0e242cb927907b60e74461880d12c622fc402893f0b2a4a4c363848f22b5205e2c892910b2a4e7494945dd8af217642ee86230b3a166c38b87770ede1ecc4c488171242150c5e78bb7086a2f329cbc02d277523269cb856b0ace23241c3928108361032946c7eb0f2523269dd859525264e5c1d2905307b64a3445e8801119215ac2b393b6a51b15e42b58567073e122423b928d081d4e5e1d290530af2165c93c83db27524ebc4608809128a436404591fb2762165494985fd272d15863bb862a874b4f0c2b083a524f14e669b588bc8ac3158486c53978af24e7a2b0c59525264e5c2b0855f27864eb42c8929100624f149d05397a75e4f0c03c85790b2e49e41c293ad275222f44608801101224bc9cb8827250a022c8fd90d9037a17f4018822d012e158c05b859f27320fa494053a9870a4ea41ce53978bf64f0c2cb9279070a01e400c8595252615e446d83ff08264f5c94083cd272e49ac3bc862b045e43629ebc56b0aca0fa41e153d588ca12542cb9279070a4a1c23b845501aa456a9cbc38500f2007c2bc856b0ad2250c4a288011012236c46084010732135c23b9396874b0fbc1d253d38ac64f464a18979125d4f3e1c485fb0ac54f2e34d869d250e039c91753c78bf6189a9e1d3c30b2a4a4c2bc85970b2200d493c9291070a4f1c1138231019243648fd926b00ee00c42fe877907924f029e3d3c30b2e49e42ca929327964f1c1c2939322b54f1e4608809128a4f1a9e6c5fd045a189a9e3c59125224a4c93593c70ef218a29e5c56b006a19ac064826f173606cc09053c9835204829e3d26b0ad600d401285912522159c11591fb0446071c14382b8a7874f0c2cb93a924f14f0e86c859724f21644948804f25020f342cf8387007615e41ce88bd100223241da841327864f16117926aa78716449488595252615ac2b393a10bf6103494253a18af216449d09290a7830e7431593bf91824ef64b48944a777165c93c53b98ef21b3a9d1c0c9088121ce9d18872a75b0f249d653b7881a104c20d92810b3e01041da528da51a138494353b5901a258c36753b38e16045c16c53b1845a4ebe2c89290a75b4e9c00c801307b6414c9d5c0c900ed4ea601890d8a74f163494753a591b64e8e4bc88bca7330064009858d251e165c93c93a307b64e629d1c591252217f42cb9279070a165494993a1873a23044048945273f18ac9cec77924d54e6e34d9396a73301dc829539788ca4a1a1d2c02100260e929cac019002601da9c9c5850066123c1d0539188f6035407c538f8e16045c258538d931624829c5c38b0d36035422b4843929a210a9c4c8db12f22092397c72f0e6a1f429c3c15701394e163958895131625aa9c1c75d09f14e062c681c8a6fb0e449be462d80aa07c2314c62d0aaa18a29bfc5fb0c554df6309808b08194dee8ba82b722a54dd63b38324800f001c0029374a6f312ac38653778a7e199c213479d871a0e923cdc79b0f6a1e729bac69d04f54dce08582f702394d96115936490cf16342ca92f8902b205443348d1923e23429a6d34d10e54dc63d9867713124dbe4c5894ea6db25e446d536b900223229b4c8c912f224f29b3c97910e54d9600380030bfa08329b1c10d033123d640688f4a6c3167c1da535f900a24fa363c5db0aba1b1a9aec6850be1222e406888a91972014465535b8b1a072a9acc38d074d4d5e1f385f0a6ab0e341d45353902221e29a8c62b269f236c9a6c97912854d2e11b90faa69308dc87653478fae19da430c97b10c14d161c685930751238e34885f09023204447153438fba1c9a42fc97910bd4d06444933f92d221d299ec5a10bb54cee0629339924e34164ab88348c83044408a80248c7f19042b3863e8227044c08780249737042408380249523028c06146eb80b207c21bbc35b06ed1b9637585690dc92a3e54782ef05c20bb45cd4a8f951e34141718bb2951f0b941788b8e951b2a4454784bf15194cde0d492bb8216049283ac3cd07b60f5c83a49f787264aec4f989f7089627d299ac46b08fa4662999c385090a0e6a998c1a706e9) (ReplayFast.packedGroup 6 0xda412844278a7e109a27ac53b09e90e8e1c683a288230e44208440b8722102a204c39108110b5e1b382d685b70d9c16d42dd86ce0b7222fc39308bd0cae1b2832a864b0d94192432386ca0c8a233c39308cd11861c98460878b0e3c1e244b58a7a12d2259c53d096512c629e84b085ab0d9c16a42d986ce0b621e3c38f078d0f0e1c783c2877f0e3c1df43c1871e0f02206c3910819103e1c8840e88cb0e4c23244ad8a7a12b2257c53d095d154629c855089fb14ec27e44f98a7613e227bc53b09ed13ee29d84fa815f0e3c057547385fe51caa16c39328594e3e29e938ea7670d9c9d9549d81a609ec9ec80f8a9371bac0f885b107e94ebe2dd93ae90af215c0be512ba25644c48f1848523b15266019839ea92f03e4a4ad3e5073d524e2c485ef0ade1b8a435c97110d5241e4958906912f25c444b549184220c8aa47c13902c552360aa901aa91707ac0f694898022521e2b281cca90b1b34a41c39f290323144b2544381a6512a894d129288551fe1238083044151f64228964a8f706d409246338c5e18cc2bb5479809a01641fa40af80b216ec1e340ab815e02ac012439f870a0e7aa3bc0170ad6072aa3ac571003a07baa39c3670e02042c16c54718a621f9c2a351d3a3a611b4243848322f5474e8e9847b08ee45f28e9d197091e4b7a231c39308c544ae8e991d5091e44aa8e9c4870906449a894d4712252123c8e9547188f611dc8935445821a5112a37c035285e15940e5546d8b624d6c00881f0a8d711ec97052e3891e11ec97154698fbe14d4a32844b121e24444c589811242240c431816f0949519e2c385f290a722ec429546582661d5c22584dca8c71d7c192454b8a62152a5f0c4c509762f821d3c037074d518632c86570aed517e1b3810b05a951760d0850f0a621f7c431945b8e465166492896f92e225baa2ac5310342143c2a3502da0be40640aa902ea02f515480b815902b6400280bd02d02aa405aa2bc5b10bdd5156812900b02ae4172a29c591046e072a499c597126551468c292ef08de4b9aa27d1ad25ea11e498e544d8f6e1efc3c9544b870a00cc07b93e5073d118e35a8462984b30945908b11065e2b4aa24c13702c5511e3f586350f29511629e8707077a12caa21d13123ba11e48ec54419da23f5423c8f9aa87f06d4090446381ce118aa13c50f1bc144b61fa841b078d3096a138c3106623092857d12d215e05548e5543d8ae200740f8543b8a7206d43f68550864f0d941935439836a154243dc8ad10f550de0c3819502390ea601c83a8a86b06a40c48166a86750aca17543182820ca2a17c04d03e150b629d853d08bd50ae2dc85b50fa150a6108832484f706fc13d542786720d1469854258ebe0c9a6a1cd69167e0cc46a148018fd620021c0c7ef0701508e1c98462a843167c02085db1283019c410c941123e2082a0fc10b05b550762d881eca8370d8c0d98380a6df028c1af864b0fc626d433b887da6de21f22d2c0a304850afe2d2869f057e158c0f2881512710ca61b28328a8330d943af8328a82f184c0458222a82b148422354138faa1afc3c05405a80a502aa08c57f0bb5503e0de807b0411503633286610aed0e6e1c2839aa81706f403d820ea8130fd421083c6a5ff29e4592809318694b4697f92eb07aa4b429f8c22d27e14bfe1ed83cf25fd501e1ed857f073d50169b38824a8071efc3da8744a8031f5c3c053ff821a12c29fec3650d4e1aac19553fb80624fca9fcc17f0312047a9fbc3650d4e1aac19253f5837a020410753f38b060e829f8c5830bfa0e140de807b0062083c43983a0918b247c46253ef82fe062409253ed8b2e4fae01c81cca7d316543714845923e21129f3c38502ae4e4c36393e5918e211e4568846926700e40e5476b8ada15bc3b546eb8b761baa43ac0ef02bd218e2628546906b0d8c3fd81b907011bd63f78798825306943f185310c960d84051830b1242249c4c5895710aa21f44c4883512aa4f8c12180c1018619d433b82050b4200fc03d80290bfa15ec107887910ea247c4b4880f1266218c007856303ca03fc37a817d0f6604a43a48328a7c7192c1b080a304814f864bf898112a14f7e3ed8374a7bb14c43f18548841706f434e830d04f24d0410553db8b021de431553d9910e20f29ead2930fd21f429e8c38f0a7e14f41e347338e661cec3e853cf890e03da9e5c0810419221e4bc8886a78b312c3108de2824f15dc36986388247048c0c08126a787039c23342c386be0b0a9ddc02d073a018c9dbc2d1117d23261ad88c8a76300b41ce53af80b209340f753ad858e1baa145c02502260a2c16c53a9915e4e9e4c5887ca743248c9cfc98110994e760868124a7371bc440d53978fc614c432484190cee4e369b788e6a5271d6c3ac8576a45f183c20487610aed3d161b183809e87162439c85ee9e8305dc0604f3f8c9619da4dac64b03a6090a4a2c531034e23242a4893f916e24a6495892891b70d7c17388c9834e0de240dc35f03a6192c12181790589205e08581b305f60492406c75702660c5a404c3650ece200632b87d082db1ad4073829082d705ac0bf816c8e8f158c9e8862a8d8f0a8c24780d301f117762d38047076d0e960d8812485a325ec40d41c5a74e205c1d29053272e232494283890b224a442cb92790bf60f6c2bc839d117a20044608809128a)) (q (ReplayFast.packedGroup 6 0x1924052941eaa9316342f9554784225062a89c12d2a25551609a81370049544e19e9512aa8704ec0b454078ba601843399407018955064a78674aa7f174c03094acaa7b0eac2df805b07e954ee1d58418aa53192c0518921124e4e9c682895527c654a406055398f6e1efc3cc5537813654d63159533905a252aa98c7030fa154be32a8416aa5b1d8c19386af8d5e1f42a95c655048154a61168674aa4f22dc494854a9023204442a55258062026aa91c767065154863ae851b0f31539e1a494e6aa3f235c1f04653867a194aa8ec0a30181546e3e38250aa3314443ec8548aa2f249c4aa8d0512424e9c051864b2a2b3cfc2d281f7018553fe1a494feaa271d4418c460b8c16087aa88c59326b14d8e29e9362aa1f1f6c1bb87832a1b2534458550b920a129aa84c1a728c95306a608674aa0f4ce42a55505a74e20baa81c2150c2954060538418a9ff067c2889464a7431da427e412b8256057a9cdc1a1012652849d0892702ee341406046f78df2040c25346538ea204b41ae85110fb206842988921124622749cf894d06320c5c0af81610f061e049cd807b0bfa1a74069862712864d9c443885b041a09ec37b8653125d53f608582d8a99b1924a6654fb86ee535c06054f9a73e215aa7bc78329eb214c4c354ab82c252ac06054f380c24f7aa78c13309bd53be0c18191023d53b602681eea9d716c40f754e9a9ae0ddaa73c7db06ed53962c881c8a9c704ec27d54e180c2030aa6fc5bb07895376097850b0e9e137a9d0c1a1274119e63e384b28ce719e43d18672a9b7067ca6cc7e506ed535e41b88b6a9ab1f9c1bb54d3806a07329d0d4a127420582a32c7e728c9534609194cf82160c22a66c0a5082d532e4aa8676a9930eb420c54c79172256aa62c7ff1179530e01a9450a98352d42a554bf875a0f82a5ed42900ed52ee097874f08961372a5cc6490ced52de2a494b592522562a59c655048552c62d8942ea95f21c44ad54ad8186501c33b54ab9a0a213aa54c8f51185529e3a784dca94b06440925491929a248aa42d4a128d34ce4061546586ee22dc4948548a8bb231442a54518b1a0732a14c049009606627a0cf4102c14cee99d94a0a84305f449a541f818219d4a03c83912b54fce2c29484a7cf0eec25953df814a030a9e7c035038d4f2e0199484a783229449653bb840a0c629d8c0e70d6a0a4a9cdc7810b021e0a094c365025144b61c8912c85170d9c14541278b1e049a9c3c38527814d863779468a6670d9ca0f42bf83760afa998c3d52841082e150820aa45f0e149dd499585d64e6a4c9c4c528b926468e99450931f00ac9e748638fbe218a4c6c02f270d15862c08560928b0d6c4a2498b86ca52424c4c53328c92606016940690031d6c40045a586c216924bfc369285125ee1ad93de92f30e149f94971870a4ec24b4c03327cd258e30193ca92af0e1c9b048db8fce236a495c391245d1b1e01986c684ef06fc13b437986b60de2120c3610481083e0de820e841b06f4106491f83462a422a4c5310a910ec61c383b0876f0e1c1db42c586be0b120f2c1bb03c9078e0dd81e284870d8412143ff87120ffa160c35f058108fe1b0823e841306f4104427f837e09fa13ec1bf04f909e60df8278922f0d6c998437586b60dd21b9c35b06e50dc61ad8370873b0e141ce48bb80664cca1ccc38507310e861c283a088ab0e2c22a43b3870e0eca1dac38707690ee61c383b888a30e2c22844538716114a26fc53309bd105e29b841689b714cc26d48b9917622e2452c8bb1149221645d888490e322ec4384839917620e20bec92b02f92146495885091db24ac47648d99256245a41bc92b106d22b649588d8801f22b400748ab915a22aa416c8ad1059208e4568822911f22b4447480f923e203a415c91f105516a64ab85a892ab255c4aa48eb92ae23aa440c957110121b64ab886c91f725c447d489392e2224a482c9711209235e4b888d681bb260406e494d930225fa488c9811221227e4c0889e925f262c49748139316204a487c98b121d24064c5890091cf262c473489d9316227244ac98b112904164a68104927725344b1491d929a2472486c94d121922a64a688a8923725a448d48df92d2237a413c969104d242e4bd890a90b725e442d47ff92f21ffa478c97911e11ece4c887b2927326543d94937931a1eca49ac9930f6524c64c787b2925f26243d945a9927616a22b1c9350ac52176498856290b724bc2b148599272158a42ac9370ac505f642e817c9093216c0be483b90b205f2409c85502f90416424810481bb20ec06e400f9026003a407c80f001d202e405800e900f201c00748039006003a3ffc7ff001d21360d085310a92248c4c0884d025a057c4bf87510f0224844c5889d05460c5e1ae831686330d7418c44dd8a661372250c5350941129629a84a4894714d425144a78a6a129a20cc53708310ff61c483fc88030e2420043fb87120fea22bc38b08ad151e29885468a8714c42a145458a62151299ac485266951c60d39470a8c70d94a3143a7871a0e9a9c1c53b27050e061b18380a87314e4a1c43a9871a0ea29ffc53d27fd50961b29424a9470c04a0d53ad8b764eb2a50c1a527b9527e3f388c8a7eb180c9fa53c38d6a4f0a9c9c38527254f5e02793d6901b0d7440645dd870e17729bac36526e9219e2cb886684a3) (q (ReplayFast.packedGroup 6 0x597e45c8976911f09f44478858914f221c4534af795ee074c55455fd8fc20de2613c349184d57862b385730dc133e657e8cff066233e2ab9c33d1a553b7e3ff883c9ce355cc4b14e4fabc2597c76f96612bce399c72782971ce2035424780331cc24ee4afe89649dbf59747438e831dbe397cb31c2b12bc13b7e0c2818d1cc2058c11b82df0d6e0d943de87cb06c63b7c73e873f0e3a309276fc36906c63b7ab30d65f0b0a399ab2fce872cbb0d941b386ab056a0a3ab2dc5fd0c4d59662b785690be5595e1d093bf0c4d4ee623d869b2771595613185f0aca700fc03356519f92035407b5641879a0e72b1bc07d07fd3efe2fe85fb1e1658dc7df4e1f9c3e00b4b204e1f9c5e00c470f564fac0a21e44159606ac9b1aa4a11564b861a3c02b24c6a90aed590e9db839e9efb01ec03e8f012c6e3df272ad6431ca9591e24a9422ac8b234442a5643abba57aab1ac02d2c6921ce439839cac8300a4733563f8022072a08ec2b7023958f61ed89709a3f0b9c68f563b89c2117aa21c48f28850fc61b3836307e158e603d8096ac6b58d41ce563786ca0da4112c61301160892b1ac8c71046019ab19c5fd10b558c638d8d92ac5f180c1ff562d8ada1032b15c4d9167158a6b11947d131d588e2be82a32c45589e47a88ceac4b232c40156238d3a5842b10c82b0135587e20d937cac3b167c1d8561b87ae0e72b0cc04f0789585e04086030801585603e809aac270cc41a48d46ac231c6c24386ccac1f0fb41d1560d8d521b82b04c58b0745579e1b283671de7039c35a82949de3182431c4edf8d0e09a2305c4e10a5508ce119860a9dbb253c33b4ed9910a24e276ac59503953b4e10f821d1d1b159c00981ca9cab582472a8edd1da63b5476c8185031a0d9c1b18e8d02c605545618ac505ce2a82769c22f04523b4a76ad6092bce0adc1588edd1de63b547468e551de224cc76f4ef182aa1a7406995e7052e0e1424786c7107a210c44388c304fa4fec1868ed39de23b4c305c36506d2182ab05c0f728fa1b32b04ce8d1caa579c0e087c506ca1ef40c2818d28a608c47788edd02c63b4c0aa960b2c123b6415b82b11de61e5476a8779061a2c4ab05cedd1de2579c3e283650f7a0d8c582830d1daa0ad477987950ef22c8ab04cedd2bce1f141b287bd2c160b9c554830d06663b54b048abcac173b74af387c506ca1ef41b38af7061a0ccc76a8b032c130ad43ca4cb7866232dab03c07b0135581618685fd2815580e5718ae106662bd2b00c71b19c157fe1ea859f2be701041db55ed879a167ca0855e98d46036c22a55e7abd2578476a93ed1dbe579c7798e8d2be600cc24795ed0d3a09ec44695fd908a03daaf6d5e105463b521f8d5ed06110e9e1f883a6abf7164cafcc03726a957de34e86ccabeb032413355f386ca0d9c06680d3051a3b52af8c69104d10e9e2c583a6abdf1a4413655e7abd2579aaf5c193030a047aaf3d5eb0f7a1f2c39e8193030a1634af355ebabd60d9c1b18ce106123b6417482eb170157b63de87cb0e7957aeaf08ed52bd23bcc1518e8cabd3064c0c285952bcf073401a811eabcb00d4af1c595039957861b28367051e0a342b495df802a0732aeec36706d2576e02681eaabb3192c33a55d7868625eaaeac35d0ea224baae9d5d319720ccc65655d3866e0d0c69355d18666040c37c827305c20b0c4bd8895115d53ee0d194faab9f22e449c46af8d661abaae6c1b5021a15443db84b2ab971bbc2608722ab931ffc41e80f6aa5f029ca9755c7821a047aae2c177018552460a2876909f104de3ec949080e31fccae0406d826e04d4038806d0049535ea6b8378ab8704b43a88316ab8306bc2a855bf8fce56f2aa7c1a52a9d56f60d2854aab771be408182c49143225c45055b98a222f7aa7bc33d29ed56de3248674ab6b1bc416253c5a78a377aad9d5b3252a1c7c99755b38e361c8494c4c6782b2056c8504acf959e319c2828ad4959f140c2888aceab63173c5f754b98ba252e2ad7c6ef0e4d56b609a8162ab5703940708198ab530fbcab555a787e617d2ad2c74f0a0e5002ad1c36502720662a85c1030df2542c459558f8206563a44fc89f116156869d48240a9ab069ca6a54f18eae53c2acfc13928495506097850910e917de49795408beb17d42b285f6aa2b192c051884b109e4e9c68289552a293d060ce883710a23d02a8cd5192b3b4ce4060554b8fc60694aa5559b82061be40be889b058556660d095188f071d3c3c14129aa2e04a2ac3d58702bd23ae4758926ab2f09cc4065595822e12caac9c10d096552462a394910f0156461c9839109ed563e37c82c2a83f1f5c0ce86210126507aac6d50b11d1562e09f8198ab1353d40b0558790a2228aa7bc12d0ea253dc0b054f9a9f2057a426c5111099561608693e6ab070c6426f88d91145560609784dc9023106420b859f10221002abfc3ab07c155f64228878aaf721ac100557982620c5aabbc0972aeb20b44635573901e21e2095c0eb025555c69af88beaadf1d9c10c8328aa5b0d94a96556da58645b424792a0aad700dc3ce5569a73e0582ab3c10b024155962b385730dcd558e2ca81c8aac3071c0e480132abf159c110555d920a2492aadc5890dcd55660d48168aaaf24444915555a9ae527aaa9c2fb106955461bb816110a222daaa7c0a5018155362ca86e6aa97) (ReplayFast.packedGroup 6 0x188ab7cc55301aa512ab7bc59f0b425be4b7b8fd0adf316fc2438feaadef167c2d085bf2d7a3e8c23796b189b25ac2b7acf25015e3b5ab79c195030e04827d1c53d0a7e3b9c0578fa2ade3165415a94d29c6f50bc7724e278a7a14fc71b80af1c4d580635b859f0b421eec3e485bf0e7a58047d34edb8a7a14fc79e80af1db55b761938222ad6314f429f96b0ad234dacb484eb18a7a14fcb554e939d625b9474956d79d6a5adc74b56af87a20f347c4533b834a4ceab19c1bd0af658caab8c29106553fae26c8e529d7f036c351888e89b31364b578ebe9fb708a40ad809a9d7f13642088ecd1d7e5b94749857b2dae3aa40188feb2ae20e7275fc4111d9a1364b728e931d7e3f6cb6b8ea89fb717f4116857b00623fac7ed9386aae317f4116807b00625b72a08d571282138263618e089fd73fac1e68eacaddf036c13e56ed874255d404d56dd8a7214ecb6e4fc39f8622fab6ec8c7118220b49de809b0c560524b6e56eb8b4200fc0fb81e2adbf032421f56db834e1f9c1bc893f28e15b46aba839cad87165cb5dc0392db1113e3ff844f10b51366b5d84d89fd714f429f83c907b60f040278e2489b3061c0c784d91d7e05947f5562b83ee019a7f5ced108221eec29c87c91d761cf438d847f1fd6380c2828b48aa6f2cbc2828db0aa0f02e405d9420a7a302940d293b5aa0e030a7fcc53d0a7e16842cf8ee3015e3dea7f5c53b1bf93e9e29e853f1dd602bc7d34fd18a7a14fc77b80af1f692d1629c853b0a12143c6ec44d9ad7a061c0c7853b1d7e3ac40b28eb509b23f445a284691d753f467e88ebe9fb71df47514fd182b63a8a7e1d35f0bad3e46b03957512f13da64b789309e5b011c2d383b49d8b201c46f968092d3516439548c9a74a25e2208cec511923e442088feb1e5a3f442388969006603547b44f2d88223fac4b488c91f2214f429d839327863cb476280330916034c7b4c979118e211c07981591ed13a062b382229bff013c9e844119d0214ec29c85250a4625a44648f910b0610447e185fb0c2e01f401896c32a6d23264b486170f861eec29c853b119237fc3ca85229bff3f6c7e888c91ff225a430b84111f861f0c3dd853b1fd61e4c23984d90eee37fa7edc1950a7a061c29d8461285a00542b493591f5b0fbc08f48c9ada23f6c4648195030e125c7d6811f26ab14f429f962a9fe74ed446149699d023fcc2088fc30a7625a4b6d8feb26aa3e44b5e8fd109b211c46e3562b809e0f941e05355adb6163c2088fc31fd614f40c3818f0a764d5400a8ec502ca11840ab962b1fa15b6e3c896da92d325a47f596bb8a72061c0c7853b2d7525a67fc84111f8601f4b7589691d8a055c04d882910865b7ab75c02f1d8925a67fc82271d8a25a44998f9092d312340ab896927263cb446396d3108e3f4406a80f2adbf00bc0ab848d01f60aac7b444118a7a14ecb6f8fd10a7e5bac208801f08c159d6b3a88c6add75b7c7e8857328595b7eb6f8e80add3159c0e656e785f63d12b6fd6df1d8954de3b68ff3029254dab72c53b0a7e022c3098410adc71aac14956dfadbe5abc7f956dfadbe5b84b6b8f90adc300bc06a838b08f255ec9fd56df82ae3fac0a485390a761492b6ec76d0a4d5b6e29c853b0a455b661f19358adaf14ec29f840b0812004c2b39354ada714f429d96b6ad9f03dcad0d47d0d9d54ae053952a91935b3c46496d32b423e42b69c195030e56a409256cf8a7a3712ad0d6d31d8955ee9f280f2991f1334485c90b117d2326b6b957b05be1a2c29e853f1b7214e46e98ff304c6099412e8c471d023584647822d0fce232405386552b4155ee29c853d1ba65b5429d853d1ba25b640d2853f0a7210fc1e48187031e016c1f783e91fb63b145e48f911f5a22ec24288bd11864dac48685dd09a21f7cabd89252d9d55ee16f957aadb314f454156d78a7214fc22185390a7e10f403a96d5832a061c08f56d3891e11e47fc96d1ad7a3f42b67c54909fe14140b48b36ad9b209c40e56cb8fca19240d196c9a9960de2b63c7e329425b16a5a8676ad8708bc7b456c18fca0dcaa65d4cb11695afe0d387e70e9e140c1a195d72a1b54343c056bd8d5250b2b5dc1630a49599e34e80d3073e22f446388c3110e211cb3356b98b2208dc0e456b787264f0ab5ac59129a55ace01a9452ad6339b40578e56ad5f14ec29f96ad8c121022b55c04f078114863f685212b815aa63b4814506515a9e2a9839eacaf17ec2c19656901b0cb4151880ca9bf0164a6f48638a62143435e886328b21c9ab52c7f10e8920163f58804ad47034c34e82a301ee4f669ec827cad4355c42ec45db87ae15fc39081f50bb558462be9610ad3f2594367569d8616088ab4dc04703c55a662d8967cad2f09f49a0967ead2b16bc1e15693908620a2b48c00b076d4e46155815527215a3e3ae84f4ad1b1c6c2eb568b8c26103ab44c07d012d5a1e291813b0a595a160d48162ad07167c1ea804107695a0603e85fb07fd4ee615593b902aa25944229390acff17f4116940aacfb0b1c0f8567b8ebe1e52b3cc59f07aa176ab3bc2c7052123de47b9675908e03dab39c10d095d59c61e5839cacdf1efc3db966d8dbe1e52b35c5670aca106c1e1801908194d4603e85fb26a20ffab34c21702820c8ab33c93b04fa1b1c19e86ceaaa3067caa8566581a603c2b30c00d04f9)))) (q (q (ReplayFast.packedGroup 6 0x4442325187a2fa461c1e691a290070b44401496d929a25b2bb9c7e30a95150e3f18542aee3146c27d52d1912e0b1260ccac30692306283ad2d120e95dbe9b3940aaedb1dbc49743b98b4e0ee2bb5c145027a1192bb4c11705b55d9e9b39716aecb131c35e872caec7422c97b83cf26095a6e2d3969aa70b4e14add5761912a0b124bdc19f069225eabafc91111615626ad584648f0704bcac48782aebb5d748419079079641c2baed75d25aa0f4c976575d879e0f64980575b87b24a9ab36c7c10f7259b2bacc449092521363ec884caeaf0c1c2fa57559b9618846e757538fbe5cc2195c14506555d4602c81ee86eb0dd4ba7d65f0e55382635f8e08ae9b1bc44315075a10241d4835507ba0f642341e69072ae974604b8191b0ae93042c1d2486590ca23442ee5739834e5ce2ba3c8972b75547ea8f88e891ab240446a5745891e5a8aba1d32923460a8c92d5741834e5cc2b9fc3ad094d5cf69b38962ae770f541ed92d4922f51c449f8916ae731f9ca938916ae6f1c749955735980a317c35f8c5cae6756ac2335731899225a64b4854a813b1bc43954099813a000c04c53b7805a4edab4ac3eb009e5a529dbc065276e25c2b97d4590a953da67b4872a96e325bc4a94b6396ca2dc41998b629dbf3b7c07c572d8d8a1b0c63641ab8356058ab75c2392dd55cae02783c2ae531a74069827cae4f038c14856a1ad420e72b92cbb506a22aaab91c0f92e43003404d571f81a63ec2b8ecb7115420d245b257058032088275fc38b1d7d593e117964eab3714d4acd428b8aea0a2a9c3c583270d5ac60d197049fb701ec7ed567180665ac2b0dc0312c355776018967090c71f5443153b98b024ee29b0c4bf26c1213619b884ca8675774a19571389065c4aac5c1a52b153eb62bf8fac900b0d9440245db8b42176a9c8c02f27215c6e01883a0a6ff160c9bf560584565812a8ec1a32a3951960d29464a9771424a5d49b586c226d2b8bc22d2e2d570e19e95c2a9cf067ca735719836a4e729fdc38527f526061c2898092c706f44b149178fce245aa51c03526b53bbe3f794a29caf395c777563d8afe58f2b8bc07b0bfa0832b8ac3d9090a0e7ab89c58507b20e7ab88c4e1081d56563859594ae1f16ac2d687d090c71314431570d8de20b0ab85c2112d5123ae2a488eb08315c2602b83c0ae0f16cc1e1405380a60662b82c37127521692b81c489091e46a2b80c5a103c55bfe35782929fa312fc7e856f9865a0cc457856f78cbe15daac5c0a32b3a52824a2c7e7128954460528649083150de0dc87fb0aa150b604484e9081d4f2e3f4873ca78714ecac55355835a3d127fcc6492d8d3b9e2378487090a3b9c7cd4fd18fbe56ba7d8c69d04f53eb61e694989f4f23c422a4f9f85660a4277bc5390a7e5b7a713ce272da93bae17d812097af2f5c25f8bd89dcf5af47c24ee58d561b8a771d3e501f13b6e2ca8ed7856e0722758c5951d61395e7758195030e16fc77b8ed71dc6395c772811e9daf16fc76b8e5789b2395a76bc5bf1f3e15fc77b828307a214f476d839f118624ec76b8ee71f47125c6cd4ed78a7a14ec76b4f9f80663faa783c001073d3bde72b8f071dc615fc14185bf0a7a14ec26c802f2c363b6c461893b1f3e3b9c76bc39327865af476b96231ded3e7e24b8dc49e0f06540c38fac9dcb00dc76d828307a21eec3e485bf2a221cf46d18ef70e363baa76dc3a91db63b9429e853b1e0e3e8c24794411f3e3bda7d1c53d0a763b8c7c28f9f88c250b400a801b0ade15a47fc81cc9e0f065429e87c90a763e7c7718f071f093e7e0ca853d0f9214ec24794411dee3c1e1c993c3285a50dc16c856f285d3b9676d83a92d7a3e14b5e84851f993b6e1d4847908de3e22758c2b703990a0eb6a82831c4f06540c396f302410a0e1418dff87d23ac2141cfd10506159401a94d3039637fc76d85bf1fd60a0c2b294d305624d54069869d052e00d40e58f571f4e588c4ae8961110e4ef413e8e27061a3c1a6ffc2970b7e3fac7e8857d05be1c7415c96d31f460e2c34d847b0d9a25744b093bd1eae37fc713c2272dca08d47cf8fb10bf64f6a6ffc5531e0e58cca298fb085071eec3e485bf1bfe3b940268e2726aa5b4c9e58fa31db63fac01a942f29da08e4b788fd10e7e0aa438e869b19c20a0c14296f70afa11ec3668f7b12ba0e342cb893326ce00942bb822700f2084c2fc820d1e0d5bde34d80d50afe00cc23c960aadeb035423780f6ad6311e41d04e279bfe3b9402681950f9209c471382d903e15a7644381bf10b609f42fc969c9c4f37fc772942f1c4e5bcc7e882a304e25ac2b79c2b72bc95ac617b94731f4e5794670871b1fa15806242944a9c4f16fc7f545538b7e16642d0859f2d62389c6ff85531fd54f2e6ff93ca8aa716842cf96b11c4e154c14b859929a657942b48fd105520a8c76d960126a95ac602d96d4ac033b949f5c2c70522006cb3e53558a7a14fcb7a45538b3e16842a98fa69ff30bdc0f843a98b2e0ea271bc2b727d9154e2cf85a10b7e5bdc9f58fd11c6e3fe42a98fea9c6f167c2d093eb1fa25804b798599032a061c08f82f726aa38da9e5cee5009a59f22a9c71b0aa615741eb93caa7d7167c2d093eb2d7a3e8a9f5d6f92d62164c9f556fd85a220fab7cc2b72de55ac67fc83d72dee167c2d085bf2df25ac2b7dc8c1277a) (ReplayFast.packedGroup 6 0x61dec3b8aae9a83359c6a08331167961de5d08331175161d63068408b05f30acc178ac8af435e849c75873861a5a8ac38c119033161be1dd9594b0db1f9c5d94d739322474c242846b233d35c66b98b190a0a35c22dac04d0b69246e48d88c0b0d702242778146836f03240db50f388f643cac34cd5f068a2cd2c33d31f08f246c2a41c5850066123ca4186d0836f1a0c0db4b9585d22e526fcc4c7098237e2c32c4c709822d0a681cd031a470b9c1798d22b0c705142925861968e2cac2638b52a96f0cc469f46758fc652dc33a57a382aa593a0dbc1b72f46048a0dbc237036d531e5d38bc105d22e4298ed31d304547969fc81aa836f531cbd181b728ee4792c2fc5ab30bb16342f8585b9852251461e5003a03207d4801585996ca2dbc1748b60acdb2f445d482e917254796b368268a073479484581f5207147960fc81f323c95ea62c697a8af471f043dc97a2af5f16cc2108668985f5ebc61757dbafbe5f6ac2bcbaf156e0d145b658558cce10f2c29cba716ce0d1455654d9a63a5362681cd7d05d6340a5cccbaf17320ba45f35821834e068455556f7a01e0f3480c562f87b60f3c9834e078baa174c70354c78b225bda98ed4c730410206040962e985b11bc240931c984330b45658331184106de0db8380a2b345548b1847722b1614617982eb1819613e06a8479289516d62da81eeb09b00b49f95277a4ee123c23c928aa4ef49fc23d9276a09b1a6c34e904ca0576134813902b08ee40cac26d84d091e11e483f584da0e611ec834584b8016512ac24c6db0be5611e2d598458b0e17c2c21c4bb1b4d61061798d4eb07f2f045dc84c5177960f62ea85d31bc95e5e6838d892f2e3212c1dc57b0b064baac1cc033091e4fca073c6b501cd54d62fe822d00f654d404b4c2f985e2c72c1ad835162a30a419c8d26a9b71f043dc8798a9971f94a6594da985f34b419c8c2eb06f14146e35835b06a0d141988c1cb06b2b1c1978b06b067131459a5831833e5fd2c17c331068a307ac01c7e130060de2c16c3391a5160ae3e787cd305356ac2305827aee6173cb6258258b9e19da8ccd19908ee45fac11c7e506f160863f286748a87150ca5ad4b50ce5607ea93949eb03b0f3c88054c18fc65302c0dc1a70fce152c49f94d4af5f5ebc586832f15a1606636d873eb02f1b6c3a057af868a0cc46115463a8c65ebca1258158dde1282c09c38f071a0fd26a4cd4906660d245864d499a920cc45aa57fb8cca59b436b97faacdb1f043dc87952cda1b5ca0653c1ab324f04a895811b0220ccc1a48b10b0232d6c1988d4cafdb1f1cbf6572786525c9c192572f8fbe12fcb978fd0b01f29ac53b580d8f72154428d970cb01703bc1575809831206440468b9aae1b183420e8408862f5c340ba8316826f1af4262850d026d601e19b8d28b007597c3944a5d94ee0d3c52e41e5808e0792535d80314560cf45355805866a0cdc5914c99814a028c64c580386660d2451458018d7e1f540d182ef2bae56beb2f95aeafff181431c57fd834e152a65ac32519695fee30297f98c6e15da4b4c7df0dde12fc4b440e781ce1192bfbc51b0f255f0e14097c3064d5fd637882e906e90ee602383b8afe70694ba957418fc25d02bf8d7f106860d2451357f1947a0d0453357ef879e4c0abf6c4212b255fae87f83d522215bbe34e96eeaf231f043e39790afd34a0494783cd24f15f9e19a8d26afcb2c74696833d1afd5f8e1998b089a5f0ccc5834b1f8b660f1a579caf3198634bc19a8b1e9af71f7c3f08d7a86eb1f841ba57e1805200ac85057dfafbe0f5c1ee9058afbf4a941ec905eafbb0d3c6c257dba57e4a841ed905aafb314142878d9cafaf16cc1df57d18aca5f42beac29f2461360e6c18b1f067a34ba915d27322a60a8c91557d38dae511a6b7c32d06820d0c5894d539aa635bc26084bb1aa15026a0485b307e95f462b38668af9f0d041a18b5aaf9b0d041968b1095e75f34579833119695f361a0832d161d5f2e306840caf93004400980b4af8f09ccac74d6f9ab212e46ba4d539af2354c2638d6eaf8b0a04a1297c383120b62bd0c1172f420b72be0c3db20295efe35f86bd15d55ef6097817caf77140c66d57b98c42338aaa0c3412a815ede0e995baaf6b23b445b57b38b5617c2142c2f705095ec62b785730cd1229e4538356af5f050411054f58a2653d275fc1bf1d7d18ee302863aaf5b1f043dc8794af5757543a8833d12fa1e0249bc911126d5ea62d585eeadef181431e46638cc65bdabd3c7d50d7a1c9abd2d19d08d6460a562c34f15895e8e15b8794822b12c4256811507855e861c986b50aed5636174809c874b042c17f83a4850b0a14a7e4c638eae04cc26e47a18f4231a425e8c628f4313242608c608e5b0294ac647298e5a1e84394579f8dde1caa082c10510155e7635e8780af37068451557998d861afc5ef579783a644a2bcac50d18a15dd6259977509595e4e6da8da50d86334abc8c4fd031212d2bc7c0a72b1b040cac6578d8e9e04bca7ac78129ea057abc5c6c519c15e2635f86bd170d56361d686f92b195e1e1a48ad0af0b165c2ca92faa9c7147ca715783906e228abc0c7df0a955dfe00f801b01695df614093b2aef7045c16e577982061292bbbc7b90f8e1cf25f5c7df17d5151e3ec850d0a8d5636ac68418922f14441a48916aeeb)) (q (ReplayFast.packedGroup 6 0x7d471794a31f193e06118964b1e9d31ee72a836506ce3bcc727965d1f023df47cb8ea50716035423d802f055231ec71796b31f2665247a74c7b837600fcae44c779e6e0d941b3836906c631dc63d82e716ed653620d9694b29700bc0aa809ab2930d941b38ef32cba3e047cb93b91d495e9619e8d28af1f058c0aa8ad8aec35d848d292ed08f24c62bb0d7a5090a11bc97257318caa5e3a0b7c4c90fbe175417581d3013a5cc44b5816f2ec1645636d9914b28f17f43155945966a373c2888dc8b28706f403d87feb28300e43ce5577aaee25c2448c4972bfd115e06a847b0d36115a18bc2e504e61d4435f831711220ab218bc895113a0c5a49fd8b1127e608ac9fc13b035e14740b355818a125602c9ec3071e89244637f84ac92072444481593b86d219943e859398d524ffac8dc143323564de042840cb26b0434c99c1a9023d246e48d8516b2630ad4193592f85be20d2c95c1452742118cc95592d828a64ae3b48326930f0c1ca0d4377930e22e41bb59299fa611e47ca59278dfe4f9ac92d65f0e4925b64b68722b247164c1d159218b121b82c8fc30704d964767ec84871d85646e09f8024b2336464241847f08da3e2c2708f82b2333e1c23b84891f9613847eb5917860a048ac8ac7e932270c143a059119fb2120c7c7590f831613f29d0c145274164363b087650aed63ee2c298fab21712247eb590987fa055c470891d0a2d641e01883fd274a0e72c82c56d0c79640e0068094b2031fc437f873cb1ff4dacb0e8fa4b1fb08e413543fd8a6e14cc1fe45158a6614c428a58fb88ee63eaa54d4a9073d63ee1cf94a90a6614d434d8450b1f314cc29a84770d3663e44bc45158eee1452c7cd4a908a163de9b583b287f714dc29985fb07f5587629b85352c3963d648684cc87fb01f41fe58f3806611e41cd94a931dd63c60ab8516b1df14cc29a80d508a504c61fe936d123101fe9b3807f041e04c43ff427b8d4609eac76c4e508ca11843819592b1d717ec200406580520192c74c0390b2e073ac73c70f0d7a63963729328b1c71fcca1c40fb814e03eac70d4d30aca53b2c6fc035009a01da331c6d30db2198ac6ec3670e021f42c6dc7e5313d5a2e045968ab1af0164c6b58d98bca177c2bb520ba41648441ea903ca1ff43d487f83cd2221635e2dd83c2b1ab1c1c25958d38ada159c2f957938d5e0a3aac3d7932f16332435f8da2aa2704b4ac39512af171af4bc558d18d621ab43e844b58e061f4435884b4b19f36246db83ad1b8963362d881f0b19725b4a0946a58d4e1a943e855af83461f84ad7837882c306741a8809302c163262ca86e8b18f068c1a38376a9c3068ca7054b3814e52cac62c65503a61692c0fc7e7303d4ece0da87ed27664e3c2a8851b01cd630e9cf88b106e1607e0d3981eb1831bf437d8576aff318c4bfc552f8fea0c0c9aa46338fe218cc37d86d30e7d17a60d185e896e32dc4a9758bf8c424a52c5ec10b036a0bfc09058bb85ee59b2c5cc3050be962de17f9332b16b13fc4a258b38bd65a92a6bd68927125a022f4d4d70185178e2f185e8aeeb1d743ac87bf27961b64bba83bd252562c63f195bcb15f101421345e98bd24a4a3c9c7e90f2521f62e887dd01463cfc43e89b4b15b06e418398ab821a0482c54c3e93101629e3ee95bd124a249c4b789550e4662963d68676b1471b4c9e5445d8dfe12ca035c45d09f901a6035800100d162862c286c70d3a5682c4fc64b014654fa08ac5650ad20454bba846500360f0ac4ec6c30d7a334a5edcbdb17715f5e1df97d7313716dc3e845edae1e17b25f7d79917dd623eae9988eb1334fe40b257efa5de5fbc84258978fe615425f7cce117ba1b145f74b898b9e2e22c4ad41704a1546ea8d82dcb127192ca974d2b866e0d0c695589183460ddac41c5cf0c96620cae5588f9ab60cb469b58258c96090c43e952f8fba609207dc6552a5e03ec1214ed98a6e0d8432a8ed904856236a6b80c0b007068cc01588b8d52117ac44c5cf0e55619ec3392f8b10f621c65c834719a5621e19f834d1ab553a6a7480c4b10b5c2408f588396e219dac40c04f00ed2f6e5ee85cf17b55d3eba783788f0706741a880930f0561fe30784088bcf0c049aa45e18bc2179c94958278fba609ac3dc1b30701612636d879a950b1d7454258438f7e1e2c9e555278fc2069ca4f84c92a4d604e2f285df25255f96a95952f01f723b444140f581f6001407a5757aeae09ba1f5c5af07d617c2be9c5870ada181c39985eead0f0ccc55441abad0e06ac2965785871e61fabb8caab176a0cf45cf4b5986662d626a4cd492fc92c6e287850116355c562e9867280db06c40368162ac3700acb8a55dd8afe586aa18c5832bb94ee601793b8a6c314049b04217842e50c26bdc7dd1af55da63ae9770aea31d64be945918b225e12a80c6552a015c4e0169712850b1c1414254e38eba538ab36c70b2ed150262dd9750889f0e2c227488f837e223a686d813281116ae3e087b90b56611c6868794a1af437486b83cd21a936a6c3d98431b6212dc6d454c7acda6124a638d68b0930b9c1798d16a98f0bac67f4d0d8dbe612267ed4c71a1a0bac1798cfc9a1b34341738d58ae0f1084b8358478cf6611ac3fc5b30aed61f69df8398b08761ec2629842b0f7367c6d184bf1b35304e60981d317e961e6100886b1165) (q (ReplayFast.packedGroup 6 0x5642a95d54f2a0a54aa9bbc0b326ed65ae140836cb2d317acc80596785fe559acb2c1a92b4535be1a48232996f08cc6b78cb6aa8706a4aa159638a262ceac1fd83f32c62f9c2638bd8b2c713242618bdcb2c31d74232595f8fa213b4b01595d8dba1d0acadc4c919d9586616d85b70e165862a8fd51f2a0105be378816eacd70becb3656498b6e1bfcb0c43bd871e0ef4b24966ab2b3181430387d0af431c2cbd05957868a28f26c1c7e90e89352e6c18b5996b22c3c1a48d4a96b30cc45ac59558106021430a59538f8e1ee43a259518da61b642bb5737ae6e4c9aca7c183024155b6ab6994f22ca120c8ba594f890a121c9545949869e34ca5f1c4c5096e2f8ab3dc7ef2cf563d68c2847f22fd62dec5b91a5090646cac5bc485091e4caac52c5b70dfe0f1ac44c55f04f960f68c0848725f15f7ec1e97df056e4a3c242915eb07b120c24791a2afbf46c42429328af7b138429457979aca13146af578f9aca12fc6b0578980660e72bc0c69d04f95dee2bf85a12d4159861869661041d5c16018807b012e20944169367118e08342aa839cad8b0434b35c6ff0961598e108825095ef04bc57b5651834214142a44ca185d632823bfc1a52f0119c63bf93e10ce15256a4a80f4ab2f1c2cbbd541187b65044b1e48a189c2039a139c33704e6565c450958eac9700fcb25444d80820e2c9b587ff089a57fab25c1f300cd583e20d9708ac17183c273840eac07634423255f5b1ea233aaf3c085083e102aae4c4e730fd555e34885f4a6b359ac20d93590022004cb1683c2a9d3106c1e1534d8d523f8e270846497df0a5c5f74fdf8b2a1b827afc0a5033e0d6c29b98232d9622dcbde8f5e9f731c04c5b4fb189761caa7afc8b512aa22dc47688370fca068cadb8649014a15ec20b80c10bf6024c047862b269e63aa793c50f12893c260d18345012653a275bc28128e539d637784c131112de61a786bf0f0d2c0e115862b269a4fd24c3c7f5130d2bde0d0850527ba555c26e4add8ace15cc3744ad9afbe41d22c5c58b2c1d08ceb018d6f300a2c120efc23303be4fb411e42339d6e3d7c0ef823d030a063473a816302aa08cc49982371fc63d7c72a87c50f7a0d9c1b48fdf0f2a1de455e8b0303a62b72119c18503260adc09041df96f23c9c75b8e7503be3f7c1198f0906ca06140c683691ebe058c0aa830d15ee2b625bccb7903260614158812096f33adc73a8395030a06347af816316f20554793965d2bce3f8c8e982ab15d52de60ef8fdf1ebe08cc784830d1d6e39d41b28185031a3d7c0b18b78844b161c342863883bf077c7f182252cba3c9a112ce75006208947848fb11ebe055475b4fb1ac9e3d7a112c225006239d2112cf5f06d20d941128fb91d6e034c14f8e75045e01f40aa809b1052210c07841df83be123c75b41df8b060e141b2836903be3c241128fb91cea00c49fd807d117a231c4238eb71f620aac7af4fb18bf639540f08f272bce59420f0c88703761a74069885b0ffe07847d84fc98b1a0a5c0e641dfab92077c7e455f1806659d2ae4ce752bce3c9c9f8830d1ebd077eae48f270d3a036c0ef93fb1ce9077e2fe8583070a39540dd88bd26ce216c73a807b2e2e077c01887feab9317f42c18395070a39540dd95e71c9e3adc7e4803100f64fec06a869b117a1ffc9b3885b03be5c5aa98c53d2a615626357829489571a6c06a960a82e3092c0f740c589560f1a05fc0bf02e20312a07c7dd116622d44b78955314a1caa998c189064d4a263ed812f0a16554226fc5492aae137a93bc1f303ee1caa8acc75f0de907b60f681eb0ada5c127cbd4b529413e4e967822d24113e360c48162862f0cdc18b4f8181666344ac44f7d83a6028c32585a52a0a030a13cc69d061a09e23e6c7c10f9a1ee4b878f429eef1b6c3a14f4f8e021d1279bc64b1e3b1f8cb6298b09e031f8ca9498b09d4b138c22f4e67a4ee4562717d797176d387ebc48b8a9c3727940124cf788964a2264fc5d1040131ee3ed87e11bd109ee06d827a98ef1f1c2da82da971f160c2bf8585265d2dd6c1e8bd10b9e2f3a5aec71b27e527162b685670bdd1a862b8856b0bdd0dbeaca94092cd90db638082d886b355140b142778532327a11ecb5d1e3a271470d8e5506ca0d641b3836316ea3cdc15e8e67171e08dc1188f811e9e3e4c7808cf7053258141b6836f047a08ec43b888b04ee09e406c80d70d421a7ca104b8f86c62d7478e8e5516ea3cdc15e836506ce57245c68b8f18ee2d825bacb5d1e3a3a940698b75052e0adc7cb869d18f63d3c4e287c50f7a06140c68e6702c6055457b830d1e0208cc7c987950ef208bc6284af79caa0d941b38af698f72d7478e823704623e047c98f012d2e399a5bacea516ba3c741b28185031a0d9c1b183090e1e2dd47c08f4f02c6399c5bcc29f16ef05545704b759caa0da41b1826704d24e040e493cf038e3e342b285791c5e387c0088433087207dc99883c31eed2d7663d96631e6d27165ba89c52cc63c724e2c36906c6271471795f51e9e3a941b28185031a0da47c0978f1ccd271675280d31caa06ec1b2836906c600fc0158b5d138a2ddc0fb8f8d1cce3df440788792be2089c118940f1e012d7672a836906c63e0413486911f1a07dc5bc8b5d18ef0cbc7a74b759caa0d9c1b48f3718ee31ec78e82bd1f022dd4ae4ce5503e6) (ReplayFast.packedGroup 6 0x660c4db8485071e26b450249b7871a0e4c36d8d72889f15644c38021029210544d683410662113c4db86db13a1113e1c88393089d26de1c683931ae526b61a489e4935712f425b89e693430eb4a80499f8fca19da4cdc7e30c9224d44949650913f12dc4f94873913e266c5088a0f035221ca4cdc4bf1419227e4d884b7135915c62b88521135515c65028571140626ac4c38021036a27cc44f899b060a3e34a1f499b9c3626844e8834313ed227e1c6839323a521ce4c380210666523c4ec4571897627ca2acd97313e9113e4ef93a10a550e3e1c7839322ce125c8b5444d82920e441c9844f141e261c0108331089a2762227c14907220e4c25b8a1f130e008419889dd089b4e842924415871a0e3c1c9929f092e4a6a1ffc74f0fb61e021c1c89f2b85036e0499550808b063c3e8401d803a089ca3b401d87260e3400e92df07224b642b5801728ee073414b8045056a4a8492386a301b608c49074045871a007422692ef2d6600741c692a107264b7c4e192ed277245f200ec391008a4ac41c88045089a0e0c98896f3250a0e4c98589c3006200742b58571002e073414b82b5231e21cc92a80d502aa03e441e888704f60aec15e81f123b50e0e1c78391008a4bf44e180310ad615c44cd858507064fec1cf930f07920f349ae930c870701141c983912616270c46388472722463a022c44d2d66011206dc0db01030c3413e934127e901164e1807d006211341c1838d071e0e4c02285550ab216142c1857f26564c0498c932729860ad4bb0925d1392267a022c045138e17ec4e1807d0062113402d856b002e0e749c388bd118e23049b6882d277a0ffc04b809b278e07343eb819d014a030c6828927116a62c4a7380210602261c41a89b7295a65fa022c9c300fa00c41c7930113920e7404088bd118e105441680970136067405b936d1fc23f741c99319071e4c044e1807d089a016c00e801728ee01dc1f993270b3e08c406192c1244220bc0a681bd0c06585c4098045089d02064e18031073a22f49b68081244208c4a3b49d382720c8a4e1c9d3089a44441f989c293a715ac00b81cd071a0e3c1c985bf13a643fc884857f052e613c85049d3871a43d24e5d2ab079a4afa4e1c44d003a15ac2b8801700ee59544e149c9879215ac2b8838f26020f344719326938f0f2422680c9089a007400b8076936735bc65b49a18aea15ac374499f81b60e6c45e936d11e21ffc1ff83af2bd1265eb3a839a90e70e441c9930b08f2463a350c3f30be11136350856b071a15c41c7844d11c641d216bc28105ae0b543df9330889b2684cc186a10ad615c4226943d10e6238c4cb89b323c207cc4e44997936607e40fb89cb237d21ce35089b3133e40d484081f51396414a226c6a11366268400b844d132e267c840857f03ea40d4a3a94530472091480a9083208200c44399716933f1a842b5857111c5265ecc182f720a5113635089a1330600b44d989970706005c1c7839328a651dc1138231133e271c4e489cb250e4a0486c929123f6167c03d963d117a1134b1949cb856e663c4f349c9afbe279a4e3c38d072207e40f9921f261a4c9c8f0983b12e251d445e82392e792686cc186a1003a0e342b8906b1366268493c81f903e64bac8ea9477133e07c24d0c9b30ad60e342b882f7060a50f42f991d503ee4baa4cfc56b0ae217c42f9825728ea3ee24cec58312e1266e1c6839107264b6423b930a93334e641cf497f8b0608b431393bf12e1256e3f498168d430e3c1c683f50d2226844ad802103721fecc9e86a092b7664c4d08429140e65cc4e387e506b60dac21b838f071a0fd42df86913322270c350826d137227244ce899f1332192437c867726e2254c4ad8749112e22e4ac796c104e20c3c4bf899a93935b2c4f749c7871e0e341fa869113fd26e608582ff28f526861c7838d07ea1a444e4838f071a0fd434889a1143a1f9cbfe892d1172527c16f94d50d4226e446d82ed13ae274c38094fd266e64541408b5893430e3c1c683f50b7e1a44cc889c3138e2684216825f04aa282401086a128ea26dc4e580a70fca3cfc4a793a7136a3ee44ea49a1871e0e341fa869113421f9451189e5930e00824d0c9c7134227941b589a1071e0e341fa86910b7e09b4cba8a092d96664e16f812293cb0e3c1c683f50b7e279401089cb0c96028c4db8677129e4e9c4da881713a9271e1c7838d07ea1a443f189c72ffa272601089870d41271e3f1838f071a0fd42df86913322270c49389550cee192c32489c7085a09544e449c7888665d44e35991871e0e341fa8017044e4d6a0f2c5a703c9663e1c6839323a64bbc98dd1a708f24c6acc6c7bf0f29662e0519989834a0302acec1a52b3a1522cc3c7dd295b029432485d12959661616681f08ceb069433a59838ad6005c0e6598183660bec1c04a07871e0e4c29a85372ce6281acbfd599143d65f61808834b2f705fc7a24a23b2f6287c3f18a22b2f71f743ef8a1cb2ef06b41c049e5b2ee2792cbcc83701855a3e1c883932d1d65de12994768ca756644268652b04f609c28985111419609e4d6850d136153d607786c529e9386e28e959080471324c1340218046007401080171c3565d6333838f072202cc2135973871e0e4cb39597187265b12cb7c3930986131c25c8a1f2d8a2852cb6d31525d211e48d055918276))))) (q (q (q (ReplayFast.packedGroup 6 0xcc1d057b7846e24caaf8d5f12725347e1798d1eaf1b2d1c5a184bf16915de626c8e72aeeb14e429e8da909925d962608df69e03029c32a8f00aebf07447dc444f8dde1f74227573f84ae3242b9ec2f1155d2d165a284ff030e063c0b456fbad9a378c6ec850b16755b36b668b410a062ce2b66c5050a223772ac6d58d19c52d1629d8b452d935b242879836ad932ce42808b34ad6319249b84f85807e01041414f218d361a747c296d31e412d1629c8b3b0a722d146e4568f89ea5404476889aacf31314a2a479d85fe1c047dc87450b6253b409143a38f3a0e8c008856507853e06333853f06d23e02b2ac6c50a261e02697cd2f1629283e37c9778938f0bd450797c305b21ed44e346dd810e046cc3846d58dba1b542bb5645a8125652aefc69d0b021de42fe86cf12ba572e9b388872cc115aeaff81f90ad556fe15484aaab37035423c8454ab23161424487771fe625e2381c703022212ba772c5890e723b92ac7c16d27415636bdd8cdcaa33024ca8c557b8dfe1d02ab3c7e30ced554602d8122aa8b028ca42497b8a1625ea7eec66b1fb905869cf8160aa830f2c88055219736047a029c05700a51e0e2858782aa3f05143b4949108c60c9aa86c09329f5022e0458613044154160d493ef02c502c60588024a9eb0bdcab354e1868a542209bc1a5026d5036a0682192cde15da616c75118593e360d48f8ca9ab5daca12497b825e529cbaf897a89bf04bc0d084dea90b0694a424703895a56543818290a95b000400580f6a8ef59141da54758eba1e52a34c88512ed518625b981a90cb21940f246a18b621a82a1ed5df2dc516ce2d9989a9207240c2b84017802e6542a06c0172ff14f5600b97faa6d3005cc86535d802e646a1acc01706b14d6600b95448bc7005c2f15341802e5dd299bc017302518ce00b8632a663005cc604663802e198a2f0c0170bc14c6e00b98d8a633005cc04530f802e5032986c01728c14c2e00b93d4824f005c0935293802e4a4a089c01702252e6e00b8b9a8c83005c3204025802e00922bbc0170aed4c062e795ca931b1ac42718466905326343bb8829105a24ec4a586cf0abe158297ec6552d614b861d6951ea5bf160c917488f81a61a7444752b58bd64ac637f96a4808b063402252ab83460de23c3c2f30f0d267e325899e87271bc41c949b386d626ca13cc2a104f11f363e787cc9ceb1f7473a493f834e24fa944c1a331b54a1e05294e0a50b0be4cb552558fce5ff2062c5b701893a963588ea4827f00d40e5406b827e01aa90bc6fb314547861f193588157005c05551db8faa5d928eac35f2b350a2e382828aa3a70cb4c025109833e550283fc7e12b1941360d1882f1a0a4e9c45a85a50f460de2820c98719c140d63f695209fbb08e41364f01a9aa4ea41214e1b916e0dc26b7c10b05b932de0189606985b04b4a7a4be184ae110a5ebc5d10ced29d6086845c944713142a34a218fb6631a50fc0a50bd128760d1982294370bcc2e889dc9207240c4c447978eba1e5a50cc8b929cd285e3fc8f44942b1a442f74a138cc20942508c7e10bd1282608681b3060e04823c3c5d114111e163c3879f0f09283e3df87b732f60c9a506c3ad11ce240420c87ad2e7d26be4d795be94171f7c04e406d802e01b2504c1a70c922772503c55b2df519f633e86890d4928165f08bd693ff00cc4ff4a03806603544ffd57b073d26468e989911ae64c6a4fec945197100de01b807686e71f6ca86837293ef1f9c2f449f586862d024f9c511128927be0fb91288ecf005c3b1876731b127a682690510d4641fa4f3c33d19892796b79811e89fb06840cf819d14e913de27e84f70eba14b24efc9df06860d045a549df99de0d2457549dd8fca5b224edc5870c7127662c2839e93af0c1ccbb49d5875a40a22b8c6f90ae12746194829493931fa4c0c49c783023d124e1c91f2a0a16924d8c3db242d26be99c891e935b1b0c17795ae93571434b6d4917ad9a018a44fc75f288d200e08087d39006019a2bac6ef126e26222b8c44b2ef115ae9b49678882b0bcca9343938baa0bacbf943918fba620a1c6c1a51e0100760d29468802f005c00e407185e6245a010c323064a05fc3da8f44802f65cc00b857131c60e440388021144101c61c880170ae2638c506807113625a3c50d85090719008600b857131c60e445068071136200841c99827135a105423592b489eb0b8cbdb4391913e00865058071135e005c2ba856b07220e4c4d58a15286e06d42a88021312e1f4c3da87ed033e285c27a8a190dc2284c1a485130d7a30b4bc649ab80e226bc287838d802e0e341c989b680e3005c1c683932b2215c403889ab1426282c50a8501136f4cd48bf846f25c126ae00b80712b220e341c989f3096e4cd450d844b22f61204970457193ea27cc2b880170aea15ac1c68393097635cc50f943b0dc111a6234917a90e70d24944444d8352058c1c7c1890241005e1c780170ae265cc2264571896e12fc507444d9416131450b4017871e1504cb880171356282ccb789e8802f15ac00b81cd130e0084cb8838f09fe0e341c9844d141635cc36d8a192a120d2419989af13b615660d4948e889b645c182898700421c3c1c7854109fe12dc1f995090e86113436d8872815302a4213444f8ba24dc21c7c9fd13e6156424a85710ab212ec5018559089e) (ReplayFast.packedGroup 6 0x1cce0c3952c8e5f061ca1446cd830e200234cc1872855154e0c394328a7f061c399453d830e4c2a29dc1870e5d14e60c388088937061c3e84199830e0662208cbe317b90b1e3ea979c8533067c1a098c322110a0e0d49435024106560c398d12e65063e0c380530785025e0068005012d061e0c383c91d51061e0c382c72daa063c75483f3082215fc0ca8fcd309e0a620cac1871d760b1cb5e96d31fce38b4794418785065b543e487bb168a0b1c0ca83cb0aa6125c24d96bd0a7214ec3a082df0e1e0fcc0c7818712be0c1c4fe453b858e0e54b5e8e4d2daa0fcc0c7853d0a76569cb2c868508ce0334a2585830b0a3ffa29cc2c7072a126cb5e8e4d2daa0fcc0c785391ca63b4472b80310d3a4fcc25f871f199e3a6c26cc6913171126e75a96d507e60b1c1ca8ee7031e14e429e8da9030e3322141c411032a154c24d8497058e0f2c1ca8feb1dce3eb446388c3117e211c49d935f0506389c16383951fd63b9c0198411031e1eec3e4873d09b23f54b698f330a5f034c07b44d9858e0e5477380330afe063c29c852f0a7614fc38d98392d1a1a6434a84d91c3a37bc7018dfd1336525226cc2c7072a3b9c019818f0a7a14ecb698467019a03e40aa97c2850739ccb5e96d31d16588c72e4195832a39b46ff96d4832b1b34b6a8dff08220a0c16383d70afe00c40ca839f117e4d7c2ed8f3d118624ec26c96d5031e1eec3e496f30e7a3ed438d962319c20ac479246cd8a7e5b541f985392dbd154e16396d50a7214f41e585531b4e0fcc29c853d032a37da2a9c6cd0aa60b1c1e585390a7a3a5c6d4455388223fac163857f0aa60f2c1ca818f1dce3eb4a25969111791b3616383cb19ce5b540c78b450a7a1f240c38ccb00ea29943668cf3197e62ca6f5c1d301f5339e0c7853d0a7e339c0c3853d0a7e14e46f88df3098a37aa0cac2c7072a39342358ee72d7a5de20c3c195030e0c1409042c7858e5b5429c853f07de5b7a163c2c71f113aa677b96d4997f0c1c16f8945197d38ce2b785690be133ae66784bf1995257e0c787bb0a721f246d89913199d1b36b6a805b168a38ca163ce271c9a3e6c79096d500b6063c5a287bb0a7214f43e4853f19d6104439e857d0e360b1c3668e031bde36a44af807526be2a34b468e33814a5212675ce271c9a5b540c7853d0a7e5a547bd83f31c663ab47548ecd060a33aa766c5390a7e12f41d68dec9d5314e429e97751d513ab67138e4d1f361eec29c853d0f923cec3a0871f1d53380c6fdc4bd1bf538ce3dd85390a7a1f2471987411b513a8e2d3885a9d2f0fccb6a4e93898a12ec6784e7999da12fc6754e658ad217ba72bc53d0a765b5a726cee71da23b9c2418ea89c67063c29c853d19920c146d44e2d8b0a510a4f2c585079e510a3e1d4eb04ae515a301c56f0dcd0b1e1e483d72a6d0a6626c8e78831f2794163818f2d7a5b4c799418f858e27940c78e271e65063e16382970f86063c3018e2d06520a64a61858d27da4e040e68e33044e004400a96272dc63ed47688fd51d163c4c7268f9b070e010406a81553286209465b42998f86063c71683290c060b1c14b8e6527da3fac01781550532104472b8fd51e2639347cd9441071603540de807b1f0a53144c0429985320a5cb7993ed279e5ad47898f9b2882089c7c88ffe9ccb1f0c0c78e2d06520b1c7458e57852e1654a1e4e2d8c060b1c14b8e2d08223fac72b85950462072272bc2971d16399472b8e4c9ccb055414b8fd527da3e6ca20857f07b6280a716c2971c4b08c49c04603b04e0b1e29e853b1d265adc7128feb0556399429d853d1d265adc7128feb05563d7423d80d50d360e2c208857d0aa60a5c01782c71dfe06f403d860310b6215445e880f1f0a38b49f696b51ea64fec7b846038a7614fc2fe86031ee25ab47ad42c78a7614f474996b71c4a3fac1558297058e4fb47a942c78a7614f474996b71c4a3fac15596e51eb601f40178f5d082215f414b9671058e38b472bc231279d0b1e29d853d1d265adc71284111f0a22f429d853d05323a4cb5b8e251fd60aac7ae80d507160a5c3ff81bb1cae0b1c122948a9d27279478d82ab1d2d389614b858d039a0044b13938129864fb47198e2505563d747168f531cca3d5cb55838b01aa11ec2c28041073e22f4ca182311dfd389614b858d039a0044b139381044e530c9f68e331d4638947548ead1d6a161423b83cf073e23049de8e932d723b32749c5850ef24dfcca38e9285330a647138f4d1e6a0aac74d5837b0e207327bac01f0445279614c8f7505420a7c7688e9b032a061c4f24f75853206540c38ea305463cd44f28f74abd30f44af44be397c62f9a14cd83705360a647515837852e60dc2c681cd002a60ec3e1818f039208c419496e31e360a9474b5883852e4e02c1dd83b05520a9c7515871802207bac1dced1054a3dd2c1bcfeb05520a94c13ce271ee960661168f90b02f51e40f854438546510ac09c0d32be138ce7198033005a3892719cea9005638cab13c53d0a7e589ab3ac0332cea22eab13c5af078d57a624b98052c4e57a2b57c5b10be15a362a9968cad5738b41e78f56aa6f5abc29e853f1f123dec1ee96ab1c6536b6a9b8dacb01300cca4a5805892e1772bfec6cf0abe4f6abfdc2a331415fe600f8466afe7173c2e98aba9a5f34bc59857c39eea57dc78d57bb8afe)) (q (ReplayFast.packedGroup 6 0x2c165cd8120867734cc5898b0506762c8abf5c22b21715f668a091f3242638b491451c5808200fc8e257c19b2661045db4ed799ba5b6c65d4ed3974e606c5de499b844e3b5c0e4859513361a440648ed30fe210ec21c873d0f7e0994065811f0f2a3e34c43973a9daf3b4c18297c093371a44064822712663b4c3f8843908665f64bce963f13361bfc2ca8ed70e895f6612e80c9044e24cc76984390866558409182b72fb6266c81f822f21e1266e3f8873d0f96266abe9cbcd30362ea24cdc7f10e7a64044cd4ed38192031c0658ed327f23bda769c0cb04ca1a44064843b087210cc76997c106120ac415b97d2afaf5f6496750a9845e08acbeb900503ee42a2becd2a722e638b491f57d7845e08ac85e563f877e0f042b2963eafa7089c49993f9023e571c8f283232e125e74c1a956d1b523544c0d8d9eaf87473c83081f725955f060648122a3fb5f04117822923f95f06938822d23ed5e7687889b1045a40fabc9c52528ea14b2bbcc1c9038e159cbb1c01308193a362048e8d08153b4e113893301961a4c3418265018e032412e843b1da6558409182df05620adca479762aeeb43c481f822f15b15d8e1b293f92b8e0c9ca128769032a5d5e4c899452e3d266e3df899a9943565cc6b9594830f061c67082f319415cee6c78d95164a1444b9bcd8f2a12353a589c32f068e2c4a699c34506a20ce46995725ae4a356c19d8d26ae671fac3ca5725868e0cbc69b5723867e0d2c1a68b2299933384cad8cc8ae3f37244a28d5e8e0b1c1416c570f8e0a53f2b7fc191329d57c624795f0a8b71f7ca2d95bc8c7b021c11145878b0e18f2b7bc8011e855bd64b78912adcb1f743954e158fbe1f5470a56dfa5ea46b2b6bc7c70f721d02b6ac5af31a95b4e3df86150e095af606f8f3a86571da4195467d8b1e19f437456ad8fea37dab55c053078d5a864fe9422ad23444438e9114a7d31a949f4568d80a60f12b38c6a50dce15943864411940a1042b13c05503d5580e0b692e4a1e343c4b7b83db3039420e84192ed07b64c9aad5c7e910094cf60e381c900224cf29e0caaf27822e82ad1c2f729f9568634c81f0a1e343c487c83d520191c0e0b68702ab37122c239553188e6123ca274707aa621c1c2bb55898a222b9aaa0c573044554dea9b90f107a243e2a9bc3d72a81218e2479114826f069409b87a710c54056bf59014815f10ac057456b8e3a15aaa96d5b32e6d53168d7918307b640c2a5ec479091e4432a52c9fd29331eeca11509fa136429c23b909ea92b436438d90dca887380c7058511169151065ad850d16a550f6247848d25d14bd6242848709024bd2814c5b30785409e8139181205e0f3c8c45027a04e0f6c1e69028a04f409c1ea91768e0b1c24382857689f74d7427d4be38fd21cc45f18016a86b183c24d54338fba1f7c6d7542b8e621cdc24d500f87ba0f44807463b836e18ea939d27328564b3438f92bea8571c7439092c2a85300c47cd520ba4164a941e8929aa4170f2c1eb92aca0f34cd495e848b22d9410ead080f8a07f5d8cb9d9071079a41e24d8d20b208626c481f5043879a0f3c82154059b3e5f64593473fa6621cfa9e4c09316294e1688897c121e949ce939926f0e3649aa9acd30b0f7e27222f0c7eb0bc21e5299ec56503e144262dc998494ef442453b4f899f1243aa985c6db23331fa43ca517b8f7e1ed439f4fa7a2f63e9c58a517b868e0d145985109868e655a53bca2b06a229da826d725068a0d1c55e4fff850e00927f5c5a123893f9e0d493629fab4cc429e4fcd8f1a1a927dac6a50aed3e9e1a88d5a9f3715fcb504f91823604640cc4f898e3a43ba7c2d359033112864928921120a243c25084a30f4e05d426e4f7ba80a58e27b8cb9b27913d7604481989eb74d7427c4f57805e211441597229ea70354b7a84971f4e20f2320c641095d3d3648684ca9e7b1f2c3de874099d733ac6704f1b8de23c6a79dc6af052113c62788044960717f45814f35b0f20de2678cf13250d301e6038c008ecf0d943b3849a99d733c4675407198162b045ff8c0900e22d7a678c4c9098233c2799cf2903312ca6288850316513ca60a08f25827a0092603cc09097a301a790c70f2f16131428693249e37074c17593849e270b9c0e9904c9dff060ca524ef786ce042c0cc4ee7ad52039a768c4030eca643c21349c78502271a1f5c6850b0e0faa2a8c7ed0a361542766c4a909c6139424d80532e0d0b1e28982c69d771af428987848ee31f543d387710e493ad605582509d5b08c4754c2450115015602a805103313a6e34d959a9d2f0a5c9f64e8b8afa4cf2739c3f30d220324bab4e6d89ae119a72ed45f2cda118a72bc0351da9394e2c294989c9b0a8cb8f4e27891e1b1c9f289d888e7389c239919f091245ea239c47108e64612713d19923593876b6696da9bff0294324953e9bfb06b4a474df78dfe1d125bec3e90965061e5478b7d19c20ba45c04053830e014a2d9c1870b651b760c386dc8cfb061c33e4df3830e5e4a6f8c18732b137be0c3995e99e7061cb014ce7830e659265fc1872b112f8e0c3993a968b061cc1444b5830e12d2532c1872dfd17b60c385ec93fb061cc6846a5830e1a924cdc1872fad257e0c394bc9013061cbe94805830e6372400c1872e1d1f460c388048d5f061c35747c9830e568a3ddc1872b55) (q (ReplayFast.packedGroup 6 0x12ae23d84aa80ff06f403f4f018fba52e206dc34501b52de63ea8b789c070394c764dfb867a544a404c1a93131181630288089aff312cc0f8c2a9aeb32045d481d319fd34de6b48d6b0d7a357a618cacb186134b62fe961898c311f46304cf599ea4bd4c7a49978066265a68fd13d091e488a67ad2e925de12348be4cc1ad525ada659cd1f1a020bac6ba46ddaf1e35a2041c0830db9318624196de98b75e5c6b44b5598b62f32578cb5518c20d0c1a48af0995732ac65982ef180e2f42659cba905e235a2655cb85180e32ea634d7dd164111d623a959b25cd31962b6801903dd3186660834f16392d565aa8d7f068233d25eecd77069e2c62312d3bf0c492e565ee8b951755317e071819885130a241924c5ba7822f4a62ac4bf1b91314ebb28e0298772ab45e18349174d30de00f81412ae12be659082eb15f130be08695930f9612d2613cc2f184d2c365868c3719820cd46964c37adf20d046594b0d963a5be45864375833e5fd41ba86ef172d30bebb8834906622e92613cabd2d0e2aaa143c287064530961a1834116a9308e3cd94750a4930863ea86bf0e49279e4f38caa9837474cca44c19866234da60bc50d1ad53056a3a814698134cdc39c944697ef4cdcb994bf58dde3ec25f9d44f2a6251ac2394a238a82288a567c5411b522b3626184c91bf52b165728cb90692334a560c7bb19e5288eca2850d0a1e2d024e4cc3f18520ba4607412594ea0434b4a812493571bfc6c1499ba51e4a040e297e907aa57e482947078e0e126a21dcc0b15822ffa21cc7eb0ebe5ccc3cc82b330c65092219cacf158a30ca1d2c7eb0f3109961788c071861098e044840a84bb074c5fd406d84c601b44cd8b68836f0b7cc0f406d887601b209cc19f06f101b603682631336099461540cb867a306a038c6a52ab501b609c80cb1336098c1d2806d180e01c4c0f8c6480e304e40368c07074a06c4065826313362fccc0f810b18120cb4c618c2280db10e41d280710272032c1328263133606dc036825d187a30bc5688c690fa2067c17987e10baa1bb4ba7425d874a04e4132826313360324c0f82df1e0101b621c83a5027206c44cd826304ca0974219806d26e66144566981f17ee31a460a8c550baa074c83f946929650e9609c8263133610e4c6883a5187a131c63443a58986131461f40718272032c132826313360e944d58c21159e01c44cd82632e92032c56582f3034e0de445793a7116e24a4b6d825d144610cc17b89c8935704e4065826313362fd44d58c0785da0bcc6704bf5827206c4065899b04c60994036937330a2607c6358333291e308a1d2c1390196098c4cd83a518422b2c264843928a92b2e569834918d9151e1988c26874b06c40368f8d023d04e6348899b04c6032c09c854717ea319421c8acb0fe209743ce83a49597301c6128c0706822b2c2618ac6980f5df46004bf5860a18ca09cc1b100da645c09c8bf305fe4aea5f9c2631336312c1d2d81f05da0b9c5fd41399336098c065806d322e10cc0d8825d074a10e409c82df05da4e746034139959a5df41968bf317ee316c6118c53097204e461d8c6097e7130ca4f93a917e92b3661e8bf3181e30dca4f81d331b5151e3f880cb1336098c1328439182e5154566854695830d2456045478a8e0b7c17387450e0230622a3cc21034e1f9c4d596db293e0c1445b874512521bfc2a34acd9336098c0658c210fe212f456686ff0e8a0c14bc34c17836201b460b991713560b7c17682e725762fea4d5c9ab18d6317cbca96da93570d0c60489ab1809305e60b96792f0f5df41a18c6b0986317abbecc0909863012b3ccc410686300260bc06d322d2fe63af973295ab1d7424d4a238196099412e82631336151c21989c92efa2b524e4c9c914462fd24e4cbf9182e074c4e44c65981230961a08ad08c6718cc9ac4c21af0e31aa56acc21184a288eb3c8a2315a92b36566834918c95d263f087db18d951566208349158d2b3e1a1834115a9151e27f8acf2a3e3084a2a854715a9314e1b38e5503a630525facbf518a6304ca5940cb8196098c4cd843b16da10e45b3987d1336099413180cb30362d92780d74930a1032e132825d04c6266c21984390876032406586911e02042c08f407180e23382780cf0112665f6a780cc2917e6303c61e8f01186d636e9d494b2b0fb130c5b55851b0a230c41738c16ac33160cc3e862698af5024b0c49c997f252cc62b46338c661bf44e458d98e161f4234cce550d31634661c8c5d0992316ac63c6d92619630e06387c89877031c7f34873988230a4563887318755916b229596b18338b491e5467a0b207dc8e14fd59faa519a6b8cbc3177a14445564b1b963635c2adcd5b9156106260c4808d02252b8eb918ae3068e2bd2197c32f068a2c22c51c46313213b661a38b40814f029c76c58a18a222c9ac4dc1d32965625e14095a2b10f143c2868abcb0f35b246ec8dc90a122ceac38caaf3083143c5e3583b8a0a363a6bcc6a50dc1266e345899a9a4334841738d7896272edc5898c84896b12d4c6a85769e03074c7804a8f86ca06620c3ca8f030d60a600b879495772aec55382e91555609e02b810d078d557e00880192abe072a8dac1f7236960761169206ae4b3e9c09c9724a5bf010496f50b7a16e08ac86955bf8aca15bc3704b23805656fa589c1d31a0d) (ReplayFast.packedGroup 6 0x427ca5e90f321f92aee57c8aba972b32cc5ca432f865e60b458b56fd8a262ada580c09315f32be417982e7160149d693a801900365bf276cced9162d604e54380931675546638f8721223d3fae0d29518843f3faca84821eb00f288ccb18de2aff738ac5b4577daefa2d9a21fc06d087d48062fe85fb2401271e133868304a11cce3ab84de853b1ccc154829d228d1cce8ba829b248108663998219138d2dbe5b28b6f05de2d7a201c4030a495fd69498794afe708a4b1c4ed789fe3b5abf8c50f2db5515677f8250938f1ccc4e35385a70a515480c83d7201951561ec83dd21f13e9e7d39454a793107c0cc519787ee4dda7f5d3c914e139262cf8fea9c572abc0498a4694bb38ac72487791c89218e43190a094575fc452e8a2a958b465c5624191a77e0e720c4c19103115fa635786a505715f7687191ff045a4a9abcac7df27a1073e2b481cea28b0a8415591449fff1efc2de4a07873a281c7cd4217842e3ffc19251c184ae50225d5cab117562f64c208944a0af2f1c5e68ba91e4e2aba749d057238207dc94a4a99966a357c1988d3a952b27f422f4a938d4a6482546ca8d152a2a4c25d8a9899fb33f4c1f4219843215da312c5830c4a0e7a54ac4c5096e2a5273ccce11d2639e2698d8111a615d9600d9764af0f6144c2c5785966a024c540577d948a024c5564bbf977e18845e15009b1ae4022bb8d137213208b48b944b5821a1c1c25a87c732725e12832c3dd20c9285e0d98a16acdb02949a04ed3b0a63b4aa91c10d2b2a63540f852038f723d125c8cbc1172235f61728b829a4716bcb464cfd99fa32cc26184c71a4635f2132cc0704ca2ffa73cce7919c142ee333937701666252855d0ab22aa121c93f50b1900215da804d66d077e5c242db82da98cb199c6325003a0064024910822925814026117822d2405400e85d9113045643a2632c0b304a1271ea918576843f29f40498b2a843b402480181f903e642c20f6c24503da099c4e3821f18ca0872057c0af07e907b612281ecaecb00640a38054ae9700b403151fd8afe160c94a50df82aa602286ec0d3132d42ae241848522c5402686e900903ee42aa85bd1fd216e437aba4c18b04a15c8e06f8294adfb051c029495b92b61fa436d998c9e9b09bc13380c704a11b46461871b1e991b2e36885570d9556deb7e80f4a92b56dc9c695108f0718843eb8782a1c3525487054b5a96a62c2316c6eb0c5a1172257d38f0dd612b425785b90c595c0e1b1836904cd5be63108672a983192ca6047f58fea5be2071c0e306515be63f8826eadbf037c1494d4d866a0d3c6a656d7886e10d413756d392d23582b09cc271a96584c2e88d3084d3055413456bdb0460de46bd8e12a92f601c6b55335865a0d0c6a24d31a92e34c419e8d8497bb277c5ee8cbca32f5af46ad834f162909a6017964e84cf099c0368268936f1b6c7ab930a88d34cd44db848108d111c68be919708e2468283cd079254131866308cf4aae736546a783491649355e6ac85d11aad54366a28d6b06622d02585d50d161655cc6bb56bd86860d045985275a4ea0f12b4acd9f128a3542ae9d5d3311e334ab09cc271a961744c08550dac262c2a68ecd1d263e11bc8d84d1d88da121c8cd4c9d97b2347464e8deb1bd952e664f85d110da25ccb7249f593ea32ec573834919c527d64fa8d6b069e2c5a4fac34113e945fe242846b22d543de8bf90f702b2426aa4bd811164145fe0ad815522fd49d63b585b298bf09443338b1e8a4f64b42934bf38f8e5b4a23ac033292d037e06f8c5e88e72fcc239848d08e93d3e3f98f4e976352e45d8499ba4ea266a278c4f115812a3e07180df151e0a3a5c4cce117122e0c2e88cd0971317545c44b7596ea5432996c60d081d4bc6ba5932d25e15a1e01a945129a616543a14ad58fde2b52a1ad7b10d491836306943490531234414528389c211827bdc5fd1ef5201640295a08cf30d441a28cc4896b19e425a5275a4ea49ec1e59282a4eb0f441eb9274a9731754a5c8d80976352e45d8532dae965c0c245932caa1f1ea4a875679a662256aa2ad455185158b620d962d2e5559563f9873cac2f5f2c206840b0eca50aa887d10f02aa4682aefd42313211816be5960b0935161e3028586a6f3123c9bc5447842a511aa76c70929d9566e36a96d6aaef4bac8d1848f265155c6287850d166154c63bc95349eaf1efc3da873c9ccb05547ab4d278ade39925a5c3491a4d2c2e5858b4b06662c62a89c18502c52ae6bf98b570baa2ae2a86cbb71b2617446c85269a4d249bc1e69266a973174c2e78bb2a5e34be424692f0a8d72cf42e88b3ea8d337345e385d11b95513e2b29904a88f07a42bb543d9bd235a41a48b3ea783174458853a99a864d4e6a085d130ed3f0e2bf8fc292c7258c9a996169f873f0c1cf47678fe21d9a9bcc2a330254d061a2950c964711ec59144df8a0a137a980c2a12bbd30b619b8c2c935b12ec4d652f5869e5952501c47914054b9e3ac9960a5775ee46014433ae4610ca940c5b726f1474e243943c8327064cb5e463b80da18ea713c0331c4d3e7e3ee93009dcb178c9a04ed1891e5fea3b1c03130310a263b182889c2b1f7470a465f8cbe3b423b0c6ab1f3d03161598ee480af015c062406b8ec201aa34cc1d10d310ef61de845ca0ff1f5c3384fb1805a55da4bfc5fd12fd)))) (q (q (ReplayFast.packedGroup 6 0x33845c48ca319962e0c6378ceb15852b46c1a94251f4d2b1e5df8b66958750cc78d4abf96ce0d2c5564aa199c6562466e4679ae9600b4b21443b8cf210ea0b7d02721e240fc0aa822f02dd282e5de8a0b1b6105be55f8aa1158e2b44569816f158513a62748262a0bb4b1482e81f7239542f6bed9736a0775cdc592983b1b1928165e88a052fa53fce8da903a9da748446ab803127f655d47694f7b8b0a3fca6bdcad91af53b4eb1c809902aa44fa6d7d0bd223e4c048664d57a44a44748d7932f24c200bcc394bb3a59646bc155932e936326c456c903f1aae2ecc185830d0b0615ec14992489b0343c456c90271c3e05541558ae69af74b2c952905f25be4ab26abd0f1204e00bcbce89b121e23dec81f4bb3a07e43c4a9a89b096b74ddcb458c6495972b2c1a3834516b52ec629f85f4975f2ebcc0f8d56975b173ca07437586ea3b4cc2b9821303e2eb45d98bb112d1355e5d88d56975f282ca4b8d80941717542e88dae86eb3b4c50583751af661b2505ced306ea6084b9c8bb114162eca1bacbe7156e2ebc5f285cf06e9487e90f93292602496a414c581105164ee95f905b03ee4722359c6b32bd15db65e884c11791525e2e98db09637150458d4b978cda5db2505c54b12d224945cb896f141506560ca977f08cd4cd6954923305464592624d335292d25ee6288ac9185625ec62459398fb2152a6a2c33906a23512bf5d7eb21f53ffe3ca8fff2fe95d8e2b2856d2ec6072a58ccb1921d5646e909807b21f5484690892a4b0cf00c48005211a5f24924908930125ed1c0eaca870295c715fc1cc46798cf22b8a60bcd5f182e3592bfcc6bd2b5d542ebfc840e9e77619c79d51b7a24a0a8c8db512385420aac8914b43860209ba58cd00b03ee42b257fcaff16322d0c5a3950b11b5644e0498b5a93df40ac4f78f74adfb1a2cc6d54418d1618fe11b863e97d35104b7e8be8b21f01bca90590d8a222a2a13bc2bd04ed61463db98509e4b0c8cb348f24af9f4fe4b4252c9a2de5f3c9645905893616f49b4450d99ba335c2868ce2b1cf1fcc3a2584787e6048a5a6c4c509762d32b16c3e92c594c0611593009c2b150470a4df78fe637da56ac36315a904a63f181289fab611c7ea41e185460782b38c7b72ce1113e29a844ea9570674a555477870e51da7a9c46f1ea559d62429674911f0a8c44758298eda639a681c7e930512e666818b98863f0c7c6af545b8992516aa96c2df2a5963d6322864710b563b6936815b02b2425a071c29101c60a3a936d15324da055c86958ddabd6552ac6dd6b9046e60be31f8eef04dd5aae197982e8313062416c46118c22126aaa5d3f907ea571cb554ce5aa963392c6bc23704dd1e5e3f6851b0f2d63460498c029c2700d403783589b03384cc0f8d80b187338c65d8333195d6266039806f0049603e3338442af370694bcd522b831613da14ec29d245529be1fa8429078d29ae9398ce0947b603c5358a6f066228f24f3c9e719c1533ea679886b12b4fe4a0c588f898a12ec6e95887836a047a905c1b52b8d37762848ddc9397482c4e592a0b0fb0054b3ed6770ade59f2c35d6a9081d619e1b2828cb0c7013c1f49706835f06bc0b14da19b4217446d14deb8fda11946f5524fa48e0f3c927558fab1e0a3a359c28d0d660ca22f6c7890f1a17b2adbc8b91439510eadb8066a883621c5ec4d4db0c64b0c8d3829f24bd0cde6a68b5b066e2c4270bd4432882143c2898e16b0c7618c15582a32471618e8a582a122d95f3e151923a9a5f004c0e647278fbe1c9a65ccb251b1214246c64209861a082262acdcd18aa3712634ccad19720cc45724c1b865a2aa2239cbdd04661ac423941838316060c0b14c19ad5259a420742dd85920b2c16e804503312d2e6978c1916960c2c19e8d2e93cf5f3c63449b39b6a0d3c597423393ce08cc4d98c1a93cf26cc4f38232a83b07aca0e94789c2b38543ec87e31c3102c605680b0b0b332ec58b83351a51614e9fa90c0960f0cb45834cc199824ec26b6cd6d1a9d61463dc85bca0f311a483c5749a632047a6b7cd6f0611383626384b91c19390611e81df07b20f5c72054b7994621f45c153c9a85a4f226f5d4b7096101ae035828c9adb0d045924d01ab2e55749c74c83990634046f58d6c86e70ccc1b955b9b0f25c7aad8d8512e910c7e6b285011ac50b760cc831f2dbd044e08982dca22f055488b4d7798ca09b26a3ceb504d92fb6ad88bec983330646ad4d2b9a5635dc1968d4697b356e45ec5851b0a211f423f92a8b0a34b0c24492a0b0835b149c78308b05b043425887078f6e1c1ac0cccbd128a33b2358d6a901ce1ac2ba4d2bd2592120c95146b1864a0c8c358976aae771744339562f8ba23cfa144c28906464c3cba447078f7e1f1c38355e98522041c08f555daaba039a629cc531b515576b5493b081cb0394c354cfb97be0cf45d14c7fad5214aa5d2cc7f174a074c67d54bda542470c94d92a5246657a494f54b78f7e1f1c3e58706951f2a3c1484c53959a314a971cc650dd64dda773cee71de54b5e6468a811a2237346e5887d178d2dbeab9973a84cb09945b7519b8502625c3df8324a1e73594a5b8b3a83230644313509f96fe2a941988b80a0f755742b84f75b0ce4b8c8cd84772301387e83d962f25ae0f5497c46118c220c747ba8cbe99672fbc70f8ce095f3) (q (ReplayFast.packedGroup 6 0x42c27dac6030b2a3ed285ec79b0f32180c2ca92929ba314d42998dd0a103581ca999946a0ef2944600806116bd415e98d8f56951f0bec0d98a8ea08701d4c6d502780ea09aa7e6c0752df92a460d28a9085bb0b74547467b8ad215949f5462f8fd616243c4862f0cf63f348584fff81923fce01a98809e87639ccae93309e370fa4a6f4e1f9cae048a21fc0a332f110f621f843c9c3301d41374e0d85f60dba6f9cbad143936a60d987f92dcd2fae34e80d320852f9ea578200941b02949ef8a0d105d2f965f287e317d52f965f287dd17cd3616a4381ee97e343ec1ec901a84bb2fc412e8b5e9b03178c8cc4d7b8bfa083a549c53b15252fa601896d12a490e0e1c194e6911332046ae92e11ac116b62fa86370be216b43f4849b0f121d02311c5811112222c44393bd0ac6257431185c10d912f665f48bd89aaf4ce405f4d098b5e0f9ca744c9d8f764d32629c49b059637ca070d42301c20482566cc531b522b347064c8397360882351c77d0c55088611182210156339a13dc6a304f6076442a4c6985465ca2633c24503da558211ac23529ca30ce03a8c0e983b0fccc5c4077802a006c03b4c15809202d25dfc3d9177d303e345823716852efe1e59076976360749654b19af862c641168ff3240d2ebe90f9326975705543b14b838ba63862597d06325520f6c9664b27aeb64182590cb2118ce443a590d16d21d2055c95e4527a84a149a57fc5fb15a52b463d6975295972b2c6c2835116411e9e3d397a6810f0b240438198959f30046208c0f062e3072065c0cb18652b0e0aa90fa957f01f403d921a8d5b12a42db86ad0e1926c6bd68ffe8f43349caad46e999ba14341e2d509197501d606491e500e90f06083812084b31e9c39241b185aa53b4a7e4075819257ac064807483271fb43ca416f8e86360c374407582460ea403a40c7958a50945dd4075819201d403683c1018e62e49c040c7878201d40d881930602031c218816f2ac6571cb1f8d8082df0964180837d036201b4ab181c70392571c00a97d12d4226446c440c78326096418382fb0602031c1e0807503620f14bed94e50392571c9fc816f0aca5a321e2c259060e0bec18081b100da0f1239dcabf17050f16ab181c703925584ae393f9002a15a43599499158636a44c88bdb2e850dd6ae68e032ce50c9e2d983c483270f0403a81b100da571c08f93f902160c9c218970906ea645c3f99563038e072499e97771eae004c2b38f4d03265b721bac309056e0ac41ba93852fb641d48138e1f02aa121cc328b4886eb3624568956c864f047c08593f92b8e0dd4c8b9563038e072499e97771eae004c2b385691e9a088caf4832686eb0b7c18482b705621cec9c297db06ea26c43d08d53159e0d14c3049b1975e4204abb92eb23460f3c0aa8afe86eb10441ba473b976e36a45688baf2aee2c9a21bcbdb165a03bc5c443c180ea10dc21683c11362031c180806d060a271469381b12b8e4fe4a4c82df26b60adc0098991081a1cea4d8c07527020f06216843700ea06c41e080c706020b7c15b95c727f2552c2b797632932264439dc4f72b710f062168075036207242b2954a80eb032403a83c100da62e41808305046e089c0d880b703820adc15895212b8e047c00f966904623c6c98c873b13624a0c4c88bdb1aad26c63cd8d088e7701b405b8d7b2ada2f6a1e0c1b104aa01d403682372b8e047ca7781070216097c1848231165e10c43f98c1507821ce44c88db7178e335c6468d111b8a633cb4743c180da06c4a7795c7023e041c08583090fe6305408483c127f21acc191962705be02dc5d88eb1286a004c01398c92c2e1db4bb489b115321cea4d8cbab13622eee6348b07977e0d045834babafb62eac5dd4bb19b0238ba597c1b1023e08c49fc810702161acca77825f06120954b1395c700ea01b411b8b2e975735ecc9d917f28cd2cbe191843d165e51447198d2330be1ce400994991762109c4c8960b0f3608cc66b994525912cbe21e832305be2eac39b8eb10b2a59343988013165e583c20e990526592cbe27b852530f242f482b971f1a822cbc23485d326452eae7ab91990a5a08ccad8873bafb6362203ac73b085a10dc03a81b104aa0c0417b830500da08dc16f81c1056e5484ae394ef003e08c4ba483f7175626445a28c1509c21e6c3fe4bab9756373464e8c83303e12fc6e2473b80ea06c412a842d086e01b411b82df04be031cae3811f27f2041c0858309239663742c68f430e763054bfa9756a39715942b6856f039a5264009840d09ee1494c3c971f08d265b28dac03f0cf1381ea2c96e49b430af45c644f3811213cc0224d6da36a2dea1dfc3c129120efa597cd6d198d2cb655c8aad165e17445964d09ac264bc45854cfb8bfa2b4a5edcbdb1c0e3682605d78b2e5a302a0e7c28d051e00540e74b279aa2342459398311b452eee5c18ba7155a2ee414c8bba91ef23dc9c54ab199f62ac28dacbc517265cc45e44ed381121032279c4f3081d303617682e318193056a4c97b12d4127464e882b88c071594301431bacf63052043c08706365504b6f4dafad2603ca6abced31b5e355a81fc2a325993c6eb07931899d70bec99987b71e89328e5c78ca325f2160497b4ca38af615f497d4b6796ce460a5dfd7e716292d9e15592fa95a7160431593bf272510ee219843a9587) (ReplayFast.packedGroup 6 0x178c6a18caf16761cac402950d1faa40d459c853316121d5c8bd8cf906b626dc17b93b3166e113cc3b517b8fca0d6c17486f12b9e28727eacb17181235042f18d43195e2cec39581a30c2e4c7439fc2f330ed178e05b89b7100a5434b5585e30c6e18c460796788bc72c5c05b873f100a54344db98770bc6256a39fc8052a1a26dc36d96ab0e7e61248e58fd526b11cfe3f486db0c6e18c4607873e98132c5c4db88052a1a5aac31a8c09167e1b6c8cc984917ee472c8bd8fd589fe595416f8e53928a43ca604d6ab162e068c4db87e104ae2b6cc3b80a305e628441bc8061116e22bc5928929274e10ac21a8b3321e66314ade94b3097e33e40e898bb166d2fde36d8bf68bc72c5c0d180b70b7e0b7c4db88052a1a303c6048d412d9627745998e5321e6111c2f18cae9ca7192c56d8b170e5610a47ea8b3e981302dc4db8c0f162e068c2df82df100a5434b558c091a861f841bc88b3116e0bdc4b7892915fa1bc439286b71ca61e6c87984ff0a913f56402950d136e5aac36d8369060a64544ad87430dfa18dc3188fd48e571924599872b08522c942638a98a2a31c3c335987727520bcc50e90d191663cf6435806104051cae38787ad0fca19acc3b93a905e61cacb2f8a1c995f350c33581a7100a5434b55987727520bcc3c389692a4e25145998b37164a13fc11b95392b0926dec2c89b716120cb457349b786620d0465745ab865e0c446a1432f8b560cbc87945ab900a543458b8d29066a32ec36d85ad032626dc99b85aa936f2c5c6948335197620144db950c8b5b08dcb5545abad562014a868b171a520cd465d86db0b5a16ac6a745ad846e36022d5c8052a1a2c5c694833519761b6cb5583c90b560c144ad8f3d0b590cbe402950d162e15043f48d29066a32ec36d96ab046e308a188cb171a5243ccb55832f062261da828c0a30dd90c460368a730fbe0cd465d81a104ae320405186ed1a9e10ac6ae86550622056c2a48921124e4e9c68285a5018607446ba81f303ee62ecb6946ed8fbe132403093b48623195405187df06ba14c4060952b105e341418888e7124e1ecca80877f0dda0eacac9978e865f01d482886b70e1e4ea46a090f313c2278c402950d2d560cbc53982370f3613fcb638f970c8a191c2c087470d722a62828c70f2752350403a8a730f7f43ccbcb98a6896335740528d410c922014a86875d1ac61d243df87dd162e0674694812d0f3613fc54c84b10de21bbc67c8d61022e2df4c4344b18a660d74a10893501fa23646318989089212c46b04f3180ea29ca729c2df086a10bc5928b3300c202945088b3f181226da402c8052fc62c5a402c3492f491c1ea019953100912b638384ac96c7123c729429b8536034cb3a49d3855257c2430c3d92c950db62708990806f0fbc01b428b85f20db204cc9d301324f3c1454099a1a249048a89051013202dc4e994c324c600d411396b527da534c932924d0af200c45b188609afb0e740f2c09b118102664e9915120a2530c9318035044e026491881e503ea4fb48de924d31c201341188239275647d41e4970483cb274c8a890512986498c01a93ed29a649342bc80311afa4eac0f2804f117e59049294d7d93a64fb4926803122a24144b5a926529a615e4113924107922186798839c83cb4d7c43089d327da4934a619263006a026491893ab009a013c8de9253079a07946be95eca4b300d49d55151846247d40148227248208dc9329259249a160c04d88c12c7a0e74931858d0d22454292cc9d327d9238e2d788e28517026409141c183860704109828b288d45461e483cf0be216bc9294f319182026c11891f49d5b06cca7a49d38572026604c8ead24c63cc44e9806d046e161a4e9c099181e274a756c9d324820264b59905121a23ab492683db0afe08d48fa822900f6454405b8c0ea2a3493486896b31f624142756d7b70131274eb5c8099813241444e98ead27da49341ec925e9d5b49048a889d30132414493290d1045e0554964924d0b062fa44b8800900fa01ec45e925923ea217c1188ead270255848de926325bf08e40fb9700a5934fb44e9c9d307524932941c2311265274e8a8924121a205549328297013241442c1882b24bd252e270968a905712141ec9808813349949208099045e434204cd2651296498c2bd92412b52493404c93cf046247d4868803101362304415409981324992415d15125065eea04cd1512b5249344a592630af600d492090d102aa274c4a4882b118a0264bc480b716c70f241e6988124a5274e8a88035248243440aa95a9249a00cc4a592631e624b240e58ac90ace060c7c689d319ce020c11149d3959215ec92091f513a601ec840965b17d21db42e9830116c54b269208155046247d43b19283890a497a4a5d2412946530c868822704624544017815523ea581c416894b2592160c94152c9acb619ac60e5283874e493204dc07b267e209c9de967f01360cf4ca3521d8bfa17ec90e508d9702423483983d721092e065c083d907b64ca25c0d2f907ba4bba454c8a9069e0d245c048a9954a0d0c5554877a762565a02ac05531990d5eb02830d10ee22a41ab525b873a25c4c33521f8066486e01890a6a28b4514bea9162a3cb1d6ca8151cb8f6e6632709c1a91c2545fe03a8446a21f0634a894d478462351a2f1c5e3261542c63c7878b0d4a))) (q (ReplayFast.packedGroup 6 0x89c11891752286429c0f28acf187e31f690f8d7c83cb429c118914322ea089c53691b1006a514c8d9857b07de0fa48c291a7231a487c0f29430959f00d49d5804f231a29b48d883cd187d02f601a9453236629b48d8857b0cd62b3c1e48c7d230a2b0c09f85671d9e02f48a1947f18ce44c42d08c8322c607d490f8f9a9907020c111806f0236046479940bd806a514c8d98a6d236215ec3358acf079231f48c28ac3279e320c00180bd22c64dec158822b0132596c186894326ce35ea05ecc83006a514c8d98a6d236215ec3358acf079231f48c28ac300da0b7c8ba822b2cb6250c9b39365047202f41334c83806a514c8d98a6d236215ec3358acf079231f48c285fd032208ac8ba4c7d87de2b3a61fd94123092b3e01a806d310246349ca80770cd629b48d89453236615ecca09185079a2b0c09f8567214e4bfc61a8c83045a450a561c2270462450c90f85fd032129b653683a7230929b634895a707e638cc0648077234e29b454cc3f31ffd29b61ca918d14ea0f2ca11919f1ae63e8a4e3c8bd10be00b42d0803f03ee5dec33598fd03c501ae0b6958f274201aa4dbc0412c4a57fa4c9c835088d256e5678c3e9263472c11949158fe21d02489c07504d9240e4e3826e911304ccac14753a7da38dc158809884eb1d4c13a9578900b00c4b7647bf82b21cfe245862f806603e49f283a08bdb163c31785ec8d5f160c351463789ae039a231c70308c518d6a3e95f68c6301d422042739b9e371c69d8d1104e637122d6c075323d16ae0d4944903525a14ad6989927f10f161e28cdc8ae3089c70c4509a5ca4bec23d918289631a6ca3b44a18b0a1b3a248cac323050b7635782dc86634d7423242cf8bfa4f4cb2d40df81be0b3c7ae8024865f07c42b7972286231a44165c58d2d5d0836004803b041a08e40f742c180ea119422f80772b8d07fe3db82cb1e7504569c68f00817b285c13540a7896e112c28084a128e10276402950d136e113c318835d06620cbc6a185ad017a0b7c17b987719f21bc404e8d5d0a6e029c6a093a90fba1924780937112a61d5c4b78d632dca40d4bcb40a7889e18c4198807514e602746ae89b7017a0bdc67c987705be06741978d432d56095c378807514e632046ba94b310fe220c44b883705820c3c05387df1aca10d4a798d4e813b0274227863106620cbc6a1842f062102764db844f0c620cc405e82f719f261dc16f85ad00ea29cc1978d43100a54346a093a90fba045464083690166199c31a8d4f072601846b287ed036a40d454c8ac11ac6131c2848903013a35844ba9673115a55fa08ac07510fa29ca05ec5ad089e18c4198807514e606741978d43100a543405e879b09fe04546a087dd30ee4ea424881ff1902192cc4f96c70b56353a248c44f0c620cc41978115275201d4c3b8d431a821f742d688052a1a02f43cd84ff14e606746ae8dff1ff212c46a741ff8922113c3188331065e04549d4807530ee35042d688052a1a02f43cd84ff2f5a29cc0ce8d432d5608c42b8945703fe40b40308d4f0c6e35747fc84b19aca12c40c94637889e18c4198987700ea29cc19788052a1a16b405e811527525aac2488d43033a5eb46a082310ae2515c3cd84ff03fe40b40308d4f0c6b113c3188331065e350c214831083ff074403a8a7300b6637ccc381ff1aba21bc49494a10b5710a46b2457180ea29cc63294551aba016ccc34491936e070cb554115ad56095c227863106622014a8680bd0b5a5ccc2d584351a9e01d4539987700c20cbc6a185d51532131c0da875b0fd651d4b5589b72ea2472c2178889022a0f040868dea817b16b4227863106620cbc6a188052a1a1adc54c85710c6a16ac198807514e6067421a93b3206a353c6a98d611ac61bbc22585091312244c48a890511f63414c0a84a5092612440bc8155079e02f231ac571100a543454c86b70b5a113c3188331065e350c6a087dd0c6a4ecc81a8d611ac615d428489890c92244c6ae896f08523e7c6a746359a821adc2278631066201d4539832f1a864ea43df45718ae2113c3188331065e350c67c88052a1a26dc54c86d70dbe16b4c3b94c70b5606d421a90351a9e358c26385d50a12240c6b0810d07824a3cc698dea8b57113c31883310b5515c6227863106620cbc6a18cf90de22014a8689b715321b7c35b85ad2d5635042b88d4f27521f741ae89931aca40d42148d631aba14cc3ab96b08ae31f74378807514e60d742e7945b098e3594391903512ea25cc4b78d63120e23644aa85330eae1424ac0857129e2624c49884491ac20fdc640864323ca0da4c164631936e2014a8686351a8618c4182895a8c635aac402950d136e18d46a183050c6e18c4b3c46359a5201d453686351a821f94402950d2d5631f469a82370e7e33e437882e9143a22cc4b78caf2d961c9469c86b708521e6cc5a90f2995f18d49a9473f8e1e18d49d48d290e7e31f469a8d2900ea29b431a8d41089e067cb658d39085261bc87989691a7931f6694807514da18d48a88d4097ef1f84179974e8c6b34a4402950d136e5aac31a8bf71a861f8403a8a6d089e067c12b987718fa0bcc1bc80a3116e284441b80612a3a34d40ad84351ca52fde1828bf70c6530260ac96da8aeb0d7428485748e571b6c6c09358889f113c2f1c075145d15d63ab85330ae9113e58b8c091a82) (q (ReplayFast.packedGroup 6 0x3a7c8b68f91286222f404b85f90bf650b48b44313a1320afc8b2803100860adc05e82b1228e1a7414b83c907e645c48b6956d16b90afead48043808609f61d49164812f0e1c7514043a13209f489b902500520adc05e82b1228e1a7430d82972b22025c18a831300f6160474e8ea115f23ec405d80b900f616041c285fd00521a740df8971270e2fa40c888bd0ee6057cc7a936710965c5c9d38813125e54542d28043057d09f684c902500520adc05e82b1228e1a7430d8581052e081413e928322ca564404b8231282e45a42fd807d1f4602ec26c93871bf62fa226cc3c907b613648b84fa39f622be61ec916c84fb0c2c04b928322c9025e84c902500520adc05e82b1228e1a7474e8ea10c360a5c1ca95911faa22f44638887105a09f400680d7012e0364a9280b9017653e230dc2b7017a16041588297044e3d7457c9147037e1a749419165070a3e8c8b894a30b1a4094348916d2ada5c4c1ec984d117a230c387893b0bde1b3c2cc861b10b53e8e57c82b71eba4a0c8b290991f463f56ab693fa9f472be414b82b7017a3d741589147037e1a7440391250b424a0c8b283850b0222f4461885b1276186cab684a095f3089c1178933213608bc15b80bd05622be434e909495f308bc1588af921293e7e367948113012be615b80bd045e2be47cdc48321412be61178af9056e02f43bc8581052e1b3c4b288c52e26428257cc22f044e2be485194a320012be67ae8807044e5c0c49982b7017a1de411782972002424409f85a10ace15a4041822728fe5c0c1118f9b15f25dac7c84f9b870a089c2c086cf12ba2594b4e88c5000a25e27aec6172ee208ac11790929e7740c4827908f1c4e41c2799d2d110fd26569d3889513293b3e93f81f523b13afe601834f18a1394e1148ac89c6f4e0476d873c9c3f192c1214bd78fba2f5a12cc79f04b137c63f58c229bd715bc14281f09ab315dc9498df10f31350e03d8583070a17f40a7814b00524e1c0c889711f621f5c45e80b926ce5c5c325867712b205f4067803d32853506069869d2d9d020615580d30d3a020269ec2b1276134e62a6878f0a5933e6341844689e3063427847cb8f8e1f2a444c757111133ae2c193c690c300b44304a8f86022a3a657c1b319d52d0e3f68b4283ff1f1c0ff4037819200da3a9c3e90ea505c676d8e1e80a301440b840ad815a62ba143c13d050d319e0d380752f3504a60d28128940f15ec5034c49a93e5af20c8c583032113c60bf84f08f971f2cb384c19a6ea3062238c46908e1136e3a7850309b519e62428583309619e261fcc4931852ed6804959496871d74bfb47b386be1f5437887b2959f1f743eb8db4915322a45da8b8b06822af2563d8ed24da436c0aa915c958736542818d8c938f094c56446a38d461f7c3f08d548d4736c43f38d588b0f601cca243d587aa1f943ed8de687ab359c3eb8d6a83cb00bc1ce88c7108e07945f4427b805e652c0aa81e5801a03ca05ec5872366429c05e822f22e902f661f9131017a40cc8d38ac703ca46141ec85872366160c853839d118e208c4308ac3138e46c49c0937b187e44c405e9033234e2b1c0f2918507b2161c8d98583214e0e74463882310c2458c56189c723624e04158935b00262b3c8a1827b0bf217ec1119195325a103a13dcc3f226202f481991a7158e07948c283d90b0e46cc2c190a7073a231c411886122c62b0c4e391b127020ac404c829726b6004c567914311824ef441688bd110e231401f81bb070a0f5435191ad18ce09ec8cf8b432d1246543099710968702dc5a14c6787b222424e3c1e5230a469c05e903307b22b1c2c391b30b060e745618c3f226207dc4e380b70bb52b0e0f29185234e02f481983d90b0e46cc2c182270462450c56190a6987f201c8a18acf8b0e46cc0f29185234e02f481983d90b06429c1168ac2958f079490d9184958731f48ba4a6d83ee58d2448c5832c69201e1188c6680ff58cc03f874b28411d4e20d972a8bb70f6c2bf85da8b0f429c05e812303ca461405e90330b0e46c4b1e88c7105a00b416f96b926f6303c11a80b70ea5161e05e823707aa3b3c2c381228ea75fcc8a141e583ca0fb4b0481e583ca56a481941e583ca5edc8d941e5926646c485395510af600a416f859700724fb41188753052e4dec8a181bf061a01ecb0285fd10f221ec46896d9231a0e1c020859f2bfe203c42c8ebf03c9176e9db80091f610f561ea9143214e1a2c8d980bd20660ea48c2866b12fe0f6c40343d58752461405e90330d2246c41ed802d07aa19ac1188c672ef644c21eac8070d1646cc05e90330cd607e40fb857b22c644c444882312382450c8c683d51586461401c85db3281224634591b3017a40cc335893318ce46148a183db12fe429a403c6912361176e0de945312661d4c8d99175044e17f42bd830d214e502c014807b10f24cfc43d88d107c646348d383870082167c44895ff100e21640f2d19f092a033434a9422817b29b48d88ecf006a514c8d980bd0192079409f893304d609bc2b38569230a08e456383c907d2469c8c690a7286222f445f936726d64d7cb8b914328fe319c89885dd300a176c24a919f22c60deca4c4ac783ca24cc8c280bd14da46c401a94532366032413793cf3102637c180918d22623bbc8b183cd03ea2b1a0f2ca6d236200d4a2991b30af6) (ReplayFast.packedGroup 6 0x1e490a90c100664fec0aa8ee280f3034c113830d03c243f488a803301ee160c41e884326ce230c6bd839f00f20f2cb16910283c3034c01781552c0a55f407c40818412089c619800305620adc14b8231050e020404c81bf01a60784106d0ef25524b3c904802f27f601ec1c288bd118e1ffc42394ac83c3034c0f0820d242a09a487e420da43a00cc2c18979117a231c4609367108e4ef407c862b02aa0cf4c29910683c348a48909313061a399443c93f48103082411882271866000c158829703c208342c282bf01a60c4c3bc8321061a0204bc09105111a055442286c6864342fc0aa8abf10090c4e2c280331a810afe2c283130ef20afc57f91ee8627495c867807d02aa201215fc77919f5083610690c5249647b401781550b021de4840420d8d3a083490990b90b021de4732969e841b4c0404092da83c30afc87192a7246647fc94e802f0b0248040df80d30d3a01ec1c480f7107a4d9c0f0994310b6470c2cc820c857f016c0199393117a231c9b68847105a14bc91f90c3246e47ac9008ad32c0e5a04b44814f27e24f7cbc195c2850f55b415f82870066123cc5b88631a3e5e8c04c42bf890e121404c921521fa09a497d4287a48e4bbc96c8081241d0886beb92af07964b02104c2bf006a072c2b382f728de30cc00182b1056e0b7c03a8301060a046408d97031c320884104828728fe020c1118313325a339c5fc92ff10e50a1e70c82670cba240c75a8183050e0272104c3011c32099c32e811b006a072c2b382f728de30cc15b820900de10d41ac83131d6a0a1c6f8833a86275c0ca3f8c828443099c32e8075006a5c0c0e585690ace1594a37805b079262049ca807712be3ad431e8693044264b45fc832109361c34320844912f6413453b943d0baa080c4378837017e055476c42bf806a072c2b3893305ee51bca518c3300060ac415b82972ada0c4c03a8301060a08d465197031c32099c15f92a1254a4aa438d8c5c862b032411a4313856e0ac400194a312665c0cab680350396159c6198ca305ee51bc14b807506020c1470c8267046a0afcbee92a1254a4aa4a3f8c832c610afe32e98092896052406680d301563ad48618c8325fd08d61e498811395082603680350396159c17b946f18660adc9d5830100925c0c7c889030c7a2fe4b9241ed984e018451e40d99ef6276206bc57d0625000e1d480031866429415b80bd008646bc2be82352062460ca62807501ae08c40f6912f0b4207dc92d9429117a19ac42f96eb04d5035e61982350086000ca629031056e46bc1588297017a460c01480d7316e276206bc0bd0afa460c8a0807b22e608a48a7830d1d963b1c45e88c7117e4d9c44382bf10464d7c10497810ab618042ff82390016035c06c831504da19ac2eb974b0e2e1c44a834315a2e6453c8a0830d017a22f444396ef233a08a49b393f52326231c455836b06a60d540a4815b0eda182c8d543138ef612247cf430395524f045874235ab52010c00182b7017a0ac414b96b3234a453c8d791830d3a1c6c1eb98b727e600c48524043862608d42c68687008508d618986870b1a0c0c17c8237046a51b4b7e863b1e990c4e18295570d220c140018313183a40c2189c0030b1a515c89785ef0b5e462c02383870b320f2415b80bd0562453c34e81bf1d963b1c8d2829707da460c2c298b72e2600b4c2688bd11861c4c38c936b10b624ec1da83b70d9e193424e874d245e24d405288ed082e0fe485287ff01760364a1040438bde08dca27400581924e54b164003856e02f4189829700861de4002847709b2120c001861b0562452c18a830f227913662c086cf29024fea23bc2b1212a0c4c15b80bd008611dc8498f9b260111de158830f00050c4e1d480030086186c15b80bd05620a5c189830fad1664b41189416800b0adc05e80430ef2186c2c082b10abe1a7484a862b1292231400293fb061d001615b80bd05621a74002830f87524522002c2b7017a0ac434e830e80070adc05e80430ef2186c2c082b10752000c2af869d0c5642548a4894900622314187897880070ea415b80bd00861de430d8581052e000c367896512c223149de862b0bf642749fd91788007185c1d482b7017a010c3bc800309fe12240b5879b21ee2d02001c3a9056e02f4001800522f1025e0fb965280070ea415b80bd00063e6c84d40038752186c15b80bd0b02010c3bc85fb0c56250c15893510826000c17b8477027e39cca3793d709b245248939177037e025a26cc0310906461c9c344778752010c30d82b7017a0ac414b82310626120c8a5831522790c4e8a483152271000e1d4861b056e02f402182b105be000c8a4830f8906452a001c2970b021de42fd862b128e24ec364870f129223141c481bf062a1d1c2cc8003100e001c187901f0b4240ba187c30f2c7a1684893430fafbe4602003c58d1429000e3bc85812272000c92d831307925522002c483231d000e7489133227644e41c2869d037e1de42c085fb26fe188c3a38943128e166c2ce936d12761b3c36484770e2e171c2e085c5140e000c002800708025e041af830f126e318a18ac7790b0217f4ca38943057f4d9c44382be862745348c8913f061a2c0a15fc69d2cc1010e15b80bd0562451c34e81bf0b020a5c84c8043006a0afc8b280312b2245bc18993ab0092013c0269167224a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a219cc7790d3a123c25084d91da2258419c93bd26fe4044b45894b09ae115c809441786aa650404b80791866000c15b908f20c241c4a4686c71086230c9c94355986601e41aa90610792000c15882b7291a0ea479d435587520adc03c835520c6025c1e480031c5a41621aac3c9012e01e4001829706aa105c34e85810ef203641d4900d02aa08bc0688357091a40f483685a3929618ec83340d98066123c06c441786aa0f24001809701a601e415b8297082d15762429084882f40740aa822f075241cc20b90470b061cfc5f4908900fa252c83e43558006025c0698079056e0a5c2ae8355203a00bc0aa80f91086230c9fd83a920e50d5615b80790aba025c00182970b021de406883548abb0ea481543558ef2160415b8079056227a41e4809700060a5c98086cf12ca23145b1900d25064012068c02f02aa2faa04bc0791866000c15882b7052e1a5c04b904907520d5404c409781a2025c1e482b1328216342ae85a30b5e493a2d1c3050be515761e483d907a6238c92140d187520344001802b0d2e0ac415b809924661c5c38c40d1800600ac15882b701321a5c2c080970b1a30cc14b82df091e0e7c461890d01a221cc2ae85af247220ac26884cd02921c3c2a085ef0be61784ca2852d2475157678b8f19091e00ac2c0839f1186243445e936b0b7e48d402083b32be619442ae85a32b2260e406c87730ede3da449a882b099a24a433c819d0a9121ce00182b1056e0264247802b0d2e16041cf88bd01a223049de88c312764dac14b877901b2157443995f30c02431a439c29700060ac415b80990d2e1de4a41870f012e20a62c685af0d970f9c2f940d185620adc04c8003091e00ac34b8581073e231c42382970d9620ac4c7984f019a20a486182b1000600ac3658297056e026434b8581105619e4c27848f073e231c423898f019a20a478b819d016e034429a80970b7e0b7c05c809323aa350c34891eb04620c4c17a8c109053125415882b70132000c2478697052e1de40aa80d90d2a508c86446cb8562000c365882902aa432a414c2b124711b2e15882b70132000c24786970b020a5cc044697856230cc92e8c330562025c34b858b24951a5e15882b701321614001807918660ac482782970d2d025e15882b7013201e46198003052e025c930904f0afa0ea4925925d0d2f182c415409787520ac415b80990d2e1de40018297012e492424790cd045e09a204bc2b1056e026434b80791866000c14b809706ab412c247877906aa09a4803409785620adc04c80970d961c6c92346cb852e0ac400182b701321a5c3bc80970d96491a38cc7790b02431411790810c7647b418792448d97121c3658965108a03d438bc1552189025e34b82b1056e0264001848f00560a5c1ed85810ef2520c38d871707b60e7c4638823012e46e238bc3db05620adc04c8003052e1a5c3bc94830e36201c8f8822b19f51a5e15882b7013201e46198003052e48fc78c923d20923c5c1d492330e2e48e424783db005616041cf88c3121a24ec3b9871b1056584426a855d0d2e56647e18b9712411c5e00180790562412415b8099247a0a5c1ed94830e3648e2388c48700563502364c8a718d1193641e80f08c7b221c634463b845e17ec03e93db2a66652a312c3db03ee5dea0acc62502b2055488c4625a1da055c963462381a658a230dc84701e1182e91f8155219d1806117808088ef123423b82970eee2fac5989233218a412c117882900c22af22ffc30d244d175e5f68bc28b8b17140ac815721d5171688b92c48b3b2ebc95f459b81aa23da2afc69d293911de01784768a5f16bc2c69356893b28c45148a35147628dc9b08a3286430c848744477805600cc806443f9d4a264220bc58318f90fe6136831304a10ed60d6816286ab401c117904e86a7026486e92a8867716042c292a6864344543bc9112862708c413742bf80ea6204701895e850f38542a44221833e57f2106ccf523a63184245932481031de42c097fc80f30ea410480810562083460c803500060adc03c82870602046c110808501123e42143c23d090a077a110d56d13220884012804f0e5e380c0b580e4844356b404e420d8462082203cc079041a088487182b1218600d400183051c5a0f24aab831484430824619820d00f20204113803500b6000c15882b7050e0afc9538e2d0442653418a42bf80060ac4619805b0412089c03c820d050e00bc14b82bf23fe4fec46388470a5d0afe00180d30b020324001802f052e0c0407b883d10824d9c9de97171fba4f32143c02f246648fc8f593fb0ec64fc467d88bd118e053cae19367105a228cb8b843f2c71083603c8209044e00d400182b1052e08342c08779050e4c0415f802f02aa420215fc5fd052e4314865803301920afca4186250e3619ac60e90cc857f0f241e59881218d0a1e3bc8227050e42e418990b4850f1de42c0802f02aa2fac8f6826989b2157c569420d80f200d46198003056208348f99221242642fc0aa8e2707920f2c9d5804f2431083603c82091866000c1588297041a4d2c867803330e5083601a815503c2492c92e8585019260241e483cb310249420f0c155005e034c34e830d27b203e203cc20901020ac4619822700060adc14b8099037e034c106807924524484186802f02aa03e441e9367110e6224a05407981a6) (ReplayFast.packedGroup 6 0x1634a6185bf000e3b248189183214a0e148b9814d02b6054c8d58069017208c4348914101ae469406c80bd316e276445e936b01f244bc01f994301ba14bc8c540f980064fb4003918329861634852869101ae51440138ec922e6056c8d580d9316e02f44ec88bd110e4e04118914100226334b4c82bb04f2453a06ed14122e63b2c76385dd300a1254080919d131a05f442b895901ba19cc138830d054232d206cc58d00061ce41584069800e000c9c0806901a308c48a04069800e000c852917327da460ca6190311d9205249c0822728a2009c034912f007e46941ec89172c7101a6001945100224e042c685b1221253ac3e1825504a6093429e8a2a800f000ca28802727da530c003806904e2034435b80f90942036207cc2a302aa12445f880f881a303440018159298657ac15bc58d0e7206fc158d4930f9a271485841bf80061ce4a6195eb00e31a04347807081b35234830406980d2182c00194c32bd6514400a858d02b2025c068d2cf02aa448204bc1ff0d5603143c7878b09364c34b7b4069800e000c9c0822728a2005400893ed0b1a530c243806902aa1244155860b20362fc4b8985852cfa22f4a25984f26ce0034885816d27621ad4164830b046242fcb54820f08ce17e4b6a97a080d3001c0019451004e005400893ed2986121c2df82df0c1641847b78f6b254e43b4593833b2cfa0e14b89814f0296473c45e81bb007e46d404780b90ffe1a4406780eb01aa05f495c88b712b205b41b88673102e330a003d11302aa4b02001c297056e000c619809701a60ce4003806906aa03440aa833d18d22234422898f064103460a880d100d2000c61981bf07524b54976848701b243ea0dfc3a9067201041c3815101a201a4001802b012e034c0df8c3305620a5c20b90fb323601f418792da86ab0ea40a880d100d2001c00183390056025c06981bf18660ac414b849121f60d54187880725b6475c1c4807d007e105e76f8357890e4bb21aad213061a1b2411497ea82a3115c03440f9891e1614b3340d7879217c42d7975c81a30a5c0018097067201a42c080070ef200ac1d48477052e0adc0018097000e01a419c85810ef21c442c080d121e901e66198079052e000c04b8339000e01a41d482b71946035c97b862325d90366001800702aa01a419c802b012e034c0df8c33052e07842af80f924260aec421961f0dd64b6c8eb838900fa00fc40540d781ae0554069848f0c5d035e34e802b01a6447487d848f07b6035c23a839f06aa054445e877529ee18f203ccc33056e0ea4651809700d21a74003833900f2000c14b877901a24e1406c90f50c4643e2068c77902aa08bc06883570c763b44243820d13224b644a5920e86ab0f6c06c435380ea0c4a0ebc22b045e4302034c0030672075c03480070056025c15882b7052e0ea406990fd02aa08bc078883d10824d9c4139605242a0c3cb0a92dc85a34fe419141d780d230cc15b83a925f501a60018339012e034c61982b7052e01a499598b707b2265a034c395067201e415b806907920f645c097ef01ef163447140698b06000c04b80d3052e5804001809701a60a5c2c1944b056e0ce4003802b133a231c42380f102aa218a003c2b7000e0ea400182b1052e01a4ab6835280d30adc00383a925520ce41ec92c2800f0ce40018097052e0ea420b800700d24a6c1e992a080d3001c1e48297000601e404b8339075230cc19d802b056e5f6c2d780f72a91001e14b8003012e0ce41d48c330676105c01582b706aa4a942c680070b5e03dc365400780d20fdc00382970006025c19c848d075230cc19d85a3082e00ac06981bf056e4a6c1c380412ada2fac76f877700f65a8c951888923fe252c2cd4069852e000c04b8339091a0ea420b80070056034c0df82b7253a0e2403e806925360104ab68ede80d30ea414b8003012e0ce42468c330676168c20b929d01a6001c01581bf071201f430d88e52d021a742fd88590ca2259c1aa8f51056e0eacab692a10d9e57dca4e8edf0ede1c4c3d9803f0b51001e1d482970006025c19c848d18660cec20b802b01a606fc15b8355254a03dc26c88871c9a001c4c792a0800f1634015883f10860b44034808f0d22001ca2b85af253647141c3880a80d30aec034806303ae00ecc6691c286ab0ea414b8003012e0ce420b83548b37166c94f45e183ee3a2a2d1c3a9067230cc15882b70abb4b04250d2a707b25f5a246cc3321da12342c58581012e000c19c802b056e0a5c07b88290b16128207bc0d30e1e55b431a80f689b320f4ab680f68943438c4f290e4891b0ea404b800300f21234bed8e2c891b0a5c001809706724a941aac62325410ce603c835532820ce482c82b720c6115e0018297012e105e06995f0867301e415b8003012e0d5420b833908ae65048399047091a00ccb27901c891b115c0aa901c88af650414b85810ef2115c0198477891e350222bc69d01a640f4186969720190ce620b83553282000c04b80d300f230cc15882b7052e0ce43cd84570b021de480b8ed120da05ac23b4457a0e642242c187be8673105c1aa99410006025c0698079056e0a5c19c90730b0640740aa855d0c5d0ce620b83553282025c03c8003052e1a742c08779067225743678487091e41aa19cc41706aa650404b807900060a5c44388f118d20ce480693b90b46)) (q (ReplayFast.packedGroup 6 0x25409141df82a245cc2c1866b12e222f4463885f104608f40ef9152847b00fc1138075012a45c496f826a841f122405e41ed8b2e04fa0a8c1512d6640920f0d88122cd0546bdb916500b608dc0a8812283bf21848b641d780ea4bfa0cbc1d7245208a4890418d8baa2fda0a8c15129c90616bc28c4482b31a0cbd7414d90a623fa09cc65d301d02de03a85ab088d019605b994100c903e61c4807d1d8902de03283ef2bd501e6378872680cb019411b970280cb5c0caf5806501f208f4b2e96f3046201e47858e7d1ece3fbc7608f2b00625e8a03cc185031a058c01a8231044e15fc09c803100f2053405b8f6c829b089c72a836506c6053474a8f2f1e2a05540fa90810eda309a0a6c30d029a3d1cbd18e98829b39541b2836703ea368209cce5506ca0d9c7308e5b1cb2397c15e830d03ea2e3203cce5506ce3bf477c8e8f1df60af40aa81f5154d01960328e4f0f7a1f143ca8e5506ca0d9c1b482311cc2396c7418e871cb21de41868ba480cb08c407c823d171e1ef43e287951caa0d941b1806502723fbc7b680791e8e07d48878c2680f301e41f84139806a089c09c8f0b1fea3d9c3bc8cfb1d8104e6018822706d20d8c05b8efd1e1e1de4064826d0cd618a44a488c5073a0f241e698811e0902de06485fd1caa1684018838503760d941b3836906c609b43358627059e06444a1869507920f349b3807731020532032c23d006203e45c787bd0f8a1e541138065016e04e47148a5d0bfa39049c341398062089c1b2836302723c2c7df8ff51ece1de48409387029207b209cc0311caa07443e7819706c6189433583f8816f2e3c3de87c50f2a089c72a836506c63fbc7228f6d1e1a0f6c0fb807b184e05245f44065971e089c72a80b7027205647f78ffb03ee01940ef4159806239540ac8f0b1fea54c47b3415983ee176a0a9c07507f1053614a8f552c0a3c8a09cc0311c52391452e85832a6903e61b4836300ea57ba06ec5fd032103663c5878f0d31035e400874481a31f9409c40978e06330204ac003270101c65548ab515664d8455b406980064fb2003c0710ab243ec9538003000e0344034924b2762031497d92e50d36460c97b9391108a2594b0892ec80d303440349213254e000c1868097254e01a4909830d00e2052404a9182812f2ff411490fa812b034c113934b00f600bc078883d26ce221cc44820e80e3460c0349213254e000c04b807101a20254925830d15c205549a5409580e203448c1800725ee000c06292fb19460252062c003018903468c192a700060a7c5b3924b018b3ac400a96e2812f43ec2488e5280e301a4001807125f61644af28eb127ee005404b82ff312a1b8a04bc76105a101c61859183254e001c97b80030afa0aac038924b012b025404b871b25d9025e67084ab05fe580a04ad1830006009c017934b038d01c6634888712ba588c9764069a5da000c953800725ee08c440393cf0392071cab191d720e2460c2488591004e2d9c01f81f707ba121ca214065807e0f7438d806510421782003c00327da01c40039381012a05ac04b823100d1025e97992a725f61e6c5b3877b15e901a600193ed00e2484c9c0809502d64a9c87d823d298641c4034800728a2009c008858d0e721f0c04b91d7249600fc069829f134e650c326409580e2000c9f6823d01b2000c9c0823100e2000c9f692a716ce4bec87d8069000e514401380150022530c909991b012a492c1ab81e0812b484c0de92a716ce41c4b3e91d7007e557497285090716035476f407180d2001c0019381044e530c038901b0462411403d8095211e16142478804812b01c400194c328a200540139381044e001c034901b046241148308095210e391415b409580f6122c7ed8805104a15542c29367041e423c185830d2dc6413a038c003298657ac04a87390f421ce40384095800602549f6855d316e000c9c08231012a01a4003822728a2009c06e809924524cac1ec80d6812b03140688003298657ac03480072702089ca288027002a03741188097259e4cacc5b8095016e1a4407c814d2f5a53bc1fc837d2cf629920a6c003029a2f7400194c32f9d053600194c3029a4fe41da414d80064e041189451002a0bec63f828c81f3000c3cd816b17ba0dec9fc82fb0d6503760019381046201a42478585018a000c0039381044e0374910807b10090376247858507b20792062c0d10006530caf58069000e4e041139451004e4fb48898bf1090a4d2411890bf01ae433c04b91210b0a0aac41540978006514400a81ff0b1a4e0411880972dc6031403a94db22b250643e8818b07f1035e069829f01e627fc41e85550aae572a068c069000e000ca28801127024fb42c694c32d3203448898bf1219e389c89087390f85034600194510022530c03480072702009c9f6858d01a102561ec848501ae018c004800b1b5e025206bc81f103a210c413990301e5034611380d701a2121445d88c7108e20b4b9080f281a35a6492e8e2701a21f0a06bd75d2382035a068c739265501a600190a527da001c9c0822728a2009c00a858d2986034405e80dd228201ec8b980690aaa03e4a05962110f1036634880d881f30c2c18696e3229d03760018e2481a3000ca6193ed2306001c9c0858d0b0a0344034d0a5044e460c03d869101ae2fa2003c00328a2009c00a938127da) (q (ReplayFast.packedGroup 6 0xf241e78e4b07b6169a1e7c3c91ffe00021d3d681269e33aa000cfb300020f241d38ff7079a169a1d3cfb300020f241d38e4b079e169eca08f98874f0e9c3408f9880031a5c72586a526d622f400083a70d65078e01880ba80031a5c72586a526d61b1c77a88bd1fee00040fa8f4b00d21aca000c6971c961a949b5893d0d8e3bd42d38ff70af61ad400d81bb0002234c40a887b11960e1c29a81e310ca176411c82bb0cd6409c1188f731d123c44b0285fd2cfe026442e830b0d2a0a5235ac6971c961a949b588bd0d691b1e34b8e4b0d4a4dac45e804d0d6b00dc359cf991fca50c474440018d2e392c352936b117a000401d803701763e62352c0350a6e14d41d9961d00763fdc1f993aa8d2f3a2429b853500820ecc9b588bd005202ec1d48f988d1f14dc29a8041079e0eca340c3f32aae14d47d98a751b160f2c7f2467da916094c99e44dd91ce243c20c87a909b919ee9ff9593036a1fcc23a98e28cf31ebc3d2867b0cf2359a33dc5371aba14c42178d648cf319e429b8d5d0a6210c46b246798a6e35742988d650852353c0b9817b14e654fc5d446639e661692328c0731ee1181695d8cde8b2f1f242ae4461ab0e1812199cd2b197a32c41998cee876f0edc2cb84250882197423046058c0a366a230d82b2efe1182326d4d1326518f60088019321d18ee50e97b52a2118d60d1988c8a3b384cc994375860a1132139c5ab2f9e00d40d497cf089a01d40b5948f05be147431a852107126204032837500065bcc4c8863b05f609ca31dd4c300ea30fc11a8d888c6b55acbe7462fa0ea189631283d7177d189631283d307a241ba312d06525a512e66af8d4f09723582311c10d16fa4e7230dc42907ce0fa4c6e46118cc60ce2306c8b310d601842e982028c170a148cd940d312d06360d1818c88af04340da841b083e0dd40cc427384e6335a088c6ff0cce4f9c1dd93770222115c48845bdaa7216f42fc46059aa229ecad78da281cb1ac407242bf8d1660ba032c065057d035e03280d68bf301946ac45f180ca3e422f7c0652e450cbe032832e81bf019406f45ed80ca17b22f0c0651f6912b603284ac8bb70194383405580ca01522dac065152516ce0328c52864f0194193408780ca021a16ec06505b916a60328c9c832b01940ca45a380ca18422cdc0652791165e0328a948af3019493a455f80ca5fa225ac0650969157603296de8aab0194691454780ca5d9229fc065293114f6032860c8a770194302450980ca585a26cc06515811286032867c893f01946bc449b80ca4fa2248c0652051123603295a089130194a15447780ca3f9a23ac0651d99063e032818e80a70194029446780ca16ca041c0650105115e0328dee882f019467943f180ca32fa1dbc06516890ed603289fc873b0194352438980ca257a1b4c06527850d9e032936286cb0194400436380ca1eea1acc0650e5d0d5e03286cc86ab019429f433b80ca14ea19cc065093506660328198864309342da430f945e2cfc599979516750b4603294a4859f0194b6286ff09e23f9a164d65932410af613886b700fd083e245820e856f0194bd889fc8563261c3808fb905fe01d470c98b331be048a065c54701950a36330959a84fb09a404c82ab229240841ed914c84d30a7c15080bc8047008c2e78ad084ab06740cf8f3084871b5c36f8576847701940d48f8484132f4c5c98ba1062e2e120f9c1b526e507969be96a881bb00c406e41e18906121405e41df8af2011a0eac0331f8506460d4835882a30aac3bc82688203055c0f240fb800619ec0e6407f80060ae2023c00329a5010e13e802d805a409403a804331be45b401a98a922ce0f240a89173100e44dc2fe90992ee200c4a188191117a19ac9b397170472576cc708ead04d9010e016902502a245cc2c19125008e2a6484c91670062010c07d839c808700b481280471532010c8b34047805a409401a807522e2011c1e483cd03c1011e8b8916d2132449403a802d204a00d4c549167008e16840dd815122e6160c1c2803100fe50c42fd807d117a216c3ff936b26da1a5406683b7300a63ac24a8e6d22d501fe0a891730b0600c41ce88c1277a231c41688bd10be4dac89285a1005a409474e8ea1008e0edc7968101045a01fa080d1372fca08c4b4d93cf03ea08248a9407fa6ce00c42d08583070a17f49e69717196e58e4b199943328e19b4337823b033a1bcc080807e81f722f49b585a7008e0edc24a807507e61a4403b8e3322da508cc02916a8177160c1ce4043879645b2016caf902a245cc2c1909912e223049de88c7105a22f49b6936b03be00b474e8ea1008645a42fd807d2d025a24675937f08022fa4052864901761f5c285812f0e9e057c425884f11ce243c409892f12aa5444a53849f2bfe19da021c15122e6160c84c897111824ef4463882d117a4dac9b381df005a0fdc0219125100e44dcb8b93cd2c72651c11c80a30c9603ec3eb94090486459c9d396831db9010e0a891730b0642644b888c1277a22f49b5936703be0e1474e8ea1037609548b8828d03e6454c04a80430462514489b80110bfa5c5c9e6967f328e34240ea864b0ea21f5c8b3885b26e21bcc2ee428d807e0544448917284ab00fc0a891730b0629b20efc15122e6077c4038f5c83bf44940ef827904aa45c213cc02d0c490956113805b047b) (ReplayFast.packedGroup 6 0x115e25689112bc10fee1fe93892c290fae299853102b61df428c42c985923942112c6090bda08921cfc3d70afe0e7a1f1c3d70afe52a4c7742c9859239ec29a85311cee12041f18e6900660fac73f857f07ae323c1cf43eb859239ec73b848107d60fcc1f38e21008239aa1f5ce7707c639a401982c91cf612041fd83eb099a39aa1fdce7707c639a41648e7b090214d42988e2107b2367c9058d9a87d76534737820b07d63a121f1c2c91cf6120400095fb0b26388402096bb1cd50b2616483a91cd10b2616484851ced0b2600083e31cd200cc1fd8e2108ae39ac28a8e850f220b2473f855b879a14ba164c58f0d0a0fccbff82c88a5f1a047d645158b0614541e483f3073e1a0473f45159cee13361e58d8888af39a4c3185370a62115c742820b1cde1d4c20d85b71bda132eae4854d0671115e000879128810b2634282c913b6181c19d43fb87c639a429a853107f639ac73b83d9099a2434461961b1302160c73f8e850d0a14ba1f1c001324657ec1f18e211cd60fee0208e7680030ea400043ed87920f641e58e431c6a106c2d784e9031d016629b85350a620f2c2668909121a4dac46186b4800301640008e68841723241fd4001800201647e68e851cc61de429985310416371c6e790351b91082e02c86cd00010166000820b0b02156c1f6803131f21a5c02c8fb7074314c422b8dc880b3156c1f680010416160434b80590742158475743a1806216041d088c3123a145475e40598002082c02c855b09960fb22b0c5330b75132e01885810742230c48e8515121a22f49b585330ac2132c2ddc4e11b8d132e29a85311fae132c7f4859f1c7e0f64266459f95320324c6f8fa907723bb22b5c0c931bd1586018858107421a5c46093bd118624ec2b086011eb115861558f5887db0fb42b0855b0ad515862ad85611efe115e29b85351b8a115c6db456b8a6237222b0c55b0002082c29b968111c2247428a805932823e2c29985311b8e372428d8dcf0ef23d422adc0590002156c2b0848732823a9a2b0d9411f0d156e241848f1d71134e29a85311ba50ee629b8535077104c603e85370a6604c435940418a6e14d429883d3008257d41d9420b9f9a082c7ca83ed80b26502105c0591f9a00042c280311fc2120c36586971fe23f1410581bd837a3eba105c001090614d429883cb191e27620dec537329a106c72383d91b2d01667e68059037a3e5401885d91f5e3f841e48fcd0002120c36589d91fe222f41f9936b0dc506f67e680010a6a0f8c1f683ef1f5e3fc4723857d0ad601a47a44059875200041e485370a6a01641f983e7037a3e1c7188f7900820ecc46988cf119a21ec48688df2d023dfc105846d08fe64647c18f8b01ce252c78f8f032c0a3d42105c5350a6213320dec05907ce00042c083c90a6614c401886cf0176641c461891d037a3e947ce84830da214542148fa909c237620dec3c9006202ec46093bd117a4dac0008581320e1b3c02c83f30d8e089c29b853507660ec434780090ab638e471e8be9270e158424181490eda38fc36884292f79016600085810d8e089c1e485370a6614d429880591f1e00c436785d90176641c7d588bd11823f049b593bd0762156c2b08fe93222138437986d080b30f2400080590062176405d86cb31fe22f202cc001079214d429880591c620fa47bc8f872c3a1c6c3884059805200042c086c7079214dc29a80591ef20e1cb0e859f0ad601044698f3910f608c40018f511e0658140de85fd00f659fc78f9477001e0c2c34a80cd0525016600083c90d8e1a7429b85350a623e1c38d80590e86134c484936d2d023dfc20d8bd480b31c6c34e802900b23b8401f89411d1501669d685bb00b21bac78f81ef057608e410582311e05082e11385fd04163d4234ec0290b02089c0fb81f91dc23ce411880031ea23c0c0de85fd00f61a747bc93ad28121bac78f82390576082a34ec535070e58742cf89b711a2215406686950d3a59dc78f46c78d8e0f2400085370a6a1c1c389871707da0fbc7d58e4300820ecc467890d1fb214d4298991d09991c5e7c783f304791c4e1f183e71f1d1c1e36380010e0e1c4c1f186d7090e3a9a389c0010d8e1c4c1d48f788e271c1c38d83c90a6a14c4b0e8711919e2434269470792663e1a381c68101751b1e36783c900021614c8385370a6614c436b84830d8e3eec2708dbb0de710a46ec46e38d1e391a36bc5310da210a46e446d18a6e36da2ecc6cf079200042c2990700623f3429b853307ce1b5c4ec85d911863fc47e0891d0a2a106c3688fe88daf000429b853309061b1c7dd84e1083636ea2ecc0010b0a641c0188fcd0a6e14cc4ec85d911863f847dd891d0a2a106c7eb86d189c236ea367c3c9000200c4c7d8fcd1fa602ec45e936b0d9e3e841f38fcf0d963f2a367c3c92c3a1a3c7e783f31c751b362418e768d97120c2ec46c989c60ce2265c5350a621c6c1eb84cb12162b8a363c48332151ad678383b28bb314d429885d88d6714cc29898f08d4b14cc2988e39321238fa34bc3fd274a5c6a340d3992c3917661eb86d113b100060008fcd1ff90f3e29985311bb103de29b85311b79000607b8001079e3f1c8f08f991d1200c405d88c10b06587c788822d01363dca2d3c04f07d249621e7c0f7079e3e642c199071d110f3eb61800081ef00041e480f71fee)))) (q (q (ReplayFast.packedGroup 6 0x3da0b9c0450da103de0ad8009005a110420d95cd02b603dc00494370cf214d46e88dd5327e089459b415b808a1b5a098c537024f10a46db40f7808a00b40c7853701ee049c0988fd71fd20f5c2ad8fa90836365a098c009000200b430483fb2b82011416481571669049e02282c9031e00c429985311fda3f847f881ab12360e7a07bc045005a063c00085330a6202a47f68fe10356145c48e88c311760f2c0de40a98d0e049a022c18f0152122c0228fd681533ae4022c0f7031d00b60c7802d008a02a407bc48508fa3af2054c2c9005a02a41fe936d117a237446588e1123a01140c7803101ee0e6c1e483cb07b204c47558a991c4504c6098859f0d4902a6022802d031e0b2429985311f7a3abc05481570a2e247446188bb2f760f2c1ec8fc11f3a2a6435240459f7600b416483fd11c2247402240f7831e0b2434b857f1fd21acc7614045831e0b247eb8eb909161aca016c18f059200b40228eb91f760ff447088f501ee3f2c23c98ee81ef0b241fe936d117a002428d854d09c6056c7ec869101ed056e27184e500123ae4c9f854d0a9e063c000857f2c7a5e2471e83c9079a0d647d2832730c60e9a07bc2c9031e0ff49b688bd006200042c485b506ca5ffc7f0817b01750116004802d0a36153427f818f059200040ad83fd26da22f4aee8173090a11ac07b8eb30b121a4427185b506ca5ffc348804502f70f24c2e41738592063c004803100021adc3d787ab0a6e082c6db8dcf20fe10bc6e5415b801200b428d993f09fe063c16480010d6e1eac29b817302f61e9475780a9166a36dc6e78155085210c43c08d89150226141ec9978805b00b42998dc6805b0024299802d04e62ce2054c18f0ac23aba016c1490a56063c054802d059200043b6879102b63b2c11783968153063c05482c8872f0b240c780310a6e3abca6b8eca82b700240c782c90a6e14cc0498dbb085236341cb815b02aa3abc9a88eca82b714dc7b793511eb10026299853100123762054c155090a3d82022c18f05923abc7658583320d00260ad85370a6236f4004842d08562a1c6ef804509c214c429a8dd30a6e36f41dd9377192261bc6898a751bc221f45e640458a6a14c46e985371b7a0eecb394009800200240ad85350a62374c05485371b7a10841d3846f1b1e0f3c1648dc90a5a34e427b875d008a1bfc6f084c71d7205547b043a789c612a469c8338815311bc298815b0012000423b84e31b9214b469c8791015201d467c40a98a62363c29b8dbd0a6a374c004818f059202a419c844730261bfc33583eb1bc20e9c2638fba88ef11bc29b85311b7a14d46e980092f2248ac213446f8a6214dc6de815b09c211ba1f5c18f1f5e0f343488ff0879f00242988b3a82b7002416485311676056c1e781571ec50f3e016818e82b70b240aa815b1d79089616487af02ae05547d48225299506ae1648ecb02ae3fb207bc18f1d8612147ec400982d603dc00080090f221454000800901ee134c1e787910356111a1e7c7910b1e01b4344865b0d0e128424f8c0f2561002607b8531079e04ec2698dc9001211dc0c78eab090a3e9205bc2271cad0026004818f0a6237246c783eb044a0f2c7ec8691016d0fae0c78ecb090a3f82004c5330a62376407b842b079213fc0a4818f0592000435b87af0f5614d4298851f0012374c6ef8de307760fac7e2907f0afe641a1f5c2c9031e00c429b85350b0602ec3109907117a2fa41f58f9c8013147c07b842b079213fc0a482c9031e00c429b85350a62106c270852f0b0602ec9e288bd044e4dac5f4800907663aacc798fa08a5f063c1ca80010d6e1ebc3d587a50a623b2c7d799290a5e38043388e048ac312147dd4515885618fa266c6ff0cf511be20d967309a50fee2c7878d0d1218e21f5c00931ed0896164818f00620f34381418f831e0fec00083c93245063e1fd83c9059200040c7846f1f1e162434896af1dc208947bf851507f908967c58691000216241e496af1dc23d440938f9507d624649b584cc824f162430482251de21cd4093878906c914662d88685308911be1fd8f8707a23de41ee85a71c61063e000818f1f2a1e4431f818f0d163e520c7c3fb07920b240c7806d08de146471893950ac21074be5456180da0f249ca960b000a3de400085611f1e0f447c345618b121a3419d83650be5146628c86911f1d11be33585371efe5a042fd936d12861a447c7857b1ea208bc313418f87f60b24237818f1c620f249d1418f831e3e3c28cc3dd1f0d063e1e485191efe13a4ae4843d1f0e153c2a683d306ca063c7bc451985963b8429b96810a2b237446584cdb0ba0ee42d78f7888df01d41fd83c9088e11bc1fd82c9099a146428a8f508a33146c7c3854d0002106c20e84e71ef216d41e88f8e8a2b14dc7bf968111ca20b403e822f32963a9a266cf870a9a0fec00085330a561e2c6e897ed0672371c37f84c71bb511be1e48273088d0fee1d48f8705920ea475384cd0a2a14642b0842b0b26052401785330a6237646ef851f1bc618fc6e48f9508de18847c183fb09c23dfa2c9c3a9099a0b240b585148ac303dc28cc2c90752133428a85370a6610a4c9f8dba8a2b3a9c29b85190852145459945198a62145459d44cd899a0ea41648ea7164a14560aa8f50899b14cc29882731b5604ecb424477884611da256c4ff02d5) (ReplayFast.packedGroup 6 0x2ce4c9684632741115e59e8b3b3162249c496895511725be45108b17130e51ac55742bf885a2c9459e8075057e28bc56d80a3312660944a981d112de39d459b966b15fa21f4557442d885a2c9215fcb25057e10b622b992f16750afe5928b3d0b9e1c3c15f8b25167a173c03a8a2f05f62bf455786f100c210b44bb8871040510b62e7842d2dc90afe03a8a2f164a2cf412985f5155e018482a93cf159201d477782bf317e2d0222bc075145e116459e84572e7a2b9a22cc1a504b62abc8288ada88af3bbc5a087df00ea28bc26495bd124e25542e78f3f2df2114e4e38ada85df0b7c1b581ef164a114459f83fd05d20bbc59d8afd15ce13243859897089e606a228c36b021a1bfcb6283eb0fe21d04b5286a926365b542f2865706ae14e4c558339089e06d49b48b3b2df654220f7cb1708ae2c5c0f78b3f08a60faa0f7cb1708621142092caaf00de51140928b3f08ce10d459d825b15b607bc22c966b15fa0bac0e99833237d119e037846707d2548a233cb3d024a2cfc557805b2cd62bf423382eb15b626540e98869193d119e0d9846f167a049459f8aaf00ea28bc02d82eb08f2119ca428b3a824b06cc0868307324e0494b564479967a2abc02d8429315a2ccc59f946b1e02254c23bc86b040511be03a8a2f00de01cc04f80a506ce2ccc9ae83bb16b5119e59f81b3155e01d4517806f00e6016c27f9437167606942338b3d28d6661c59983bb30de548c57e936f15b602cc9bb8c6506ce4d74b45446783660434090845984c20c049e74457955e115c16f82f3167e4ad41f5445780ea28bc02d810d07b22ccc214992716762cfcc19981e88a710d459d810d0246047c9fc82df03662c5cc0f894509fe2cd451196c908fe1204262875d2706116405e8b3f318e1222228c7e100ea28bc0d18379116e24a41fe8b3b306656f21fec075145e0ff4217843516662c9422883d900c22aba228c2df05d22ed457e43fd87fa10c61798aae87fb0ff4b8c805b167a01d451783d908622cca1fecb3d00ea28bc16f83fd086310a45928df3085b131c59a43fd80ea28bc59e82df143a22d44aa8b331e022aba1f5c075145e2cf437f8a7507560f740da842d15b60ff432580a316661104218841887bb29d41d58075145e043459d84511666649c59283dd05be0faa1eecb3b00ea28bc1ee892d1172287403a8a2f14ea0eac2288b330dfe04343f2836b3122027422987e90ebe1844abd445386d61f94c48809d13ea4a1457e82e7155d0f760868075145e29d41d58b3b08a22cccc9383dd164911460d187e5014a1924a889495272e23ac47785bf11722874c4882df0efa26ac5a0442d94ea0eac37f8075145e2cf40da842d16661104a8884318c4623bc16f95b6885b1fcc0da96c5085213347c043fd88522c9459e8075145e2b6c9448aae87db2cf421483ed16490fee108826e87db01d451783eb943a183455743e3821a649c592842f16760f7692a84c316690f660d180a5143e4f7c50887a3105e2cfc473953b14e90f4e59d843516490e3e4e8817f82fe0e3a1e7d4a302450ee662a988f1bae12dc6f043b38762094ca3743b18366042c77543199242249c44e8d052b8a0c621d3c53f13210e866008cd30c4233421cdcd570efd0e5e8e593ca86cb1c0434896a486b31f8431a43278d060ce2170c2e107b20f5c84542e1a5ee0f7483842c9a01e44041e99018852728bcc868a8684cb4854906847b2271093e0da8ef682cf42ec135413580ea28fa087d09f021e2aac19a8b9e821f0d0460d40b58d56099436f8559051e0a4c08781350036007c0d48ef702ce1e3c3c596e7035204842d9824f04da196c05a426583063e34673821f0d561b9c1328295035253d2132c01500360642112d3393161087e22680750e621b4c36c87e9043e0894c8f421f8e621fa436986d9261e087a112d30d043f0ce43c5816a800300043d9420f8002350a105c001284106f600085f6835700049b8418f80025eaa0bec0012ba905ee000883a82e70004424415b800205f2098c001102503de000893881b7000449740a98f160ce202cc26500b20ac46068b6505c22d8202ccb5f17fe099417382b117f501166308cf5041a083c8d0404189fa087ca708d5b14e256647f5892302ee55a2016cdb314fa2cac6aa8c3d0fb64d040bb80da801300246d98b2b0a26367a004d57131423692002c1b32b8d0006164818f01ee001400080091d7211e4c77855b11e623d47ec88cb11861a3c1dc93fb1c7a3ba47f083f30a31002600080f7000a0b240c780310a6e14cc29a846b0796002422984510016155c4cc83b28013063c07b80050796000423582c9006214dc29a88f311ea232c46196a70761000607b8005000200b402280090a9e02a40c78eb31f961214020855b079638ec7e783f30b12016207bc02d008a00242a7854d031e0e5420d84e92b92014c233861b09210016000802d008a00242a780a90592063c0188eab1f4a00147d0848507c63eaa054c4e12bce16a2002c18f1d56121400280090002162409880598a6636740048045005a000429a851b09c2115c6cd4005805a0114004854f031e0f241eb83ed000a3aac24283a0808b03dc75c815b008a00b40c7800102f63b0c0548ecb0b0605cc02c8eaa82e700b420d817282f7063c07b8eb902b601141eb8d8881ef00240b9842f0862)) (q (ReplayFast.packedGroup 6 0x2fe2268c6ff32d21fc477292170db24c3419c44cb80065ae225fc4bf07de048a261d5c31a5112feb0499230e85124620d843d09d257242a7854d00a61242258c0bb090a0202255d53721fd125e289850b1b8d11b685580ba85d31a4417444558d3611b424b84548943032403b42b7856e119224fd77f06c5122e7e690b6890f1a4c13743ff988230f44f98c2886ef1f6c1bb83fe88ff5584a4596b9012a2c6223ecc0b2e690bbe00193ce83132fcc0c44037a1d615f486986b71f120a5c0218487006e438c01983d727e6276425582ef0d2a230c87380cd121a591c2684037aaa2402c875803707a2169c8724037a1d6434c35b8f890e865544805803707de42b486981f5178111e63e386ad084d119e03a8835142e111a1c4c46300ea048c0bf838888c700d40914459936633820bdc90502f5036606c95be88af01bc0398f2888a701d4a0a445198ce13f458e444f8dca5e2c05e42a78bfe4b320e0c1e70381013615382a5017900de0268036838b30d42ea8c4e817702ecaa89053038a04fa05dc44f2aa2414c05d83f305d102ee22892912aa2414c2d390d908a649e44cd80ba88a35544b599052889f554482995a90d22115c86c40bb8b0600c405d84511182089c2274457a4f200c4947857f044e554482996b30b4e08c4948899b23f635f49354453aaa2414c0e295f888a308c48fd444f813649aa218c429099510b64958263081661d4caa819887fb1bbc0c643ed8fba15d21f5c37d0ff90f8e5658c3087bb4134b8e43d380065142189c54703e10c3eaca938f08ea039cb228f8119410bbe2bf960085d303242c6803527565abc2fa97b30092261c1fc408181020ea48aa40818102458482180810d164582040d09722a608bc018839506265544811833f22be0c3c05d82ef1186230472b93cf12764ef405e82b9052e1de4040937f05d2399a19fc0c9006a163434894a307e61a84bd995a700ee261c6a34313958e05ac011430f87ae456a177c227046e08c48b09153212e44d42c18d7c85d322848ab42bf83c2347a0f7cac7004506e610f879a824b1e2c3c78338822f509c6e640238372008c58b81ef1676045cc0f4023824a01b40f781b9155e0c4c38782bf0baa2c94011830e83f7074cadd889910da07ea011c313155e0afc2e685c70baa049412d8adb00da07bc59d81b9145e045c0118b370dde26a402e81f71b522bf408195bb0cc6226c44a86550c9e241c4b58a0f0dee12c47e842bf824a01b451781ef167606941898117004625a459b41ef837204940368a2f155e0c4c0118b370dde10d459285d500c2063458b825b15b607bc9708b3283df10bc09241b9824a008c59b8313098212fc1e9412580462cdc189812506261c3c557946b167a045c0118b370dde5b944ba897712e624a445c895503722c5c03a8a2f08ce2cec15f84291e022cca0dcc117143a178a092c4bb1669045e0928b3d022e2c5c0118b3706261c3c03a8a2f155e0bc4a358ae71dde2d042318b3b097e3cdc22b8452824b045c58b82df142d045e21883128047008c58b82ef0626049459281171676008ca938b16822f0c4c01183fd162d008e2f18125062610b40928b250626045c59d81a50046116459e4117837207bc57e870b022e049418982fb2b260afc9ce825b18ad07be0928b25062601d451781ef05d22c5c557825b0baa0e4c03082eb15b62cec0e9842f04022ccc43493a731890ba60928b2506260ff41749527167507be09283130de22c9459e82bf0b9e2c5c1fe82e92e822cea092c12503dd0c3e215830e824b043409281b3023d0c4e1f5833f167a01d42a08b3f155e0f8c58b83dd166e0fb42278afd0df20b9c46d88b3115e225c9d395bb1036074456d831318c9113e59f833f167a0fac2a083e3162e0f7459b8aaf021611441768ae7250a113ca308b3488a32cfc19f8b3d07d615041f18b1707ba2cdc03a8a2f08f224fa1f6c07507d60cfc2a0844287c7261c59f433f967e261c1f58b1707c606dc1f183ed1666196c58b83eb167e607cc0d809d067e1d9c557870105ce2bf219fc3eb162e0f8cc0d8b3f08a22b241a3833f168218cc573445188a22c941f18b1700da28bc1f58257155e2b6c03089ae88a30fb42158b3287c70fb45998b1707c611442158b2488a30fac59f84bd08a22cda1f1c3ed16662c5c1f58b3f05be527c45b892908562c9425e83e3166d0fb60368a2f07d62c5c59f8aaf07da2c940f78b3708fa11e4c0f447d85be0b9cc59870115f911e625b8b3487db02943f3806127a227dc25e82ef166d0fae59f8b3b07b30f644c38b1687b30f6455783eb166611e41f643eb87b20fac59b8b3d0fca01d451781a3155e104c324844108de2bf4173982313ba287c45981f72e8d11be17f89b907e63d3a1eccaaf00ea28bc21a842f164a2ccc030846f15b6096c58b9287105e341447388b507b211e617398bd15f90f6603a8a2f034602941bc83d90f46532459b446f885e2ccc21a8b25155e01d4517846f162e62b41308b370562268457e88ef110a6312237c65500ea28bc0308cf113865d7c57e4467897e62c2231c987167e19ac15f842916661924cbe8ae7155e51ac1788f0112a62554231896f0ee2554c0008afc88c719ac3fd8987167e0afc214943909fe2ccccbe8ae70d7e25644a888ed129a5444a66940107560fdc3a8874f1612) (q (ReplayFast.packedGroup 6 0x384c02041df95024f7c6db41979a2207440cb41c585da0b9c66b8d111d6e0ac438095a31a7608dc17c82711b9e0dd41c18022832f1bac083d5bb14ea3712020c0751502068ca7f8023035215641ba993532ce34ec66b8dc52ba23442016cfa7001200b4c2d8041128a2c52078c10701d1001e1808261000e071a073c3072aad001e13082ef000d00ce0e28b68800f096c17d801103d6005400682610ff20c04183866b00ea08f40e48edb099655842b482910066039c00380278416065c877400799c200540e485690522159cab084cb1db624cc00881eb004e03c423f90a9000e03d40ef97d90baa48920efc229061a5d1485240f5a3e608a486740f19966518ca3a846503bd039e0e485672ac2132c76d823d1266039c15180f117a22fbc3619463191a2ee45d1827d040e47aa078cedb05465584265847f21520aac8a74033802a07242b482912ac208f4499801103d600cc073847d054651d423280f117a227bc62e40f18d8630e45b58c130baa46ea073c09904d215fc95492cf165e48244bf9062806733845af8c0104ba41dc2ea9036801b0ea413081b30d2210ac177800303921594c6e400bade200cc42380f10016003407a8485091e20b44118395041a264445080e72622135c10d80352d66085c9ad98b7171e55dcc75936d117a5e241e685a72605086e1ca8485091e00cc842821702460f3c07d9577211a58ac8f14217844e549488a420b832e3e4a0f6c2730045077e5bf8b73170e081c7ba902b225209e413241958422466a0b0c51102c1063e5e382f31b9904b62038442824315641ba95d282032d345a984b7169d038ec2381710e850386a5885da819306c4aed404f825a1d441054025804a094c02783b12bb5013e01289870ab606cc118825304be089c01a804f0192011c03483d30006077c1be82fb0ad202f407080e3046a4744877956d2552482408085a1005e4fec1c285fd0ec64fc4b0c9387117a0c2c336866f2c660a3c0c7869f0131038e05e8003006a0f4c034804f01c608344c8806502da1ac41e48099053e048490a85b521f9048629882bf02aa1582071c04f008e00d41e980e1017a15a403481df0006048407191151756488a090c0bd242a43f4017812101362102090c0bd005e055407a80f304d20334148809881c702f402783d7243e0e7c45e88c711824dac423882d277a09ec85990c10bfa1abc88d80e30b4e440a071c5690aca17747969805092a104c886870d2fa21b240ca40e1817a219c994911f244e4b340f08baa819306cc0128231006a3d143db87b526660324a2881cd0ad2038c04c832501c24a5c8f392cd054e09da070c02503663d143db933301921ed41188035039a15a4071809927da514465184670792261c05e817f2dfe048414e80d306ce041c67095df28960d8a064c035004a119c03781b31e8a1ed4118821707820a5c3db9333130e013c05e82b9071e3bcc34a8d2701924ca488f9227259a4c7c68e8155005e3d4c3b1930707ca4be2064c025130e08c40d983c11e8a1edc99987b5071e349cb7f803508ce01bc0bf8367042e0ae47798297079261ec2ad804f0af60fbc05e98a301922f44558927281933b3cc27928b03ea4772012c035009e0bbca5188350e8607b409f93cf0ad20a5c19883c9019209ac03781b307825bfc01283b301c202f41d8817f06ce0e9c1e8821b052a0264069899725de49fc8ec81f508210f46064826b05de00d49018eb486c74bbc390927e81c30bbc0d998ab2946479c17783e925f24ca41e4930701c24dac45e9431223d0386994980501c24c7a198c2ef08cd0a960cc83630661013e19f82a5006a4eac02793090ad647a4995932f07a216cc177804703be089c1188591259e448491480bd02aa01ec5f445b3a65e155c3a1929903ea2f42152c5b307e60a922dac30d16ed0a962da83c9171e4a6405e98b7259e448415290de8b6b02f4177800303be16d404c8231259e0f24890815514060fa404b93208b6b62dc0ef80bd0792034ca258269259d16ce1f792fa81f7000c07d801130f90dce3a883728b63472cac2453983f207dc16245198a32008a14ec5390539127ebaa8c44856f127c15b45afa79e048a2d4c2f30ba2286c1bc87ad3249093e9f78eff049d0d5e115951082bb0d5c3af87d10cb2340a0a6c14d02b9167e1398d648b272e0c6da458fb03e378223bc4771165163604f8177277609422bfc26921de0a8e13482a30085156e2d5855a81531f2c05442a18afa02f402182a1229915f62be923d055602622bec29f207d156e130855a888f095c223456180f615822bac0750885158630b8b8f17d1156e139917e8aaf56cca9680ba806f43bc01b90e88a9b000c091453f834a1bb21ecc27307b1032e69980ca81af1bf406b4539809a4512279c53d09e513c60c584f0879f02541e74537819262a21dac58d28ad0e1e5ab8a3b16a65284490890f162253c45a8431b8fde0c6a0cac3b5032908ae1c389b6813708ac04d453586d631220e0c003038114ce16490148363042c0d8453183c2218a16ac28105a914be3728deb0dc1147e2f7807e8a3363445304517aa1e53620b0cfeb2b3205dc0b0892289ef13dcbe2451588ae4fba27bc7090c15134e34584d2829b053424944978046125c6ee8dce89d34df4c9544e58fba58ba17cc2f90e55134eacf806d016a) (ReplayFast.packedGroup 6 0x27b44f58bbd199e0d0c09b94130f0a0dcc12c874d0e9615ec2e3856311160abc15680ed04fd04de17b8ccf06860b7c27f80092a8604dc6cf85071b5504de35f81372d7e36721c1c751058d0dde28d951e86eb30bc566436fabbe00321b1c48309a90d5e03484be8427007c0098eb5042609ba198cacd01750b3e4e482ce865755dc0f0983c864b1af4ad2430d8666523c5ee430b8466010a17cc4090816159c69742f58a1e003216cc6c3001903d611780f4859f0ffc56442bf8792124431742a78a4a2b54296429f97ce19da147c5cf0ba62f42123d3691eb5021e1be837b0b46091c17a808685170b64382828b2a7257820a8c48f02a109ee11989ca84f3027402142778b8a46a2136c7a7058d09ae33f841d0c610996108832a84bf061c184846c847b4cd4134823c84bb31cc0e98ca8847b02641559148843308641f842298c26284a10dc34906ed085e0df833f024508368e491c308d6471a105c4ff0dc2583435384f9092d0406080978c840f1fdca1c41bf837e000caf294ef0e72081c2c4807528ae5ea41fc420780061ce400387a084071e3c372419f8346067c51c41fb8c961f7433b41eba66e0cea0efd3b11add0716a8b8b86837312f4b9c4197821a649a0c7c2df089905863cf87a90ced04e65128a4d0a22293a093c76d089d041ea5089271a0a06949ef81f91ff1030608380c113ae635a083c0c1282a06e2060c7e90d160304348821f0e79030610f91ca80830fec632400d978e00346c4812700da2a04030804105be041c6af88351b92030412d8c8d15223414493882f274e069405186ed1b9a28241588dc51a2212f40e995bd0f461692093c00d22fe010416f8107106a357a020c1071abe03040068d89178e01d454080610082001c17d83071a223734a348393040637244378273106e061405f4041801a01d40838d5f13262f1c0068d8900ea2a0403081071abe030412d8835191a372405181a50dda373450482b10081041e0838bc7001a362406080751502018462281271b9a1f84a938f0903da3722093c10701820dac133807504de19745e3800d1b122a040308c450fea049c6e487e7303e27dc78484bd013e008c1678dc4824f2a040d1836b188a09ccc7183d9030a61a427f81119e82386a083c0c1178e063c17382b11a2103060608d5f001a01d454081071b92111c5e3800d1b12018464689af0146247c25e89f71e26371416f836f1a21041e03a8a810182357c0068d89178e041c0c781a31b9a57f42ea90d0820f03046af80751502068c5e3800d1b12018408381111b9609b422085d30cce02ccc5e8d1105ce3cd40e883f882232f1c0068d8900c203046af842f0d22095c6db8c8d143e33c416f8f4f1a21041e3f98075150203046af800d1b122f1c3f28dcb085e095c6db8c8d0f3a33c468840c1801a36245e3825f04c2094c5408dcb191a01842ad8023033a627c7be87d71a2266046e740419b8a07ec688400d80ea2a040208d5f018237240068dcd020e373c0888c450272335ca978126822337243ec826104a6044209cc2970082357c0068dcd060e5a1c09141078082357c0068dcd060e61ea006c70f018237240208d5f00ea2a040838dcf001a096c1298dcb28d2311424f81611f2e12b4011400d820e373c0608dc90fbe01046af807502221fe4130800d0272179c2d74139988a373c6e48a81024f05840114111991a01d45408dc9034a2f1c6e5826b2a2e156cacc8022820f1c3c0208d5f00ea041c130987b04a60bec96b41078082357c0d98075020e09ac0068380820f2f1c0208d5f1dde335c17887ef0e1e01d454080c11b9206940d9825b027251a42218969016637141b383bb2ce64ddc27784d8818301046af807515022f1c21a82731b96008c214819d1b6e029432489871b9a2f5c0838959191a20dc12981850181041e03a8a8104e6008c0ce887d330e344402d82fb049d010603a8a810082063c08384351b9651a4b658126820f041c020818f06d65c7c27f816b0b0d041e6e480411b9a01d454081a3031e57f445b89290fc20dac5e381071b9609bc3c385a9127e528411b8db70d6e0ee427f944d2b09041e0838d111b9201046e680751502068c0c795fd115e4e9c45b883706d62f1c2158db703be553cc62971f00b6323427f880904ae0612083c04100ea2a040c78bc7020e372c6e48dcd00ea2a040d195fd116e23b441b89290fc20dac2158db703be553cade971f00b60ee427f88092b2a06141d582572a023232083cdc91b9a1e1c49f8db730de0ee2020c36b00ea2f1c0e2804105fe1c042378fb9316609b4226971f049a61e42c3875d2b5501065e381c506d601d45408d1100821db43f481071b92527c45988b7112e24a40cb81eb0856372c137826d294208dc632811109fe61241088dc519ae5f1c69d41eb978e071468880410eda041c6e4949f115e4e9c45b883700ea2a040d1836b1b6e077caa798c52e3e016c64684ff10122f840c24107838a01d454081a313e210d421483d91b9636dc3f29823014a5b2c7af8a1f116e18d407f810300be23b40478356808334445e381c500ea2a040d18dcf0fb60de445988b7112e23b402084350852372c6db96cb2a22287c0fb83ab020d01066e78dc903d6016c02041eb9b9201d454081a3178e07146e787db06f222dc41b892903be10ac6e594a10b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c535402da79e15ac03a801a802f01d42b580030712119c0da801704de006e0ae8444802f000c1c481b508ce113400b856b00365bc4a2f8595328205c4118833f000601d403b93951fe65acc01a856b0d261a0c2af86e10b7a1e2c01697c101760cc41ba86411fc61852016c075046a266c2558cfd157605548c3401b80060e240da844d08ce05fcca086830d26000c00d833f002e01d47f9856b041e00b40a78ac92f0e0b3c0368080841f000c2af807f067e005c01a93ab009601d403b8ff32d6615ac0e189b1041e5654c6a8218841f000c01a93ab009601d403b856b2bbe0cc45ca97c105aa2c2c11a401785d2000c03a8035275601242b59953002e0fe20ffd4c300ea3fcc9f6838e83c71d0c03a8235133622a44f38af1180e0bc42ea8557099233143bc932882cb059482c80690245059682d800d090a010a0aec2311aed055e1c2945d03c5053e0b88393089a1a2c6f840f38d161d7c1d240ed800e0c2203ec07d01d7001c50b407d80fa353a069c68b02ba2eea03ec07514f201f43fb80eb05fe034c07680b90fc2364a076c1b5061e50ea069c07d01d60b7c03a82ff036a1fdc103830f010d01f607582ff00fa01d453e8db101a603b46d940d381d60bfc03e82f7199e367c3f5807d01e601d453e8db101d60b7c595836b0d4626b414c8da71b561c2c3ae83390cb6034c6cc40f380fa09cc6c740ed81da367a075c07d1b1e10bc1c9843c80fb03ac226807c81d70bfc079981f128a13fc075854106d61a2c0a7815705ee536c3f585410fa20ce45dd875d2075055e3f5868303522b340b284f1271d053e079894509fe03ac345953880fb03ccc0f894509fe03ac345953906ca13fc3f585410d16536c19c875d00fa36b2079c36b05be0d94be040eb81d6063c0758d95128a140c27f95431b1903ae075854106d65f04004894481d70dac2a083bb1b2a53fc06a80eb05da2ca457295091d6e2d2a075c0d505be3654a7f8541031e03cc38080ea81e70dac1dd82e715f503ae3f88745122a17942ef867f26d20cea06ac541128a13fc06a8ac312890356aa1800881a70dacbe080a503460de45de8b2b268230f40698257190d034e45793a7116e23b4a8098c50756565468540b984e636241b597c11b26362c0d18379116e236434584bb2b5e1adc5a18bf9197234d44c48d8c810f36546c98a791b16362425d97f880fb1314a0240319c3a378a005c09724de002c07997db02ae473482f803f0376025c93780031f9a4b2c87580f3254a00c41c2807503c622f403e87ff019a02e41138bb1038e55840e48043002609242b380d3044648f418e81ff010e121c19c40b9a1d6417c07992a5012e49bc7e692cb03c6055c8e6807d070a06ec45e8031007e1ffc00185831eca010c5f48fb106e6083c0a5814f0172035407580d302b6481c95b923d116e08c40b68371102e2ffa03ec0f3254a43ac7e692cb03c622f49b5807d00f64acc903937d2c3e104c79692ac82af055c82f90eb100e481c7e68bb101e64a949658f6500865f6c107c07b0b06083c5f44157812e49bc005c0032bca002c96640f3812e01a49374097812e4a9402182df257e048c00585a7259a272cb78829b2479025ead4999280c703bc006400b801649bc02195a9254a00d403182ef00064adc29b83150462025cc60400b808656a49529393118e0aa49bc923d01e64b148758157001503ce02196b3259656a495290eb00c64e4c1549379256e22f4463923d26da20b4079838b0126002a1c5d5a9254a4e4c46093bd11862434463882d117a4db49bc923d00c64adc24790eb00620b7c35b838b256617ec03e96572c2a4dfc200876f09ae2bdcb5b92bf24e61254267438b80c64adcad492a526f2228491e40f3a59656a4952803101e64acc4a59207176258e2079c5fb00fa18dc200406381e60354031905f2b524a9487580351f9a4b2c95f83150a6e078c95688bd11e21152079c5850b024a94bdb92ca80c70f0406a92a513a649bc0019393117a23c474d8495118e208c423802b00b611ec1c586b72be203cc2be80fb239a06ec01f87ff079a018c1e48ad9077e43ac03e841b25650f3604790ea87831adc034926f24e62c8a18ad5a906290eee5de8ba71ae230eca8443b984ae06c21cacced180a607c1308cbc830737841ca8a86827f378cade8a8a816f0694aaa93de80db435c0aa9268803715ac113806d142e006c016d259027e4f3c00c80490ace0b5c1118902803700d4113801b0352523c0c181cb038e395c2b4851e803756a450b8691005a089c345806d077202dc92c813f279e1a0c34985a7003601fc1f88bf914ee3e9c1ee995d160212aa1dcd5a9142e1a440168227027e4f3c2d389cb32ba5f021cacc99142100b624580350772089c1c9868b00da4e540e58e572756159caaf822304b62fe4016822712661a441ca899a877306a4113806d091604fc9ca948f1d010e560368ff2850711a40064017ab520a0c1c9806d19f210f4b5296492dfe109c226801685070a0c01196a50df64ac40368077001a508c2348b20802f149427094030fe2035c3a185250cbe005c2964393886a06d41c4438f830e266a1b9c03d019e1ffa15dcc351856313c20a8c4a855f294c61a806116d1080e101827faaca178209bc307106903b617b989d03460b7cafe88b1129a22cc4b788930576) (ReplayFast.packedGroup 6 0x101ca178d630ade16e4a85830b0dba0a0c2268d830a510c2e79881a501765dcca638921089a360c487802329ba35aa13ccd61049f12dc00641e1813e0034287948482f735943ef8f31098a55449e841739e621dfc493895517521db44f089e31ace17445eb973b314e191432386c10d7215c43a3414d9e6210a46ae80a504e6008c0da85511ac604bca1d84ff086a359c1e4825513c2278c22581731976006c0778d6909761bbc361814d0926024404788f911fe23f448084dd1072255425283af27be3c0440141739e6210a46ae80a504e6008c0da85511ac604bc21a8d6704aa05ec18282f71ad22ea467f8f0106be040c4aa817282f710a46ae84351ace09cc01182551e6205ec02d83f31eee2ea4cc38d6882f706d42a88d6308963cc42148d5d014a09cc011812f04aa0784127947b1ad233fc07e84bb06be05ec50741e184e6645c00d41af9ace0f543ee80c11ad1055e060852a803710a421a8ba9197662f467f82e31aba359cc718357004603bc4f08f311f9a02041c58d6102ae5b5c1c58357317a1fcc2148435122606bc0f08039037e1cc400d830b0a560fd410893a108ae1da49fe8c370a750786c5181e1047906be3f98429071606d431e83e707d22c7cc5293f908620ce4c2181af325609e20abc103004603bc8d281572dad0e2e53a83e92415055e113802301de125437c8157042e628c6a6415786be008c0ce91a30b86055c47488ef112e20e429c93de82af468c337917d0b061924011819d07925444a6683ab0bf60fd402d93df214220bc048815701b61d2c9c342cb91aa0f82160c5d1043f3c74bb987ad1c0d07ae709880882df516403c40d38716312a060c0c100723f342238396818300e43f480d3018210fa069c0391f9a46643ad87590f2e06d44c382c11eae415c48986312d8a0cfc1658c652d164ddc9fc855480731b6436d81cd007200541f8800d043e1fa47e6879925ce11a45908022815f02bc36d93ec815f1b4c36c930d03d603ac345816f07e2087c3f4870f08a21e64a9c85f90ebe1d742cc987901a63b94057809d00160594951905d2821034e228821f07e21a2c3f487990eba61e4a9c80eb0db6034c1f8868b0fd21e643af86d30db24c340f580eb02de087c04e97da88a30fc4a1d40d381a65cda0b7c2172de61b6c7e683f10da61b64a9c816e87e3261c36986d908a24c341f844518db21e2c24486db08c60732094c1290a911056269841487070cf41c1444f8bd61342223cfcd1b010a8e35b82a2874b1a2c1d244458d164a32221cfcd0de910b6304842c8883000c71b443f9f9a308a21ccfcd2f2510567e68438882710fc0224411867e5f3a200c3c930a90ffe1e4837487b71754c0143d780c205921bac0172f9d09f613e823d00160f6c0b243278d260c9a112c225331105b61ba8c6702da0f5a00ec01d31610fee87095192d210fe60118c4f01260922146c66505190fc6987891287cb094448943dd8d7e25d44c283d984b2504a0d7c52b035e148a19ac3351a69014e537805307e905b60d1816c82bb01f4076407580ea0572043c075010d060e03a8182827f01d409f42af80ea0aba109c0750425067e03a819e825b01d4096404180ea010209cc0750271030603a80c0856f01d415b438780ea0e1a1ebc07508a10f4603a851882cf01d40b340b580ea02d21dbc075076d0f3603a87f4830b01d40c243cb80ea5fea1e0c07509390efe03a8902877701d460a429380ea0a4a1cac0751c550e3e03a977c871701d4c09438980ea28f21c2c07527290dd603a84fc86e701d4542436580ea5f2219dc07514c50cc603a8a66863b01d452f431b80ea291a18ac07514810c3603a8a2485db01d452b42e980ea294216dc07514a90b5603a8a42859f01d452d42a980ea296214ec07514890a6603a8a78852301d4524426f80ea2a32132c075150d092603a8a88846b01d4541421980ea29fa107c07514c107fe03a8a2683f301d452741e380ea29a20eac075153d05b603a8a3682a301d4516413380ea2a6a072c0751539031e03a8a5280ef01d454b406d80ea2a2a032c0751495012e6ec81331a7d012600581f902c900b6bf8800c803705b400d87c10cc22f8c29582650615006e244812509c614aa00bc0350ad601d4b598ff3275601dc0258049002e530c9e795e527da073411885650ace15a4016801b04e601940368fb908ba5ddc7ab8d0328460944b93827b1c5d01b69f683092b2a0dba032c01b04e600d49d58049005a17c408d8017039a15a49e78231044e4fb4af294c300ea01dc9ca8ff32d6609845478307004a50dc18d80652b0e264411a84ab17b6167490883cb23120544982401b806a4eac024802d0be2005c0e68569279e08c49f695e52986012c03a8077272a3fccb59856b00da006c54782fb060e156c22280c72bbe2b345ed859c818f12cc32080e508f101b601a93ab005a046c00b81cd0ad2159c2b293ed2bca4f3ca61804b00ea01dc7f996b30ad619ac003806d0e1e3ee422e8f571a060a44aef830d2846010c0058235297a39240ea406d800e4eac024811b05be089c025807500ee0c24aca95df159a0e546a685970aba227c5ee823508c100b601a8017039a15a49f695e529864eac025807500ee3fccb59856b2d0e0e24233844d036a00b403681ff03c6472c16d406d88ce05fc03e8291053a)) (q (ReplayFast.packedGroup 6 0x62f467f401d809e353c5d485d30cd63cc4030800f04e6008c12a801b1ac2026c06098bd1ad60f5467f86310f06627c0818c2b1902010410881d1003a21a4100409b809e353c5d4866b1e62018400782730046095400d8d611ad21bbc26099872972357404f891280ab003c00d8377028a013c6a78ba90ba619ac0078273004609540da8f3107aa27d46ff989f1aba320405980411dee0154005404f801e10a400d8d61009e35a4377809b1a6e2ea400784351ace17441ea800d09761c8c4b989551e023572027c09b1ad6003cc5e8cff06be3cc42148d5d014a006c6b0810304e6008c12a84351ace192437c83d5009e34a4c71852b09d25aa204dc01b1ac2003c0a6800c81131f543a7850b0f02260c4be896f01b619b43924083aade1b5200dc0890036003c0da80830fee0c3c103408380360224385800f036a62ac17b8cbb1a9e2ea4c5e8d690baa0b7caca83ab27fe3cc40308083004609544f089e31ace1f74cc3989f1aba320404d81d1193e0a7c437886d10d61eb43228647115a20dc4b989530e4a30841ef80bf2e2a161435d80930e8d026e02081de8113006c0078f31085256546ae83ab011235a421a8d6717520454a884089803662f40074083801e15042cf401d825e33fc1af8f31121e04c4a6e80a507ee4b8c6ae401b9752003c006808304e606d4044801d0fe6638c53a96c5060a006c23a8156803b2ea4006808301123f3416f810d001e06d467f835f1ad20c2426386f11a9e10d4214801d1ace06bc6ae805b0ba23c04324811d12a6253c06d896f0e9209640c98d368113003cb8c805b067e37dc6b484c7003a353a041c00d175233fc0078273010632ec17180bb0612638c00d84cd02ad020e00781b5010635a418298aa81072ea41758079800602ea00ec00f04e6008c12a8f31086a10a46b399871ab9003e7988fcd1aca069404d800f085635740418d690fbe02240069797003a4f44492805b12de02bc6b09935016233fca63974d00f235ac35b8df081630bdc09140af810635a404d800f085635740068089015e0bdc0bd40af9aca026c007842b1aba3cc40418d690fbe5e5c9e88ba9003a24944b786ef24ee225c67f94c72b7502260418cab197635946b487df0136003c2158d5d1e62069400697970d8600749e8972f124a016c6b088fb326a02ec01198410a1e03bcbac4083801e1fc404182570112048c0578305001a4fb42208171038e1bec00a95de8113026c007842b1aba3cc46b281a500b60fa49ef8a751a0a3584493824f011102be04d8ba9001e020c12b8123060a32ec15885eb089e5114c9a862d0a5a305c219905c8107003c04d85eb085635747988d65034a320404194b3110620dc47693df2a02016c1d583a907e9020e0e88fb91ae900767988d650efe02246b4400f8aea026c0588d69032e35846b28f311ace1f8c0d280830a96249444b801d1902003c18282ff197633fc08180ae801f026c007812281631c3c0418d671e6235940068ba90ba2629c0b98d368107316c2ba809b01063592057cba90df20b8cbe382c51a52027e0e88040813745fc6a78f31013e03046b58d65034a0dd40119599124e34145d48061017e030c051809b1901027e6b28f311a9e35a42648ba900c214fc1cd917f0146320404d83750045026e798809304ae30aa044cf311aca0694bb999390a8a359c6b584ff015e11143ae831e803b359c3258f31014635943f181a513c2278c0449773003a0e34a608f37044a2484a8b857b22fe4e9c44e83c9016102266b3864b1e62028c11c8d650fc606944f089e30136016c8bf83c9013e02242a4959d2d8e19d449095292a2e15ec9d3889d01634f8c2d285a1015b00fc014409fb26a048c2d686dc8137359c7988d652a8a13fc0b580888107065c13c407b81fe1f4a014c5fd00f600a403387d3103220749b3885b013609d46bd400f975201cc1e48d651ace1f8c19f805b1e6206944f089e3010605fc05698990ca22e6c06680230112152499d94852a8a249449089230122023c049817702f202840528c81120a22749cf8c2b101e003c4a488d311ca02c40748d63013e14b40119547013a003443a8cbb1eee35a42e8800a81d306943f18549124e2554490890f09be53743d4875502c219d42e5862a816303e4b1b86450ce9027e04f80e92706524413884c31ad5027e224845b001a358425b84a312ae4c8a044c02305ea3592041c07300de359c02d8d651e62046404f8119023635946b387e300b63cc40d289e113c6008c04180cd03c208ec2f88369027a358c58d8d29013a594499d94852a8a1d5c9cd8091011e02847388318810702240398d671aca626404181410be202c42ba41418046016c79881430282358c58d8d29290a55143ab80a519022bdc6ae8c6526ee11242578f1a8113359c6b28f3107ee060411d989901120a0e04285f08477008c08c811b1aca359c3f1805b03c217c41b4813d1ac61ccc69441e1804635940f08f3083030464039806f00b6027e11d809f095a5212056d6ff02fe2ea46b3805b1e6235940d2857507d202b40c081a905064ddc2138c8118ee3df467f428380461f8c79883f7080a358c58d84df267655143a78757012632046b58d292a8e30aa056c3e907de15d4b7f817f17520cfc6b3805b1e6235940d28ef706ce33fc7be8c810cce4ddc10980ad07ee) (q (ReplayFast.packedGroup 6 0x49cc1fc4097840a0644226802301d6005c1f983930cd6531c65582d7029e032c0668b55012e05ec0fa90ac806f03ac00b842b089a0e4c02d866b01c6008c07c94c71956053c01b919b019903e6245809a818f045c011408b85e63782042c0850856055c0638305000e022c042842b027a30d4063813d010a10ac045842f08360dd407c8a7505be005c00780ff030206e46234181818231aa07fcac90eda53fc07f8b6d00c20b6a09ec069010a10ac348826106ea031c060841b085e005c3178b6e81bb003c011981f179a0994030813c818f1a44042842b002e106cca080030c5e057204dcc4b001e031c05b8c42810b03740019779010a095c04d840d002600646c2409b8ada159cc1b408581ba000cbbc8257013602141b296e90819026e04d843d079203740018193081a159c17c87650ae64df400381810116066440481af0a121b9a0d7c00300d211142c38473035d066621e80dd0006064c2068567039a004417c856d000e060403484e130821a44896409b81ba000c0c9840d05f21d94be5977904ae001c0c080690fee533c21a81b52416154429e82d115ba1c0404d8e2e83270374001818105f201a400980191d6251440e685650ad2064c21e81b52416050a0c9c007225a0fd4c2084ed09520c9a0c0c0470ace1034769828281bb4df40c080dd081261fc20582630652007c0918393089a56a40c9852503dd064e00b83c9089a0e4c2b98261067e0664c598701003a14b414a96fb032506661c9844d0a4a0e94af08197808a003206ec12303024df4b5482610116005c22683c9032e00bc04e868b0cd647dc86980dd24e1065e0c0826126fa5aa434881970d2656a40cc81d72de20ee4a6341d7802e0f24226839326fa022c345947524e6385c29681af8d1619acad89205254634b49634199889a02720cbc017079256a422683930e860074b78852d0b0e07bc0c9c09d00864a8c95e829b247506061e781231d1a24cc0458e57089a06440c0836d0089060662e818507f5022e0458181044e048c0c8c6911cae1d0a045c08b01d606040c880378916089c345814f0d22153472b844d004e05ec80180370e3e0f8a0c8c181044e16ba0c0c0eb0116089c345893305de000c04a81c9038e159c009840d0856106c20f979d00fa4cf41df408b81164df4215961f0d22055c00b822706ea075c034862e82f7089c1ca83f905e6003a045d37d011610ac0b9c0173325022e9be842b002e10bcb0f82270116096c0078173128a363c348853282e7003c9be842b002e089ca0b968b0ed210bcb0f869102e62edc5e682c9303d05ce27f868b0d223aa410e893300063b6c878815d0f260dd40044157802e048a0aad8111c2e54220a6cc0930350516258802e82870e9c0064141898a003209ec00f1bc22f3413281310fc23c24051973f057504c66f08a1104c9044601181d7186a0a641a28110825f028406140cd9382033208ec877271d04563618269013103fe21d816481f3030421d40e9836a482cc4240d789c60c9a05dc55b054d020681380eb04cd00be06b812301d243547e6927d0462499c8fc80bb2bca5bc414b8081245a00bc0aa96052afa599205dd267089a005c93f80bb07e649ec38d874321aa02042368155169103a600b806f21aa02ec1f9927b006a3b5493f87430e3606441fc40d7ab52048a066cc4b18a226fc3298c1e817f094c64b40b18faa174405887ad0f52632c392406b841201ac5e540b18faa19dc4a9895112de25341ec40afaa2223bc4738885129e3c046278d1704a626d464a403d807a00fcada409f8e365c4c48583628137638c15f826b06a901560da87b50c1e0154a1c406b80d664b202ad42d0b3664dc0cc404faaae18ba00ec0390e85006e0208912801f3cc4007801b1ac22ea413981b5004609540278d4f00c20074694835d015e026c3f980c1317a35ac67f875102061be402a800d097228346ae842f1ace0f542e9989f035630b46408643197602cc168809f07560b2c253409f860a02cc1ab93770cbe139c19c80d70df61b541d34055801e026cc5e804f1a9e3cc406087f3015e13fc00e8273004609540da8ba90036358c2bc80551aba10bc6b383d5313e32049bb968b18ca151c189876b0919026e00d8d61009e353c6b484c11752175400781b5013e1fb42a8800d0136358a057c00f31c650ec04fc00d003635840278d4f1ad213043778ba90baa0074694800f04e6008c6b58d370faa25b41c1401d809e353c007827300462ea400d8d61003a358c04f8d6b015e638c6b485d50dde13043ea800d1a6e52ecb7a8722815f007404f800f04e614aa04fc01d1ac62ea40278d4f001e06d400d8d610fda03046b48d53001a175404dc44b076e555c98b401d8036003c1bb801d1ace013c6a7800f04e6008c12a8ba91e620f54c4f8c812e16386200ec01d1e622ea40278d4f00c2003c139802304aa006c6b084b9085e3574506810307260bdc67f401d997600746b38f311752013c6a78061001e09cc0118255036a006c6b08207085e13fc6ae80a5075a4f7c417883111ce253420c87a30f5201546b18551001a4bd46b54055809e353c00d8d61075a3cc40528ba900c2003c139802304aa4f7c41788e708321ec441988d7025e13740988103093233fca5f98bd0baa35a200ec09b00aa00746b1409b99762ea40078cab05c6) (ReplayFast.packedGroup 6 0x1e3c2ba942d00ae107c114803904fe021400193551225015e003808300ae114c0018e132a09015e041878f0f161a64121808500ae10a4001815680af001c2a7851b0072020c3c8806d024a59bca2b878f0f161a641218631081610b400982d300ae4d14a1783f4810b001c201857481071e3c01c806d04fd01f60038e1880db001c20e806d2e1901ce3c7854f301a012a036c51b0ae9018e636991303a90176003917e80634a4c30a8576805b0cdc670401d800e15d200ac3bb0be1001e00e8003005a00740348007002e5bcc177804704c208c42b4800d18c235ccab684350b5614b4aae94d50139001e00e80690d220b7c3498007085610d41fa80eb001e005401899330c9a015c39e4031801a008c7938cdd068210e4ad840158d261a0c0254007803a001c00e82df001e0054217803102ba363c06080d480631a4400a8683003a01a4bed801d006203b41ff8036806310bc016801d07fe0bfc4fa809d31b22b3200ac01d00d200b4348843d002a03a43124015801e005400e82df053201f461a8d8704ae00c46428b1325f900563498683003a01a41138edb039215a40e3801500ba03b4016800d18c235ccaef84172b2a12a406b405d8d2264041b7404b873a09fc06098c8806300740ae80c102422b12016c691003a0b7c003800f005a0bfc1828031085e10d413981b531c6005c01180372b8e13fc1ab80e904aa0dc431788b3176e341c6638d8b0222225c12b84f5190900c600e802d060a001c018808b179a012c00b83751b1e00dc1eb404b805a022c01880c1003a001c007830519ba0bfc689842b1b7a02945e681a305be378c3ed83432bae53ec45793a7318a324412b85ab01a500c600e8007001e0b7c018402d803a001c00782df00da10d40168031b03e0992016c01d05be001c007806d085610d42c7803106b6068cafe88b7115e4e9c0168bcd13f227ec6de804b00c60294086813106b2016cbf0805d3266008c069814b011e095c0ad8c91019e626c082402d803a0b7c003800f00da5b6c27f81eb005a008a031c01d000e003c0d1806d086a0b7c3f095fd116e24a402595bd1ba5012e00e8007001e068c16f95fd115e4e9c45b89290fc201b421a842b006256bc039813f0096008c0458dbd014a020c12b809705ee018c66e4083801e4d04625404b80da10d42158031003a001c00782df010a538c269981f115e227445b81a306b636f46ec8d3f00960294406815b19ba040c17b8d1280e70074003800f05be56bc35e800c80db00c400e8007001e0b7c00b8375004609540a6806d18f60de445988b112de253404d920b010e005c018801d05be001c007837500460534036825518f60de4459896f1162253404d920b00e60c6c12482350baa5e7a039c0170062007416f8007001e0dd4011814d00da095463d8379116625bc458894d0136482c21788b7106e01cc05b808330021afc1ed8bc8813737846f1834904da0032036c031003a001c00782df06ea008c0a6806d085e03746c7406d803a001c1ba802304aa005c018800f05be10f4905800d01de01b41bc809b116625bc041831b049208d42ea8bf481070074003800f06ea008c12a82df002e10f40368379116e20dc90580b701062f141fe8db881070074003800f06ea008c12a82df06f222dc41b8017087a482c9438a1f170a020c15781f304ae35b205bcbd1250e3702036d20b0f461f841248d931b82375c670872d03e6345a018c01d000e003c01887e70fc22f441248de1085e10d46e080171b26482c05b80611bae0e8c4ea4031806210d4036809b328202de21a80170d2210bc074862e813710d400b920b003a001c00780b9053101b600e8007001e0b7c0188273004609541bc88b7106e10d42178043069201b4ab940739b864a1c5e9403180e6095c00e8007001e0b7c01881a9291e026c1328d3f255622bc9d3809705ee33741968042813712b4b6d403180e6095c00e8007001e0b7c0b68379115e4e9c01882f7303e025e00e8007001e09945e68de11922344c37898c5031a36f42158d8e806300c40458de119ba0b6405e408b803a001c0db800e8063022c011801d000e003c16f82b3008602741a48415325a00c2045c04300460074003800f05be02744fa83411dae03ca039c01d000e003c039808b00460d14021408b803a001c00182ef0c99020e5e2966d063501ce00e80070d220b7c6bf8435002e0abc019902e80db2f4c03692871b8500de06089f4805f3afc1a8834b19c50076091844d072603ac0b6801707e602143498037001e008c01787450e860074a0186fd0d6e01cc037809709f65bec0459509013a27d428a80828117378c10d8dd8805f113401180eb001e00dc12b801708560e4c02d802f0116060c4a289f3052602dc6e1408b805e03ac007803704ae005c1f4844d0726531c655959503620a0404e8a0505e605546f0402f81d6003c01b8257002e10ac1f4844d0726016c04584ff01e6027401794c72b2a031c1798a04805f03ac226803700b60e4c00b83e90856095c04584ff01e602743b68023001e089c1e483f30d1619ac0c1802f0a1e47f41cc88c1277a18a4938408b801e022c4a281828117003ca638cab2b2a13dc04e8a052a12022a04bc01d0a5900de0758267006e0914075801708560fcc226839300b6003c011809701360d14869819102e2)))) (q (q (ReplayFast.packedGroup 6 0x1fb401a87950eb20ea42a7801729de571c0a140358a4250ec1d480c10a361fb43c595650c06012c2ca864302b2031c2bb84b508521aac00b93f9009e50940068035004603bc19a8042806b060c6708ae5199633341f68cac805b1e54209800c804b2644006402180160634021401f8baa066200ac015003e5bcc0a2800c803f007c00a85952de63f34010870f005a0114b7f802502fe06c4a2f8ef7021653f4b8781c1036a2fcc096989901e20a2c01c960c804b005410b801f046200d4b7996ff005a01bc0bf8f25008e20d4129987b036603245828f4506ce023402887b5002a5bcc0bf844d00de00843878595006a0fa4c28812d0aee1aa4296820b1eb6026c590802500e22d1a028c047002a5bcc0d98f450f6a05fc00f80352dfe08c40378b05011a0d9c0168253019261ec41a8f25089a085c010870f0b2a01441f49851025a15dc354852d04de3d6c59083c080a30054b79801f089a011c41a825330f606cc01a96ff160a05fc118808d00a2007204dc72104ee0402028c1a5005a0054b7980c9042e0084387805b080a5b342948121124e341406180a3191a2dec2628024808f008438794c6808b579400a402dade20052010c0152de20082012d1df03ea4c8a010c015004a5bcc41a844d30f6261c70b8045002a5bcc0bf80352dfe007c012823100de06cc582808d07ee261c5e8844d04a603240108217106a1654016856f0d52091c0aa90af03ea09da022c025002a5bcc0d98f450f721edc00f8835017500b600a96f3004a261cc3d8fde804b005401a95e3003e1654b798fcd004a06c4a39945f050a511ca7e81890dc200e4a9c4025802a5bcc226806f0b2a56a401294b1302e51140168bd1157634845ca852f01b250ec59084b7173100b600f80152de605fcad4941d131608e4a589817288a15b403780352bc637ac22680c101c2500c7a18231003e089c00a95a9006a3f3402d8d390b0e0034016988b09ae027402192bd090a12048ff92a312c658ec94e402d8a5a5d84234907908e23d6c5908d490712033cb7d933b25d25b8498a4025802a00d4b7996ff2bc60094041828d0221009600a96f3003e113401a96ff2bc656a45e885950462020c10b811105124f549878d310d52002c5ca81f50419007e72b8015805a0054a5182ef003e0fec0c28025079500c604d8093017900b6006801505de528c3a18bd1004b005403e808129460bbcad483b3028a0cac0fa912a803f0bbc2264015801a08c4ad480351f9a01144c8956d0d6200c402380030aca15a403785ab0232046c152818b00a20134012845f08ca340400f825f04a614ac2d88014804b56a4ab6823113221ac40188003006a011c2b485ab009a1594037811902360a940288d3d1f9a009400f845b005a0bec4988112809b1c3c0608180805b264402284e30316097c386825306fa00542128338804b56a4023856500a244ac01a89910ad20f4c19586b11a7a000cab695df01563404041814b004a0df4a3a8cb3005a174408a8170806308c47e680312b5255b40a2804d13223b9c03f94c32d0e0cac670815d030d00c62d58035046256a44c886b12ada3f340858e5d287e0c8401881c32aba05a4a7e40318762020c4c88e5d03d2011411881cd05720a1445080310a5906061198987005905a63db91cb283608ca0aec71d0049055e03e815d0072055a0aec7ef1f9a472cbd684f32d09055e7e6953929b61fbc0d684f302d1051e113807c8263000c99e412f9b2a18840c141099b2a04c42ea815c80ab0854509401b9b2a055c084809702320c1418383570fe662f4139833f003609ec0a5804126ee01542a9401b870a128418398e30fe662f413984210dd6592421183390be213ac00d81468213055c18381b506ae638cc5e8d952416025c08f8109029601f409794df00e904be333862f26ee63341aa81812c1500f601e812e836f08e404141af83062f0c0db81b905be0bec1838d0f1b6a2b3c37885d12b0e1c940d7896b132a32220d7c183178606e41838db50ba2039c0db8cd3035e36cc1398b3104a6002c1a58c40837306bc41a8db2836f06bccbe8db2835f150402e40ad815a387a0d4c30108cd067e14e85d1043106661478166832761ec03e4191804600340778cc6800f001c200418d800e10da00dc0070035060e0038d9080eb001c03a4181800e084a0bdc007033d05c6003825c825b001c0964041800e01020b3c007179d0576003859282b7001c15b4155800e0e1a012c0070049054e0038c4c829f001c1f5414d800e0e820a5c0070b5904fe0038604827b001c1da4133800e0c0a098c0070bad04860038286822f001c1a94111800e054a082c00717c903fe0038a0a81f3001c59640f3800e2f6a076c0070a6903ae0038b7481d3001c5c440e5800e349a071c007157103760038b5881af001c6fc40d5800e617a069c0072f51033e0038d4a819b001c57940cb800e3822063c0070cd102f600381328173001c07240b7800e345204dc00716ad025e00386308117001c6494087800e3792042c00719bd01ce0038dbe80db001c6f34057800e37d201cc0570072000c0394057807220d4003806d00ae00e428d95e72d160f92041c007122500e600380830aea106c02b806d0f1600e404282033262059a042c0070aea015c1188c6500da1e3c01c827f1dde244a041c00700da) (q (ReplayFast.packedGroup 6 0x3464780887d12b2325c7a0809304a63142028d43709fe013c012805b016e01b403986f1014a0144049815304a6022c0e986550cc603f4c4340518de23d04a55889b07ba05d429c402f804a00541a7806d002a0d2c1a780511e02253c0178d19132a02fa028cd1b18b221f41298c9a809f04dc012804f069e37a2027c137004a37a409b808700be067409b87d71b82345c50080a50c92507c6278253192a54544da80af025621fc44193a7112e3d044a784f5011e08ac33b4037a86e13fc09b802505be005401b8183035e0d3c5db8d93008f1afc058403780b6039c09b8025002a01845e886e52f3265048464015801a00540128ce3002a011c214804f010a00dc65d813719c2083c0118cd5033a0294324941f1806094c5c28c71330e21f402d88171949011e00a8037197620d40288015006e32ec09b80472f1600947e680850dca338410782fb2aae03a4a5b932f18de094c0a64051808e005401b8cbb026e338426380850b9e555cc144047809e005401b8cbb026e338404287dd041e00946ca8af5033a0144c4f8c7504a60f4409f9406806f02140298ce10fca011c00a804f06d6083cc5e8357085200dc6528cd500462e1432482e7299618eca9e8a1e80a70214023820f034600540128053085233a43248a1b1715014e3f0804f041e068c02997bf0b522a92029c047041e00541a494e7116e22c445a88ed129a255400689cd139e144c16383251d7610a47a08cd50f521d2c3a681610c3a023c0528810808f011c5c24051802a00945c54047810a083c0d1804719c203a460395fd11663cf46634047841e014450e88b7106e22bc9d388b512aa011c458894d113a2144459889710d61f940d1836b002a009413998e3317a006c04b84ff18e2273c01b8cc7194a008c333851700c2174c30e86190bd208044ee816102ee05e40e881d90f5a1e040af858d0119014600a82e7317a3292027c273002b013c19d80530106013c0428051130e338400a987b05f6329c43e8b86802b00540278cee80a3014c0278c8c802b014c0278c8d00a2156c03780a3010a192c66e81a50fc62a94c4f805915ca220c4ac89b517ae2b7c67082fd002901be66e81a5010a013c3f181c52b31016666e89292b3201ba029c05300b101be0278aea80b301bc04d805880df32ec02c8cdd034a3384037808519ba13fc02787e31f9a1e6c35b85a9170d01be286805999ba014c65d946500b2013c037855913bd01be027833280b301440278b8704a6013c65d98190182301a029c25300a3013c0288c04809f02140288cdd013a014c17494a1125a22e40278cbb00b22872027c05100a62d7c66e82e9034a02144c38ce1098a1744c53806f009e11f2029ccdd00a6028465d809d031e2512029c053014232ec66e809d010a07fca32807115ae069c9ee892d1172287405480c115ea2484487804d04225c2c3588aef2d8a2a945768107014e112c57483ab232e136a054cc071549028603880530ab6094c56b409d99ba13fc280809d0152143204ec09d00a6008c66e8cbb24aa24b445c81a709fe3f342868cbb01823384a9c879b2bfa02d416f94fd298d01c666e807109fe14040db80a10153110c3ae8cda81431434038409d99ba1314670809b81821432038c2390106014c028807105d2156c0ff4071810a33743f181a52942545c038855b154901c60288b5e80a7014c67089871976014c6708cdd0a1e0524038803728c901c60298ce100e203041984071997633740d080850a1e4f7450c892c80a73374262805319765fc4029870f1955014e029804f19ba13140d08085041e01c410f406f810a014466e82e905822d7a029c14919ba143c02989f50789014e028814919ba143c387852d00a6068404293dd124e2554129806f1716139463a406f8e1e1b947908cdc80a71b941e8847d22350146042806f041e026c02980c119c2014430f822719ba0f440a0822707360894c749381014243d488885d12c6901be11380530136331c0378cdb041e030466e816b0a3a13fc086810b2942003466c8e7920f6329204dc20f19ba014c0608ce10992173c11381a5043e0b7c0c94053af72014602884ff00a62a84aac813b2b19014e029809b1f9a014427f879b042e4c9a029c05109fe014c0b58cdd018233842628fcd2a720cec73c8aeb2b0a024c672409b81823384038c5d11709014e02884ff19ba3f3402980c10f361adc03880e9063a1adc6708cdd314e13146644071818233842e784c90ce6254c4ac896f12521ca4bb9925505be066c1c08cba80a7014c66e83311b2a01c467085cf099252d2038c227130e01f2028ccdd00a25284493895500a6338c0608ce12e762e12028c05319ba0cc40608ce100a233740298331018233842a185d1026901be0ab94e280a73374310820f00de01c4a50892712aa014c5c2408d911e0b0a038c76d0a1901be3b68cbb068e1ba2029d73b20810146262833a809f0b7cc3d40478c96247c4cf81f70b4901165b88e74802b005409140258072000c0124039802e048a01ac9872aad005e00a8016805b108458f4025875200d4060943b0a36153c3f6802d012e199c7c080392b8e047c08580a9004900e600b802d818250ec7e6854f0fda0054ae3802d28764fe42a795c70c06085c0294035a876146c2a787ed075200d401c842902b6009201cd43b1f9a) (ReplayFast.packedGroup 6 0xd844de8b9d0de207740ed803d1242249c9d3889d01b634144aa824102c2662c06195d90b9200a201ec16717b2528201bc1a102ce192c1e480370146169443f8883274e225c4948837129e62c4acc998b0186559c3908715137a26ec5ce808f01220b1401e807a806f059c3f1864b06c207e409c83150de200dc49093a702fa036c11f82d50e9e0814b548064802b008c5e6987b05f60b7c01180c1020a2f443f7802f02ce192c2ad8fcd06c20054186831503421bc40208037124a24844b780db0e921e5414886b7098a4d0a020c4ff0a0a012201bd3dd02cd0056777801530f60bec16f80c117a2156c01b403b815a4f8a01bc167001a61c45c984c50d8605bca5040238ff650e421484ff04e6008c09b802532fa2f445e9831b008e20d2017c083130e2dec04182a90076008c0ce802f19223254646808b0ba20aa4262821f314e0bc435e80151dde325a017c2a90076008c0ce808b01062dec09b8c95006e32142148c8b330e016c40b997d18f20054171802e806f020c09b800280630354118831104a1007e0c1800b02ca03e401b819e800700c402f8041003e00c41398025008a013c00189e6809f011401882730792555c005804300060632022c041001e01f4041801f17a200c413980250792555c022981113ce0654b8582110d62013c02983491c1e382c6928e1105ce33da029cb4f16922aec67b8b50809f0f24084834901c501161e4955700160f240754041806209cc01283c900820424cbe80f3031a049a020c0312aa600c4020997d0029010600f8bd1006200941e480191a2e313c0438dd70082094c64a40418c960b8c08184f503a61be444c866312aa4d1c0ea401f806200941e49557003e0104022997d00be005406580d731c9011601881ed00a61f74020801f006200941e49557008a0674c4f804f32fa094c02b8c96809f007c01883c92aae0064027805700b1017e00b920a80b30094628404f80b20102022c041003e00c41e4955700320114cbe802500ae0bb2022c0530fba010400f8031004a65f4129804f059e011403b8f3f129e265470681e2808b192c00a82f10089013e020803132fa005400f83c92aae013a02bc04f0029014e0188041003e00941e4955732fa014c5ef8cb30dca131c9944053b2fa0054029801f009d014e00f8273004a0f2400c8ac9061a2af4cbe8253002a2a8c0fd86bf0146254c1c8982512de2acc0e8966b154e1bc41728c20808300c413980230792555c018808300be0104007801f00a6015c179847701a1015e0078349004a2f4a020c00f0fc2007c139802502ce05ec17983791e6a22cc45b81d112de20dc0309287008201ac02b4041801e010406e800a80c30bcc012806b0171017e00787e1003e00c4139802500be059c0bd806105e60de405c88b312de01ae8ed800c80bf003c018955105be017c02d8273241601ac5d68221004501ae260823480bf016c00781b500c237ccae3976c80a7007c0294059879206a2029c3c92aae002a024c373088500ee041855b010100c61e4805c804f000c00a401d80fa598c0414019844e020400e8019002e1c3caab8227126600c200cc01900be04ba00cc0530032009c7e6822700761cec1c790ec807700743878273307d009e0a383010091006600e870f028e555c0c18fcd0032174401d929506fa0dec013800b1b2a009421e866701660164031c3010029016600c8fcd00764a54113829705ba498476d826880a70074387955703063f341138053002a01645db85d1252a3b6c5d9405f804a017202cc01d0e1e051caab8fcd003200ec6578b9080a705cc03c404988ce051a01dc0172071007e387801e80633f349c297db045e0b84841401d844e01f44c3822700fa005c00e837d06f600ec0248fcd044e24cc0018edb0392071c0409775002a1594008827d07865c1c05982dc803b11345e895570032089cc3d8017003a0874018862100c5012600b805d028e04dc0248025025e555c00e8bd0809301740128d95025e089c03e813717a2009e00b80268077089c01a807c804f3f3400c8227012a000c00a834d2f8500767e6801920723a4a00ccfcd0032089c03e8807106a3b6c07d8003004e0054151801d01ea48fc11691ea803b0a8c86182ab21290066113807d00320ec437540198032089c00e93770101006600c82271db600ec113807d0032558c2ca8ed5056a0044c3d95bf2bc25c3c0f8403b844e01f41e680588033089c1e7822700be071c001807d2836089c03e805f038e000c7548fcd216e072c2b3856500a624cc651808104961edc1bf801903ce037ca7e4019844e01f43f78933002e3f3475486eb03e25dd401d8019081e5aa40118d4500920594b1a97dc80bf089c040824b00fa005c75480110026017c1bf806b0cfa07c403f856d30d60cba035c227102e01f202fc22700fa016600b8817036604c47a24053802e5414113807d035a0204126837d02620b34279816280a35664491894d124222742888751067a2134ae19401057a0052027c34f001500dea1b84ff05f604dc01282df006e10a40178bd117a6011e0b382fb002a2e4c5e280a50c92507c18b8b6905f600540b38b930de20d7c35f834f05be094c5d08b7b008e02245e581e500d5011e3ee8b7927c25762017d43709fe0054027802f002a50dc27f804f00a2005402380251b86))) (q (ReplayFast.packedGroup 5 0x2e74b949a801300c40174007852e0132001c017000e008c00140078006000401380070012030400c829705f6156c6fe81cf2ac600cc1504009800e000400c8003004e0a5c17d83070ab637f44ad4007800e000402e4007800600040138025035e04dc0c1829705f6006400f8459069e2b240a88aad15f6094c43e802e80075f3c000802732820024005800302960bfca77862f000e004a005c0250006006c00783432fb500260008027052e0b7c00a800f00160304004400b80fa4fe40054009958a0022005c2970106002caa38b07004100560138001052e009456280430002009c14b81908013005445988931b2a0024b4a89450d8a602c59540138dd60442005c00f158a365400580ff29fe03e2000c0170b5600b4183802d005200ac013806907ea0df41bd829729de0bec00293f9023e18f468682dd0026000401b849b073a4a040924037854200dc13480990556448c0fb9020806f05940fb91b723a1004e1bd837d00d2343416e83f504a600dc0e481c70aca159c0098a6f0a4e088a016c06907ea00ac0138297005a01f403a808329de044402a86652eee609caf1859500220ef41e3402d822e01a40418027052e0c24a7793f90216546c00e811d018a628c0064029804e00a41be837b00d20a5c18380050c7a343485e82970936065a014c07d010600ac013829729de015401d80290e6e01a408895e30b2a0fd43e08011096a00b200ec07d0106084419487c1003900a635b93f900fa020c0138297299e1b9416f800f02da03b44598893052e54e4aa38d6f04e20ab406697cd0052043a01dc069032d00ae03483f50dd6205c03483f5281208e4a3c9109275e03ec4038027052e00ec27f83c905be003c4a2803d00561cdc025402b81820a84b2a8c250056059201ec069004e0a5ca6793f906462c340058165005604940a7849a8057010c015956d2fae08f46a6839f013e22f48779767241100ee03483f50dd6205c03483f50dd60bfc07d8807004e07440078069052e0b7ca6793f902da0c8c07688b310d6065c01e810f007607f201ec29700d255343549079001900ee1968341026500de3758c5e80531f742d44023860e000a00ac3712d8205ea000c0830102156c1138023079200bc0b38015179a1f8c1d88029061a2af44d289a3154e06944c38bd100022aa45ec812880031bc40d2864b01461f8c1b0875102fa00040d581bd01ee20bc44085c90b822294cc5803b018500a6011801507622f34017898717a20c6c2ad803702ce192c11383c9014600a4288959900a219d4ac5954512421864048803f00ce4e9c40c976f048100a60b380a3037606843f1864b0792) (q (ReplayFast.packedGroup 2 0x4c41400580fa000600b8123002e3f340018001006a06dca77800880030014c238000800b00041f98007130e000400380e506f606fc2c5800529de050a003c00107e600042088001004e3f24008800f037e162c17f94ef27f2002c00e80072ada0032007c00129de04f406981108003005c09182370001) (ReplayFast.packedGroup 0 0xfcd000a00e40008002800b001403180388003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35934 : (runProg 6 (evenMask 217) (s35934,get4 s35934 0) p35934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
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
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h70 h74 h76 h82 h84 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R (R Z6713 u70 70) u74 74),(R u1 Z3 1)⟩,⟨(R Z995 u24 24),(R (R Z4613 u38 38) u102 102),(R Z7436 u94 94),(R Z995 u24 24)⟩,⟨(R Z1896 u38 38),Z5330,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2718 49),(R Z5847 u106 106),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3540,(R Z6875 u108 108),(R u1 Z213 1)⟩,⟨Z1262,(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z7655 u108 108),Z1262⟩,⟨Z2149,(R (R Z5455 u38 38) u102 102),Z2149,Z2149⟩,⟨(R u88 Z2892 88),(R Z6092 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3716,(R Z7006 u70 70),(R u15 Z525 15)⟩,⟨(R u76 Z1432 76),Z5125,(R Z7789 u108 108),(R u76 Z1432 76)⟩,⟨Z2349,(R Z5601 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3051 127),Z6310,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z743 79),Z3875,(R Z7134 u74 74),(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),(R Z5224 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2546 49),Z5750,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3200,Z6546,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z6735 u74 74),(R u65 Z30 65)⟩,⟨(R Z1072 u81 81),Z4720,(R Z7481 u108 108),(R Z1072 u81 81)⟩,⟨(R u104 Z2009 104),(R Z5356 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2768,(R Z5955 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z305 15),Z3593,(R (R (R Z6896 u70 70) u74 74) u108 108),(R u15 Z305 15)⟩,⟨Z1295,(R Z5057 u84 84),(R (R Z7692 u94 94) u108 108),Z1295⟩,⟨Z2210,Z5510,Z2210,Z2210⟩,⟨(R u49 Z2930 49),(R (R Z6127 u74 74) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3758,(R Z7036 u70 70),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1493,Z5146,Z7842,Z1493⟩,⟨Z2390,Z5641,Z2390,Z2390⟩,⟨Z3091,Z6412,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z762 15),Z4036,(R (R Z7163 u74 74) u108 108),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5249 u38 38) u84 84) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),(R Z5771 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3233 63),Z6579,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,(R Z6788 u108 108),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z4771 u84 84),(R Z7587 u94 94),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5381,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2805 u102 102),Z6018,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3635,(R Z6945 u70 70),(R (R Z377 u24 24) u40 40)⟩,⟨Z1363,Z5074,(R (R Z7725 u94 94) u108 108),Z1363⟩,⟨Z2250,Z5538,Z2250,Z2250⟩,⟨Z2979,(R Z6158 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z658 79),Z3799,(R Z7080 u74 74),(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5164 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2454,(R (R Z5677 u38 38) u102 102),Z2454,Z2454⟩,⟨(R Z3120 u108 108),(R Z6474 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z4279 u38 38) u102 102),Z7341,(R u82 Z907 82)⟩,⟨Z1813,(R Z5275 u84 84),Z1813,Z1813⟩,⟨Z2652,(R (R Z5794 u38 38) u102 102),Z2652,Z2652⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z160,Z3500,(R Z6837 u94 94),Z160⟩,⟨(R u88 Z1223 88),(R (R Z4817 u38 38) u102 102),Z7630,(R u88 Z1223 88)⟩,⟨(R Z2131 u106 106),Z5404,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2847 127),(R (R Z6058 u70 70) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3666,(R Z6981 u70 70),(R u65 Z447 65)⟩,⟨Z1395,Z5103,Z7755,Z1395⟩,⟨Z2326,(R (R Z5557 u38 38) u102 102),Z2326,Z2326⟩,⟨(R Z3012 u106 106),Z6255,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z695,Z3845,(R Z7116 u74 74),Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5195 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2521 49),(R (R Z5719 u38 38) u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3162 127),(R (R Z6515 u94 94) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z937,(R (R Z4517 u38 38) u102 102),(R Z7389 u108 108),Z937⟩,⟨(R Z1843 u40 40),(R Z5299 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2679,(R (R Z5812 u38 38) u102 102),Z2679,Z2679⟩,⟨(R u63 Z3271 63),(R Z6683 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R Z6719 u70 70),(R u1 Z8 1)⟩,⟨Z1044,Z4636,(R Z7443 u94 94),Z1044⟩,⟨(R Z1918 u102 102),Z5336,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z5851 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3557,Z6880,(R u65 Z238 65)⟩,⟨Z1268,(R (R Z4874 u38 38) u102 102),Z7675,Z1268⟩,⟨Z2153,Z5472,Z2153,Z2153⟩,⟨(R u104 Z2899 104),(R Z6099 u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3725,(R (R Z7022 u70 70) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u84 84),(R (R Z5129 u38 38) u102 102),Z7796,(R Z1442 u84 84)⟩,⟨Z2355,(R Z5610 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3062 127),(R Z6330 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z747 79),Z3880,(R Z7142 u74 74),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3208,(R Z6552 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R Z6739 u74 74),(R u1 Z36 1)⟩,⟨Z1084,Z4756,Z7488,Z1084⟩,⟨(R u104 Z2061 104),Z5363,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2777 u38 38),Z5970,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3602,(R Z6917 u70 70),(R u79 Z335 79)⟩,⟨Z1304,(R Z5061 u84 84),(R Z7696 u94 94),Z1304⟩,⟨Z2229,Z5518,Z2229,Z2229⟩,⟨(R u113 Z2946 113),(R Z6132 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z618,Z3762,(R Z7062 u74 74),Z618⟩,⟨(R Z1497 u94 94),Z5152,(R Z7847 u108 108),(R Z1497 u94 94)⟩,⟨(R Z2398 u102 102),(R (R Z5654 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3095,(R Z6432 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4153 u38 38) u102 102),(R Z7167 u74 74),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5259 u38 38) u84 84) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2619,Z5777,Z2619,Z2619⟩,⟨(R u63 Z3238 63),Z6587,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R Z6807 u94 94),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),(R (R Z4777 u84 84) u106 106),Z7594,(R u88 Z1159 88)⟩,⟨Z2083,(R (R Z5385 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6026,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3642,(R Z6965 u70 70),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R (R Z5079 u38 38) u102 102),(R Z7729 u94 94),Z1370⟩,⟨Z2259,(R Z5544 u106 106),Z2259,Z2259⟩,⟨Z2987,(R Z6162 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z671,Z3816,(R Z7097 u74 74),Z671⟩,⟨Z1516,(R Z5176 u106 106),Z1516,Z1516⟩,⟨(R Z2478 u40 40),Z5704,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3124,Z6487,Z3124,Z3124⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z4340,(R (R Z7348 u94 94) u108 108),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1818,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1818,Z1818⟩,⟨Z2658,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2658,Z2658⟩,⟨(R u127 Z3258 127),(R Z6654 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3508,Z6842,(R Z166 u12 12)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4837,(R Z7634 u94 94),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2137,Z5413,Z2137,Z2137⟩,⟨Z2855,(R Z6063 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R Z455 u74 74),Z3683,(R (R (R Z6987 u70 70) u94 94) u108 108),(R Z455 u74 74)⟩,⟨Z1401,Z5107,(R Z7759 u108 108),Z1401⟩,⟨Z2330,Z5565,Z2330,Z2330⟩,⟨(R Z3016 u106 106),(R Z6275 u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3854,(R (R Z7120 u74 74) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z5723 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3166 127),(R Z6524 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z961,Z4568,Z7397,Z961⟩,⟨(R u104 Z1851 104),(R Z5309 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2687,(R (R Z5816 u38 38) u102 102),Z2687,Z2687⟩,⟨(R u127 Z3291 127),Z6691,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z6723 u70 70),(R u65 Z19 65)⟩,⟨Z1051,(R Z4672 u106 106),Z7450,Z1051⟩,⟨Z1923,(R (R Z5343 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z5868,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z258,Z3563,(R (R Z6885 u70 70) u74 74),Z258⟩,⟨(R Z1285 u81 81),(R Z4887 u106 106),(R Z7680 u108 108),(R Z1285 u81 81)⟩,⟨Z2157,(R (R Z5477 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6111 u74 74),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3735,(R (R Z7028 u70 70) u108 108),(R u79 Z551 79)⟩,⟨Z1456,Z5136,(R Z7811 u108 108),Z1456⟩,⟨Z2364,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2364,Z2364⟩,⟨Z3073,Z6347,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z751 79),Z3884,(R Z7149 u74 74),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z5758 u38 38) u102 102),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3220,Z6560,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R Z6746 u74 74),(R u1 Z42 1)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z4761 u106 106),Z7577,(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 Z2065 104),Z5371,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2788,Z5991,Z2788,Z2788⟩⟩,⟨⟨(R u79 Z344 79),Z3615,(R Z6929 u70 70),(R u79 Z344 79)⟩,⟨(R u82 Z1316 82),(R (R Z5066 u84 84) u106 106),(R (R Z7707 u94 94) u108 108),(R u82 Z1316 82)⟩,⟨(R Z2238 u108 108),(R Z5525 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6140 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3767,(R Z7067 u74 74),(R u15 Z630 15)⟩,⟨Z1503,Z5156,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5661,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3101,Z6446,Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4176,(R Z7171 u74 74),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1786,(R Z5265 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2624 113),Z5784,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3245 63),Z6596,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z6817,(R u65 Z126 65)⟩,⟨Z1181,Z4785,Z7603,Z1181⟩,⟨Z2104,(R (R Z5389 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u63 Z2823 63),(R (R Z6031 u70 70) u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3649,(R Z6970 u70 70),(R u1 Z411 1)⟩,⟨Z1382,Z5084,(R Z7736 u108 108),Z1382⟩,⟨(R Z2266 u12 12),Z5548,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2991,(R Z6168 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z683,Z3827,(R Z7106 u74 74),Z683⟩,⟨Z1520,Z5185,Z1520,Z1520⟩,⟨(R Z2503 u108 108),(R Z5710 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6495 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z917,(R (R Z4388 u38 38) u102 102),(R Z7352 u94 94),Z917⟩,⟨Z1826,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1826,Z1826⟩,⟨Z2665,(R (R Z5802 u38 38) u102 102),Z2665,Z2665⟩,⟨(R u127 Z3263 127),Z6664,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3515,Z6846,(R u76 Z178 76)⟩,⟨Z1235,Z4849,(R Z7641 u94 94),Z1235⟩,⟨Z2141,(R (R Z5422 u38 38) u102 102),Z2141,Z2141⟩,⟨(R Z2881 u24 24),(R Z6078 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z480 u12 12),Z3697,(R Z6992 u70 70),(R Z480 u12 12)⟩,⟨Z1409,Z5111,Z7763,Z1409⟩,⟨Z2340,Z5573,Z2340,Z2340⟩,⟨(R u63 Z3025 63),Z6286,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z728 15),Z3861,(R (R Z7125 u74 74) u94 94),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R Z5207 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R Z5733 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3184,(R Z6528 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7418 u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨Z1860,Z5313,Z1860,Z1860⟩,⟨(R Z2696 u84 84),Z5824,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨(R u127 Z3295 127),Z6703,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z6728 u70 70),(R u65 Z24 65)⟩,⟨Z1058,Z4692,Z7459,Z1058⟩,⟨(R Z2002 u40 40),Z5351,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2755,Z5872,Z2755,Z2755⟩⟩,⟨⟨(R Z271 u38 38),Z3577,(R (R (R Z6890 u70 70) u74 74) u94 94),(R Z271 u38 38)⟩,⟨Z1289,Z4899,Z7687,Z1289⟩,⟨Z2193,Z5484,Z2193,Z2193⟩,⟨(R u49 Z2917 49),(R Z6122 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 Z599 76),Z3742,(R Z7032 u70 70),(R u76 Z599 76)⟩,⟨Z1471,(R Z5141 u106 106),(R Z7835 u108 108),Z1471⟩,⟨(R Z2372 u38 38),(R (R Z5624 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3083,(R Z6407 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z757 79),Z4000,(R Z7159 u74 74),(R u79 Z757 79)⟩,⟨(R Z1733 u38 38),(R Z5243 u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2594,Z5764,Z2594,Z2594⟩,⟨(R Z3227 u94 94),Z6567,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3399,Z6777,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z4765,(R (R Z7583 u94 94) u108 108),Z1129⟩,⟨(R u104 Z2075 104),(R Z5375 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2800 u102 102),Z5999,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z354,Z3619,(R Z6936 u70 70),Z354⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5070 u84 84),(R Z7721 u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2244,Z5532,Z2244,Z2244⟩,⟨Z2968,(R (R Z6151 u74 74) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z647 79),Z3774,(R Z7072 u74 74),(R u79 Z647 79)⟩,⟨Z1508,(R (R Z5160 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5672 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3112,Z6455,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z794 79),(R Z4244 u84 84),(R Z7327 u108 108),(R u79 Z794 79)⟩,⟨Z1791,(R (R Z5270 u84 84) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3250 127),(R Z6610 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R Z6829 u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R (R Z4804 u38 38) u102 102),Z7611,(R u88 Z1216 88)⟩,⟨Z2121,Z5396,Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R Z6042 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3658,(R (R Z6977 u70 70) u108 108),(R u1 Z423 1)⟩,⟨Z1390,Z5090,(R Z7743 u108 108),Z1390⟩,⟨Z2300,(R (R Z5553 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3002,Z6246,Z3002,Z3002⟩⟩,⟨⟨Z690,Z3831,(R Z7112 u74 74),Z690⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨(R u49 Z2513 49),Z5715,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3151 127),(R Z6503 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z926,(R Z4488 u106 106),Z7361,Z926⟩,⟨Z1833,(R (R Z5294 u84 84) u106 106),Z1833,Z1833⟩,⟨Z2670,(R (R Z5807 u38 38) u102 102),Z2670,Z2670⟩,⟨(R u63 Z3267 63),(R Z6679 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z194,Z3524,Z6854,Z194⟩,⟨Z1257,(R (R Z4859 u38 38) u102 102),(R Z7647 u108 108),Z1257⟩,⟨Z2145,(R (R Z5434 u38 38) u102 102),Z2145,Z2145⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6084 u70 70) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z484,Z3707,(R Z6998 u70 70),Z484⟩,⟨Z1424,Z5116,Z7767,Z1424⟩,⟨Z2344,(R (R Z5589 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u63 Z3037 63),Z6298,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z735 15),Z3866,(R Z7129 u74 74),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R Z5211 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z5741,Z2541,Z2541⟩,⟨Z3195,Z6535,Z3195,Z3195⟩⟩,⟨⟨Z990,(R (R Z4605 u38 38) u102 102),Z7424,Z990⟩,⟨Z1887,Z5325,Z1887,Z1887⟩,⟨Z2700,(R Z5840 u106 106),Z2700,Z2700⟩,⟨(R u127 Z3299 127),Z6708,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R Z6715 u70 70),(R u1 Z4 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4616 u38 38) u102 102),(R (R Z7439 u94 94) u108 108),(R (R Z996 u18 18) u24 24)⟩,⟨Z1911,(R (R Z5331 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z5848 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R Z6876 u108 108),(R u65 Z232 65)⟩,⟨Z1264,(R (R Z4870 u38 38) u102 102),Z7657,Z1264⟩,⟨Z2150,(R Z5457 u106 106),Z2150,Z2150⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6094 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3718,(R Z7008 u70 70),(R u15 Z531 15)⟩,⟨Z1433,Z5126,(R Z7790 u108 108),Z1433⟩,⟨Z2351,Z5604,Z2351,Z2351⟩,⟨(R u127 Z3056 127),Z6311,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z744 79),Z3876,(R Z7135 u74 74),(R u79 Z744 79)⟩,⟨Z1659,(R Z5225 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z5751,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3201,Z6547,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z6736 u74 74),(R u65 Z32 65)⟩,⟨(R Z1074 u81 81),Z4724,(R Z7482 u108 108),(R Z1074 u81 81)⟩,⟨(R u104 Z2010 104),Z5359,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2774 u38 38),(R Z5959 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3595,(R (R Z6898 u70 70) u74 74),(R u15 Z308 15)⟩,⟨Z1298,(R Z5058 u84 84),(R Z7693 u94 94),Z1298⟩,⟨Z2211,Z5511,Z2211,Z2211⟩,⟨(R u49 Z2932 49),(R (R Z6128 u74 74) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3759,(R Z7055 u74 74),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R Z1494 u94 94),Z5147,(R Z7843 u108 108),(R Z1494 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5648,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3092,Z6414,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z766 15),(R Z4121 u84 84),(R (R Z7164 u74 74) u108 108),(R u15 Z766 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5251 u84 84) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2608 49),(R Z5772 u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3234 63),Z6580,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z6790,(R u1 Z102 1)⟩,⟨(R Z1154 u24 24),(R Z4772 u84 84),Z7588,(R Z1154 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5382 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2806,Z6019,Z2806,Z2806⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3637,(R (R Z6960 u70 70) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z5075,(R (R Z7726 u94 94) u108 108),Z1364⟩,⟨Z2253,Z5539,Z2253,Z2253⟩,⟨Z2981,(R Z6159 u74 74),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z659 79),Z3810,(R Z7081 u74 74),(R u79 Z659 79)⟩,⟨Z1513,(R Z5172 u106 106),Z1513,Z1513⟩,⟨(R Z2475 u40 40),(R (R Z5678 u38 38) u102 102),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3121 u108 108),(R Z6475 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4280 u38 38) u102 102),(R Z7343 u94 94),(R u82 Z908 82)⟩,⟨Z1814,(R Z5276 u84 84),Z1814,Z1814⟩,⟨Z2654,(R (R Z5795 u38 38) u102 102),Z2654,Z2654⟩,⟨(R u127 Z3255 127),Z6620,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3501,(R Z6838 u94 94),(R Z163 u12 12)⟩,⟨(R u88 Z1224 88),(R Z4819 u106 106),Z7631,(R u88 Z1224 88)⟩,⟨(R Z2133 u106 106),Z5406,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z6059 u70 70) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3668,(R (R Z6982 u70 70) u94 94),(R u65 Z449 65)⟩,⟨Z1396,Z5104,Z7756,Z1396⟩,⟨Z2327,(R (R Z5558 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3013,Z6256,Z3013,Z3013⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z3847,(R Z7117 u74 74),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5196 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z5720 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3163 127),(R Z6519 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z940,(R (R Z4519 u38 38) u102 102),(R Z7391 u108 108),Z940⟩,⟨(R u104 Z1845 104),(R Z5301 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,(R (R Z5813 u38 38) u102 102),Z2681,Z2681⟩,⟨(R u63 Z3272 63),(R Z6686 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R (R Z6720 u70 70) u94 94),(R u1 Z9 1)⟩,⟨Z1045,(R Z4652 u106 106),Z7444,Z1045⟩,⟨(R Z1919 u102 102),Z5339,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R Z5852 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,Z6881,(R u65 Z239 65)⟩,⟨Z1277,(R (R Z4875 u38 38) u102 102),Z7677,Z1277⟩,⟨Z2154,(R (R Z5473 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6100 u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3726,(R Z7025 u70 70),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z5131 u106 106),(R Z7803 u108 108),Z1447⟩,⟨Z2358,Z5613,Z2358,Z2358⟩,⟨(R u127 Z3063 127),Z6338,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z748 79),Z3881,(R Z7143 u74 74),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5755 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3209,Z6555,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R Z6742 u74 74),(R u1 Z37 1)⟩,⟨Z1085,Z4757,(R Z7567 u94 94),Z1085⟩,⟨(R u104 Z2062 104),(R (R Z5364 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2778 u38 38),(R Z5986 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3604,(R Z6920 u70 70),(R u79 Z340 79)⟩,⟨Z1307,(R Z5062 u84 84),(R (R Z7700 u94 94) u108 108),Z1307⟩,⟨Z2235,Z5521,Z2235,Z2235⟩,⟨(R u113 Z2947 113),(R Z6135 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3763,(R (R Z7063 u74 74) u108 108),(R u15 Z619 15)⟩,⟨Z1499,Z5153,(R Z7848 u108 108),Z1499⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5656 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3096,Z6438,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4156 u38 38) u102 102),(R Z7168 u74 74),(R u79 Z786 79)⟩,⟨Z1765,(R (R Z5261 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z5779,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3239 63),Z6591,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,Z6808,(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R Z4779 u84 84),Z7595,(R u88 Z1161 88)⟩,⟨Z2084,(R (R Z5386 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6027,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3644,(R (R Z6966 u70 70) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1371,(R Z5081 u106 106),(R Z7730 u94 94),Z1371⟩,⟨Z2263,Z5545,Z2263,Z2263⟩,⟨Z2988,(R Z6163 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z676,Z3817,(R (R Z7102 u74 74) u108 108),Z676⟩,⟨Z1517,(R Z5177 u106 106),Z1517,Z1517⟩,⟨(R Z2479 u40 40),Z5706,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3125 63),Z6491,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4356,(R Z7349 u94 94),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1820,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1820,Z1820⟩,⟨Z2660,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2660,Z2660⟩,⟨(R u127 Z3259 127),(R Z6655 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3510,(R Z6843 u108 108),(R Z167 u12 12)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4838,(R (R Z7638 u94 94) u108 108),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2138,Z5414,Z2138,Z2138⟩,⟨Z2859,(R Z6067 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z465,Z3684,(R (R Z6989 u70 70) u94 94),Z465⟩,⟨Z1403,(R Z5108 u106 106),(R Z7760 u108 108),Z1403⟩,⟨Z2331,(R Z5566 u106 106),Z2331,Z2331⟩,⟨(R Z3017 u106 106),(R Z6276 u108 108),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z3858,(R (R Z7122 u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨Z1606,(R (R Z5201 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R (R Z5724 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3175,(R Z6525 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4573,(R Z7412 u94 94),(R (R Z964 u81 81) u84 84)⟩,⟨Z1854,(R Z5310 u84 84),Z1854,Z1854⟩,⟨Z2690,(R Z5817 u106 106),Z2690,Z2690⟩,⟨(R u127 Z3292 127),Z6692,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R Z6725 u70 70),(R u65 Z20 65)⟩,⟨Z1052,Z4676,Z7451,Z1052⟩,⟨Z1977,(R Z5345 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z5869,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3566,(R (R Z6886 u70 70) u74 74),Z261⟩,⟨(R Z1286 u81 81),Z4890,(R Z7681 u108 108),(R Z1286 u81 81)⟩,⟨Z2159,(R (R Z5478 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6112 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3737,(R (R Z7029 u70 70) u108 108),(R u79 Z555 79)⟩,⟨Z1464,Z5137,Z7817,Z1464⟩,⟨Z2367,(R (R Z5621 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3074,Z6348,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z752 79),Z3885,(R Z7150 u74 74),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z5759 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3224,Z6562,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R Z6747 u74 74),(R u1 Z44 1)⟩,⟨(R u88 Z1106 88),Z4762,(R Z7578 u94 94),(R u88 Z1106 88)⟩,⟨(R u104 Z2066 104),Z5372,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2790,Z5992,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3616,(R Z6931 u70 70),(R u79 Z346 79)⟩,⟨Z1318,(R Z5067 u84 84),(R Z7709 u94 94),Z1318⟩,⟨(R Z2240 u108 108),Z5528,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6147 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3769,(R Z7069 u74 74),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5157 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5662,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3106,Z6448,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4216 u84 84),(R Z7172 u74 74),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1787,(R Z5266 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z5785,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3247 63),Z6599,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z6824 u108 108),(R u65 Z127 65)⟩,⟨(R u88 Z1210 88),(R (R Z4790 u38 38) u102 102),Z7604,(R u88 Z1210 88)⟩,⟨Z2105,(R Z5390 u106 106),Z2105,Z2105⟩,⟨(R u63 Z2824 63),(R (R Z6032 u70 70) u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3651,(R (R Z6971 u70 70) u94 94),(R u1 Z414 1)⟩,⟨Z1387,Z5086,Z7738,Z1387⟩,⟨(R Z2267 u12 12),Z5550,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2992,Z6234,Z2992,Z2992⟩⟩,⟨⟨Z685,Z3828,(R (R Z7107 u74 74) u94 94),Z685⟩,⟨Z1521,Z5188,Z1521,Z1521⟩,⟨(R u49 Z2509 49),Z5711,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3137 63),(R Z6496 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z922,Z4412,Z7356,Z922⟩,⟨Z1827,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1827,Z1827⟩,⟨Z2666,(R (R Z5803 u38 38) u102 102),Z2666,Z2666⟩,⟨Z3264,Z6667,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3517,Z6847,(R u76 Z182 76)⟩,⟨Z1236,(R (R Z4850 u38 38) u102 102),(R Z7642 u94 94),Z1236⟩,⟨Z2142,Z5428,Z2142,Z2142⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6080 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z481 u12 12),Z3699,(R Z6995 u70 70),(R Z481 u12 12)⟩,⟨Z1412,Z5112,Z7764,Z1412⟩,⟨Z2341,Z5574,Z2341,Z2341⟩,⟨(R u63 Z3030 63),Z6290,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z730 15),Z3862,(R (R Z7126 u74 74) u94 94),(R u15 Z730 15)⟩,⟨(R Z1628 u24 24),(R Z5208 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R Z5734 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3188,(R Z6531 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z978,(R (R (R Z4596 u38 38) u102 102) u106 106),Z7421,Z978⟩,⟨(R u104 Z1863 104),Z5317,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2697 u84 84),Z5826,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨(R u127 Z3296 127),Z6704,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z6729 u70 70),(R u65 Z25 65)⟩,⟨Z1063,Z4696,Z7466,Z1063⟩,⟨(R u104 Z2004 104),Z5352,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2762,Z5915,Z2762,Z2762⟩⟩,⟨⟨(R Z272 u38 38),Z3578,(R (R Z6891 u70 70) u74 74),(R Z272 u38 38)⟩,⟨Z1291,Z4901,(R Z7688 u94 94),Z1291⟩,⟨Z2197,Z5487,Z2197,Z2197⟩,⟨(R u49 Z2920 49),(R Z6124 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z608 76),Z3745,(R Z7033 u70 70),(R u76 Z608 76)⟩,⟨Z1490,Z5143,(R Z7836 u108 108),Z1490⟩,⟨Z2377,Z5631,Z2377,Z2377⟩,⟨Z3085,(R Z6408 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z758,Z4004,(R Z7160 u74 74),Z758⟩,⟨(R Z1734 u38 38),(R Z5245 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2595 49),(R Z5768 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3228 u94 94),Z6568,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R Z6782 u94 94),Z88⟩,⟨Z1141,Z4766,(R Z7584 u94 94),Z1141⟩,⟨(R u104 Z2076 104),Z5377,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2801,Z6007,Z2801,Z2801⟩⟩,⟨⟨Z364,Z3620,(R (R Z6941 u70 70) u108 108),Z364⟩,⟨Z1341,(R Z5071 u84 84),(R Z7722 u94 94),Z1341⟩,⟨Z2245,(R (R Z5533 u38 38) u102 102),Z2245,Z2245⟩,⟨Z2969,(R (R Z6152 u74 74) u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z648 79),Z3789,(R Z7074 u74 74),(R u79 Z648 79)⟩,⟨Z1509,(R (R Z5161 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3115,Z6456,Z3115,Z3115⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4249 u84 84),Z7329,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R Z5272 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R (R Z5791 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3251 127),(R Z6611 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R (R Z6834 u94 94) u108 108),Z141⟩,⟨(R u88 Z1217 88),Z4812,(R Z7624 u108 108),(R u88 Z1217 88)⟩,⟨Z2122,(R Z5399 u106 106),Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R Z6050 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3661,(R Z6978 u70 70),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5093 u38 38) u102 102),Z7746,Z1392⟩,⟨Z2316,(R (R Z5554 u38 38) u102 102),Z2316,Z2316⟩,⟨Z3004,Z6248,Z3004,Z3004⟩⟩,⟨⟨Z691,Z3832,(R (R Z7113 u74 74) u108 108),Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z5716,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3152 127),(R Z6504 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z934,Z4492,(R Z7372 u108 108),Z934⟩,⟨Z1834,(R (R Z5295 u84 84) u106 106),Z1834,Z1834⟩,⟨Z2671,(R (R Z5809 u38 38) u102 102),Z2671,Z2671⟩,⟨(R u63 Z3268 63),(R Z6680 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3525,Z6855,(R u1 Z200 1)⟩,⟨Z1259,(R Z4861 u106 106),Z7649,Z1259⟩,⟨Z2146,Z5443,Z2146,Z2146⟩,⟨Z2886,(R Z6087 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R Z485 u12 12),Z3710,(R Z6999 u70 70),(R Z485 u12 12)⟩,⟨(R u76 Z1426 76),Z5117,Z7768,(R u76 Z1426 76)⟩,⟨Z2345,Z5597,Z2345,Z2345⟩,⟨(R u127 Z3045 127),Z6302,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z739 15),Z3868,(R Z7131 u74 74),(R u15 Z739 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),Z5747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3196,Z6536,Z3196,Z3196⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z4607 u38 38) u102 102),(R Z7429 u108 108),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z1892 u38 38),Z5327,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R Z5841 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨(R u127 Z3300 127),Z6710,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R Z6716 u70 70),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4620 u38 38) u102 102),(R Z7440 u94 94),Z1023⟩,⟨Z1912,(R Z5333 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z5849 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,(R Z6877 u108 108),(R u65 Z233 65)⟩,⟨Z1265,(R (R Z4871 u38 38) u102 102),(R Z7662 u108 108),Z1265⟩,⟨Z2151,(R (R Z5464 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u104 Z2897 104),(R Z6095 u70 70),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z536 u12 12),Z3719,(R Z7014 u70 70),(R Z536 u12 12)⟩,⟨(R u76 Z1436 76),Z5127,Z7794,(R u76 Z1436 76)⟩,⟨Z2352,Z5606,Z2352,Z2352⟩,⟨(R u127 Z3057 127),Z6314,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z745 79),Z3878,(R Z7136 u74 74),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5752,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3202,Z6548,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3372,(R (R Z6737 u74 74) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1075 u81 81),(R Z4751 u84 84),Z7486,(R Z1075 u81 81)⟩,⟨(R u104 Z2013 104),Z5361,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2775,(R Z5960 u74 74),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z309 15),Z3596,(R (R Z6899 u70 70) u74 74),(R u15 Z309 15)⟩,⟨Z1300,(R Z5059 u84 84),(R Z7694 u94 94),Z1300⟩,⟨Z2212,(R (R Z5512 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u113 Z2940 113),(R Z6130 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3760,(R (R Z7057 u74 74) u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1495 u94 94),(R (R Z5148 u38 38) u102 102),(R Z7845 u108 108),(R Z1495 u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5652,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3093,Z6416,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z767 15),(R Z4123 u84 84),(R (R Z7165 u74 74) u108 108),(R u15 Z767 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5257 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2609 49),(R Z5773 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3235 63),(R Z6583 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,Z6791,(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),(R Z4774 u84 84),Z7589,(R u88 Z1156 88)⟩,⟨(R u104 Z2081 104),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z2808 63),Z6022,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3639,(R Z6961 u70 70),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z5077,(R Z7727 u94 94),Z1366⟩,⟨Z2254,Z5541,Z2254,Z2254⟩,⟨Z2984,(R Z6160 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z660 79),Z3813,(R Z7095 u74 74),(R u79 Z660 79)⟩,⟨Z1514,(R Z5173 u106 106),Z1514,Z1514⟩,⟨(R Z2476 u40 40),(R (R Z5679 u38 38) u102 102),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3122 u108 108),(R Z6476 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u82 Z910 82),Z4323,(R Z7344 u94 94),(R u82 Z910 82)⟩,⟨Z1815,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1815,Z1815⟩,⟨Z2655,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2655,Z2655⟩,⟨(R u127 Z3256 127),Z6623,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z164,Z3505,Z6839,Z164⟩,⟨(R u88 Z1228 88),Z4820,Z7632,(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),Z5407,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2850 127),(R (R Z6060 u70 70) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R (R Z6983 u70 70) u94 94),(R u65 Z450 65)⟩,⟨Z1398,Z5105,Z7757,Z1398⟩,⟨Z2328,(R Z5559 u106 106),Z2328,Z2328⟩,⟨(R Z3014 u106 106),Z6260,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3848,(R (R Z7118 u74 74) u94 94),(R (R Z719 u70 70) u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5197 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z5721 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3164 127),(R Z6521 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z941,(R (R Z4520 u38 38) u102 102),Z7395,Z941⟩,⟨Z1848,(R Z5307 u84 84),Z1848,Z1848⟩,⟨Z2684,(R (R Z5814 u38 38) u102 102),Z2684,Z2684⟩,⟨(R u63 Z3273 63),(R Z6687 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R Z6721 u70 70),(R u1 Z12 1)⟩,⟨Z1046,(R Z4660 u106 106),Z7447,Z1046⟩,⟨(R Z1920 u102 102),Z5341,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z5858,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3560,Z6882,(R Z244 u70 70)⟩,⟨(R Z1282 u81 81),(R Z4883 u106 106),(R Z7678 u108 108),(R Z1282 u81 81)⟩,⟨Z2155,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2155,Z2155⟩,⟨(R u104 Z2902 104),(R Z6106 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3729,(R Z7026 u70 70),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5134,(R Z7809 u108 108),Z1452⟩,⟨Z2360,Z5615,Z2360,Z2360⟩,⟨Z3068,Z6342,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z749 79),Z3882,(R Z7144 u74 74),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5235 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5756 u38 38) u102 102),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3214,Z6558,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R Z6744 u74 74),(R u1 Z39 1)⟩,⟨Z1086,Z4758,Z7568,Z1086⟩,⟨(R u104 Z2063 104),(R Z5366 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2779 u38 38),(R Z5988 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3613,(R (R Z6921 u70 70) u94 94),(R u79 Z341 79)⟩,⟨(R Z1310 u18 18),(R Z5063 u84 84),(R Z7702 u94 94),(R Z1310 u18 18)⟩,⟨(R Z2236 u108 108),Z5522,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2952 113),(R Z6136 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3764,(R Z7064 u74 74),(R u15 Z621 15)⟩,⟨Z1501,Z5154,Z7850,Z1501⟩,⟨(R (R Z2400 u102 102) u106 106),Z5659,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3097,Z6440,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z787 79),(R Z4164 u106 106),(R Z7169 u74 74),(R u79 Z787 79)⟩,⟨Z1770,(R Z5262 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z5781,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3241 63),Z6592,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,Z6812,(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z4780 u84 84),Z7596,(R u88 Z1162 88)⟩,⟨Z2099,(R (R Z5387 u38 38) u102 102),Z2099,Z2099⟩,⟨(R u63 Z2820 63),Z6028,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z406,Z3645,(R Z6968 u70 70),Z406⟩,⟨Z1376,Z5082,(R Z7731 u94 94),Z1376⟩,⟨(R Z2264 u12 12),Z5546,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2989,(R Z6164 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z679,Z3823,(R Z7104 u74 74),Z679⟩,⟨Z1518,Z5179,Z1518,Z1518⟩,⟨(R u104 Z2494 104),Z5707,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3126 63),Z6492,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4385 u38 38) u102 102),(R Z7350 u94 94),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1821,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1821,Z1821⟩,⟨Z2662,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2662,Z2662⟩,⟨(R u127 Z3260 127),(R Z6656 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3512,Z6844,(R u76 Z172 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4840 u38 38) u102 102),(R Z7639 u94 94),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2139,Z5417,Z2139,Z2139⟩,⟨Z2860,(R Z6068 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z469,Z3686,(R (R Z6990 u70 70) u94 94),Z469⟩,⟨Z1405,Z5109,(R Z7761 u108 108),Z1405⟩,⟨Z2338,(R Z5568 u106 106),Z2338,Z2338⟩,⟨Z3018,Z6279,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z3859,(R (R (R Z7123 u74 74) u94 94) u108 108),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1618,(R Z5204 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2530 113),(R Z5725 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3177,(R Z6526 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4575,Z7413,(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z1856 104),(R Z5311 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,(R Z5819 u106 106),Z2694,Z2694⟩,⟨(R u127 Z3293 127),Z6695,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R (R Z6726 u70 70) u108 108),(R u65 Z21 65)⟩,⟨Z1053,Z4680,Z7452,Z1053⟩,⟨Z1990,Z5348,Z1990,Z1990⟩,⟨Z2750,Z5870,Z2750,Z2750⟩⟩,⟨⟨Z268,Z3572,(R (R Z6888 u70 70) u74 74),Z268⟩,⟨(R Z1287 u81 81),Z4892,Z7685,(R Z1287 u81 81)⟩,⟨Z2189,(R (R Z5479 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2912,(R Z6118 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3738,(R (R Z7030 u70 70) u108 108),(R u79 Z556 79)⟩,⟨Z1465,Z5138,(R Z7833 u108 108),Z1465⟩,⟨(R Z2369 u38 38),(R (R Z5622 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3079,Z6402,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z753 79),Z3886,(R Z7151 u74 74),(R u79 Z753 79)⟩,⟨Z1712,(R (R Z5240 u84 84) u106 106),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5760 u38 38) u102 102),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R Z3225 u94 94),Z6563,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3395,(R Z6774 u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1109 82),Z4763,(R Z7579 u94 94),(R u82 Z1109 82)⟩,⟨(R u104 Z2073 104),(R (R Z5373 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2794,Z5995,Z2794,Z2794⟩⟩,⟨⟨Z349,Z3617,(R Z6933 u70 70),Z349⟩,⟨(R u82 Z1323 82),(R Z5068 u84 84),(R Z7719 u94 94),(R u82 Z1323 82)⟩,⟨Z2241,Z5529,Z2241,Z2241⟩,⟨(R u113 Z2958 113),(R Z6148 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3771,(R Z7070 u74 74),(R u79 Z645 79)⟩,⟨Z1506,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5663 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3108,(R Z6452 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4217 u38 38) u84 84) u102 102),(R Z7296 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1788,(R Z5267 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z5788,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3248 127),Z6600,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z6826,(R u65 Z128 65)⟩,⟨(R u88 Z1211 88),Z4795,(R Z7607 u108 108),(R u88 Z1211 88)⟩,⟨Z2107,Z5393,Z2107,Z2107⟩,⟨(R u63 Z2826 63),(R Z6038 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3652,(R Z6972 u70 70),(R u1 Z415 1)⟩,⟨Z1388,Z5087,Z7739,Z1388⟩,⟨(R Z2268 u12 12),(R (R Z5551 u38 38) u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2995,Z6242,Z2995,Z2995⟩⟩,⟨⟨Z688,Z3829,(R Z7108 u74 74),Z688⟩,⟨Z1522,Z5189,Z1522,Z1522⟩,⟨(R u49 Z2510 49),Z5713,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3138 63),(R Z6498 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z924,Z4456,(R Z7357 u108 108),Z924⟩,⟨Z1828,(R Z5290 u84 84),Z1828,Z1828⟩,⟨Z2667,(R (R Z5804 u38 38) u102 102),Z2667,Z2667⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3521,(R Z6851 u108 108),(R u76 Z185 76)⟩,⟨Z1254,Z4855,Z7643,Z1254⟩,⟨Z2143,Z5430,Z2143,Z2143⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6082 u70 70) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z482 u12 12),Z3703,(R (R Z6996 u70 70) u108 108),(R Z482 u12 12)⟩,⟨Z1421,Z5114,Z7765,Z1421⟩,⟨Z2342,Z5583,Z2342,Z2342⟩,⟨(R u63 Z3031 63),Z6291,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z731 15),Z3863,(R (R Z7127 u74 74) u94 94),(R u15 Z731 15)⟩,⟨Z1629,(R Z5209 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R Z5736 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3190,(R Z6532 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z979,(R (R Z4600 u38 38) u102 102),Z7422,Z979⟩,⟨(R Z1868 u108 108),(R Z5320 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2698 u84 84),Z5836,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨(R u127 Z3297 127),Z6706,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R Z6730 u70 70),(R u65 Z27 65)⟩,⟨(R Z1070 u81 81),Z4712,Z7467,(R Z1070 u81 81)⟩,⟨(R u104 Z2006 104),Z5353,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2764,Z5930,Z2764,Z2764⟩⟩,⟨⟨(R Z273 u38 38),Z3589,(R (R Z6893 u70 70) u74 74),(R Z273 u38 38)⟩,⟨Z1292,Z4902,(R Z7689 u94 94),Z1292⟩,⟨Z2198,(R Z5490 u106 106),Z2198,Z2198⟩,⟨(R u49 Z2921 49),(R (R Z6125 u74 74) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3746,(R Z7034 u70 70),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1491,Z5144,Z7839,Z1491⟩,⟨Z2378,(R Z5634 u106 106),Z2378,Z2378⟩,⟨Z3086,Z6410,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z760 15),Z4020,(R Z7161 u74 74),(R u15 Z760 15)⟩,⟨(R Z1735 u38 38),(R Z5246 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),(R Z5769 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R Z3229 u94 94),Z6571,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,Z6783,(R u1 Z90 1)⟩,⟨Z1142,Z4767,(R Z7585 u94 94),Z1142⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5378,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2802 u102 102),(R Z6011 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z375 u40 40),Z3632,(R Z6943 u70 70),(R Z375 u40 40)⟩,⟨Z1343,(R Z5072 u84 84),(R (R Z7723 u94 94) u108 108),Z1343⟩,⟨Z2247,(R Z5535 u106 106),Z2247,Z2247⟩,⟨Z2977,(R Z6155 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z656 79),Z3793,(R (R Z7077 u74 74) u108 108),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5162 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5674 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3118 u108 108),Z6460,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4251 u84 84),Z7331,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,(R Z5273 u84 84),Z1799,Z1799⟩,⟨Z2645,(R (R Z5792 u38 38) u102 102),Z2645,Z2645⟩,⟨(R u127 Z3252 127),Z6615,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z147,Z3465,(R Z6835 u94 94),Z147⟩,⟨(R u88 Z1218 88),Z4815,(R Z7625 u108 108),(R u88 Z1218 88)⟩,⟨Z2128,(R Z5401 u106 106),Z2128,Z2128⟩,⟨(R u127 Z2841 127),(R Z6052 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z429,Z3663,(R Z6979 u70 70),Z429⟩,⟨Z1393,Z5101,Z7747,Z1393⟩,⟨Z2318,(R (R Z5555 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3006,(R Z6250 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z693,Z3842,(R Z7114 u74 74),Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5193 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z5717 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3153 127),(R Z6512 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z935,Z4500,Z7387,Z935⟩,⟨Z1838,(R (R Z5296 u84 84) u106 106),Z1838,Z1838⟩,⟨Z2673,(R (R Z5810 u38 38) u102 102),Z2673,Z2673⟩,⟨(R u63 Z3269 63),(R Z6681 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3536,Z6862,(R u1 Z201 1)⟩,⟨Z1260,Z4864,Z7650,Z1260⟩,⟨Z2147,(R (R Z5445 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u104 Z2888 104),(R Z6090 u70 70),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z512,Z3712,(R Z7000 u70 70),Z512⟩,⟨Z1427,(R (R Z5118 u38 38) u102 102),(R Z7771 u108 108),Z1427⟩,⟨Z2347,Z5598,Z2347,Z2347⟩,⟨(R u127 Z3049 127),(R Z6306 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z741 15),Z3873,(R (R Z7132 u74 74) u108 108),(R u15 Z741 15)⟩,⟨(R u88 Z1650 88),(R Z5222 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z5748,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3197,Z6538,Z3197,Z3197⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z4608 u38 38) u102 102),Z7432,(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1893 u38 38),Z5328,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),(R Z5845 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3316,Z6711,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R Z6718 u70 70),(R u1 Z6 1)⟩,⟨Z1025,Z4628,(R Z7441 u94 94),Z1025⟩,⟨Z1913,Z5334,Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R Z5850 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,Z6879,(R u65 Z237 65)⟩,⟨Z1267,(R (R Z4872 u38 38) u102 102),(R Z7673 u108 108),Z1267⟩,⟨Z2152,Z5469,Z2152,Z2152⟩,⟨(R u88 Z2898 88),(R Z6098 u70 70),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3722,(R Z7015 u70 70),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5128,Z7795,(R u76 Z1439 76)⟩,⟨Z2354,(R (R Z5608 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3061 127),Z6316,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z746 79),Z3879,(R (R Z7140 u74 74) u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5228 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z5753 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3203,(R Z6551 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z6738 u74 74),Z35⟩,⟨Z1076,Z4754,Z7487,Z1076⟩,⟨Z2029,Z5362,Z2029,Z2029⟩,⟨(R Z2776 u38 38),Z5968,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3598,(R (R Z6900 u70 70) u74 74),(R u15 Z320 15)⟩,⟨Z1301,(R Z5060 u84 84),(R Z7695 u94 94),Z1301⟩,⟨Z2214,(R Z5514 u106 106),Z2214,Z2214⟩,⟨(R u113 Z2943 113),(R Z6131 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3761,(R Z7058 u74 74),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1496 u94 94),(R Z5150 u106 106),(R Z7846 u108 108),(R Z1496 u94 94)⟩,⟨(R Z2397 u106 106),Z5653,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3094,(R Z6430 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z768 15),Z4135,(R (R Z7166 u74 74) u108 108),(R u15 Z768 15)⟩,⟨(R Z1762 u106 106),(R Z5258 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),Z5775,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3237 63),(R Z6584 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,Z6792,(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7592 u108 108),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5384 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z2811 63),Z6023,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3641,(R Z6962 u70 70),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,Z5078,(R Z7728 u94 94),Z1369⟩,⟨Z2256,(R (R Z5542 u38 38) u102 102),Z2256,Z2256⟩,⟨Z2986,(R Z6161 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z669,Z3814,(R (R Z7096 u74 74) u94 94),Z669⟩,⟨Z1515,(R Z5174 u106 106),Z1515,Z1515⟩,⟨Z2477,(R Z5692 u106 106),Z2477,Z2477⟩,⟨(R Z3123 u108 108),Z6486,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R Z4336 u38 38) u102 102),(R Z7347 u94 94),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1817,(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),Z1817,Z1817⟩,⟨Z2656,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2656,Z2656⟩,⟨(R u127 Z3257 127),Z6627,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3506,Z6840,(R Z165 u12 12)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4825,(R Z7633 u94 94),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2135,Z5411,Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R Z6062 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3680,(R (R Z6986 u70 70) u94 94),(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5106 u38 38) u102 102),Z7758,Z1399⟩,⟨Z2329,Z5560,Z2329,Z2329⟩,⟨(R Z3015 u106 106),Z6272,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z3849,(R (R Z7119 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5198 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z5722 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3165 127),(R Z6522 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z960,(R Z4564 u106 106),Z7396,Z960⟩,⟨(R u104 Z1850 104),(R Z5308 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2685,(R (R Z5815 u38 38) u102 102),Z2685,Z2685⟩,⟨(R u63 Z3274 63),(R Z6688 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6722 u70 70),(R u1 Z18 1)⟩,⟨Z1048,(R Z4668 u106 106),(R Z7448 u108 108),Z1048⟩,⟨(R Z1922 u102 102),Z5342,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z5862,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3561,Z6883,Z249⟩,⟨(R Z1283 u81 81),(R Z4885 u106 106),(R Z7679 u108 108),(R Z1283 u81 81)⟩,⟨Z2156,(R (R Z5475 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u88 Z2903 88),(R Z6110 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3733,(R (R Z7027 u70 70) u108 108),(R u79 Z550 79)⟩,⟨Z1454,Z5135,(R Z7810 u108 108),Z1454⟩,⟨Z2361,Z5616,Z2361,Z2361⟩,⟨Z3071,Z6346,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z750 79),Z3883,(R (R Z7147 u74 74) u108 108),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z5757 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3215,Z6559,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R Z6745 u74 74),(R u1 Z40 1)⟩,⟨Z1096,(R (R Z4759 u38 38) u102 102),(R Z7573 u108 108),Z1096⟩,⟨(R u104 Z2064 104),Z5369,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2781,Z5990,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z343 79),Z3614,(R Z6928 u70 70),(R u79 Z343 79)⟩,⟨(R Z1314 u18 18),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z7703 u94 94),(R Z1314 u18 18)⟩,⟨(R Z2237 u108 108),(R (R Z5523 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2953 113),(R Z6139 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3765,(R Z7066 u74 74),(R u15 Z622 15)⟩,⟨Z1502,Z5155,Z7852,Z1502⟩,⟨Z2401,Z5660,Z2401,Z2401⟩,⟨Z3099,Z6442,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z788 79),Z4168,(R Z7170 u74 74),(R u79 Z788 79)⟩,⟨Z1783,(R Z5264 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z5783,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3244 63),Z6595,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z6816,(R u65 Z118 65)⟩,⟨(R u88 Z1165 88),(R Z4783 u84 84),(R Z7600 u108 108),(R u88 Z1165 88)⟩,⟨Z2102,(R (R Z5388 u38 38) u102 102),Z2102,Z2102⟩,⟨(R u63 Z2821 63),(R (R Z6030 u70 70) u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,(R Z6969 u70 70),(R u1 Z408 1)⟩,⟨Z1381,Z5083,(R Z7732 u94 94),Z1381⟩,⟨(R Z2265 u12 12),Z5547,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2990,(R Z6166 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z682,Z3826,(R Z7105 u74 74),Z682⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨(R u104 Z2495 104),(R (R Z5708 u38 38) u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3127 63),(R Z6494 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u82 (R Z915 u81 81) 82),(R (R Z4387 u38 38) u102 102),(R Z7351 u94 94),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1822,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1822,Z1822⟩,⟨Z2664,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2664,Z2664⟩,⟨(R u127 Z3261 127),Z6663,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3514,Z6845,(R u76 Z176 76)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z4848,(R Z7640 u94 94),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2140,Z5421,Z2140,Z2140⟩,⟨Z2870,(R Z6071 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z478,Z3688,(R (R Z6991 u70 70) u94 94),Z478⟩,⟨Z1407,Z5110,(R Z7762 u108 108),Z1407⟩,⟨Z2339,(R Z5571 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3024 63),Z6284,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z727 15),Z3860,(R (R Z7124 u74 74) u94 94),(R u15 Z727 15)⟩,⟨Z1619,(R Z5206 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2531 113),(R Z5732 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3182,(R Z6527 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z4592 u38 38) u102 102),Z7415,(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z1857 104),(R Z5312 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2695 u84 84),(R Z5821 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨(R u127 Z3294 127),Z6702,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z6727 u70 70),(R u65 Z23 65)⟩,⟨Z1057,Z4688,Z7458,Z1057⟩,⟨(R Z2001 u40 40),Z5350,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2753,Z5871,Z2753,Z2753⟩⟩,⟨⟨(R Z270 u38 38),Z3575,(R (R Z6889 u70 70) u74 74),(R Z270 u38 38)⟩,⟨Z1288,Z4893,Z7686,Z1288⟩,⟨Z2191,(R (R Z5480 u38 38) u102 102),Z2191,Z2191⟩,⟨(R u49 Z2914 49),(R Z6120 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3739,(R Z7031 u70 70),(R u79 Z557 79)⟩,⟨Z1470,(R (R Z5139 u38 38) u102 102),(R Z7834 u108 108),Z1470⟩,⟨(R Z2370 u38 38),(R (R Z5623 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3082,(R Z6405 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z754 79),Z3934,(R (R Z7158 u74 74) u108 108),(R u79 Z754 79)⟩,⟨Z1726,(R Z5241 u84 84),Z1726,Z1726⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5761 u106 106),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R Z3226 u94 94),Z6566,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,Z6776,(R u65 Z65 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z4764,(R Z7580 u94 94),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 Z2074 104),Z5374,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2797,Z5996,Z2797,Z2797⟩⟩,⟨⟨Z353,Z3618,(R Z6934 u70 70),Z353⟩,⟨(R u82 Z1329 82),(R Z5069 u84 84),(R Z7720 u94 94),(R u82 Z1329 82)⟩,⟨Z2243,Z5531,Z2243,Z2243⟩,⟨Z2965,(R (R Z6150 u74 74) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z646 79),Z3773,(R (R Z7071 u74 74) u94 94),(R u79 Z646 79)⟩,⟨Z1507,(R (R Z5159 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5671,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3110,Z6454,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z792 79),(R Z4240 u84 84),(R Z7321 u94 94),(R u79 Z792 79)⟩,⟨Z1789,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3249 127),Z6607,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,Z6827,(R u65 Z129 65)⟩,⟨(R u88 Z1212 88),Z4798,Z7610,(R u88 Z1212 88)⟩,⟨Z2108,Z5395,Z2108,Z2108⟩,⟨(R u127 Z2834 127),(R Z6040 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3654,(R Z6973 u70 70),(R u1 Z420 1)⟩,⟨Z1389,Z5088,Z7740,Z1389⟩,⟨Z2295,(R (R (R Z5552 u38 38) u102 102) u106 106),Z2295,Z2295⟩,⟨Z2998,Z6244,Z2998,Z2998⟩⟩,⟨⟨Z689,Z3830,(R Z7110 u74 74),Z689⟩,⟨Z1525,Z5190,Z1525,Z1525⟩,⟨(R u49 Z2511 49),Z5714,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3140 63),(R Z6500 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z925,Z4460,Z7360,Z925⟩,⟨Z1832,(R (R Z5292 u84 84) u106 106),Z1832,Z1832⟩,⟨Z2668,(R (R Z5805 u38 38) u102 102),Z2668,Z2668⟩,⟨(R u63 Z3266 63),(R Z6675 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3522,Z6853,(R Z190 u84 84)⟩,⟨Z1256,Z4858,Z7646,Z1256⟩,⟨Z2144,Z5431,Z2144,Z2144⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6083 u70 70) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z483 u12 12),Z3706,(R Z6997 u70 70),(R Z483 u12 12)⟩,⟨(R u76 Z1423 76),Z5115,Z7766,(R u76 Z1423 76)⟩,⟨Z2343,Z5587,Z2343,Z2343⟩,⟨(R u63 Z3036 63),Z6292,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z732 15),Z3864,(R Z7128 u74 74),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R Z5210 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5737 u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3194,Z6534,Z3194,Z3194⟩⟩,⟨⟨Z980,(R (R Z4604 u38 38) u102 102),(R Z7423 u94 94),Z980⟩,⟨Z1871,Z5323,Z1871,Z1871⟩,⟨(R Z2699 u84 84),(R Z5839 u106 106),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨(R u127 Z3298 127),Z6707,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,(R Z6732 u74 74),(R u65 Z28 65)⟩,⟨(R Z1071 u81 81),Z4716,(R Z7480 u108 108),(R Z1071 u81 81)⟩,⟨(R u104 Z2007 104),(R (R Z5354 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2766,(R Z5954 u70 70),Z2766,Z2766⟩⟩,⟨⟨Z300,Z3591,(R (R Z6895 u70 70) u74 74),Z300⟩,⟨Z1294,Z4903,(R Z7691 u94 94),Z1294⟩,⟨Z2205,Z5509,Z2205,Z2205⟩,⟨(R u49 Z2927 49),(R (R Z6126 u74 74) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3756,(R Z7035 u70 70),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1492,Z5145,Z7841,Z1492⟩,⟨Z2384,(R Z5636 u106 106),Z2384,Z2384⟩,⟨Z3087,Z6411,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z761 15),Z4028,(R Z7162 u74 74),(R u15 Z761 15)⟩,⟨Z1736,(R Z5247 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2597 49),(R Z5770 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3232 63),Z6572,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z6784,(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z4770 u84 84),(R Z7586 u94 94),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5380,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2803 u102 102),Z6015,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3633,(R Z6944 u70 70),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z5073,(R (R Z7724 u94 94) u108 108),Z1356⟩,⟨Z2248,Z5536,Z2248,Z2248⟩,⟨Z2978,(R Z6156 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z657 79),Z3794,(R Z7079 u74 74),(R u79 Z657 79)⟩,⟨Z1511,(R (R Z5163 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5676 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3119,(R Z6473 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4277 u38 38) u102 102),(R Z7338 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,(R Z5274 u84 84),Z1812,Z1812⟩,⟨Z2647,(R (R Z5793 u38 38) u102 102),Z2647,Z2647⟩,⟨(R u127 Z3253 127),Z6618,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z153,Z3498,(R Z6836 u94 94),Z153⟩,⟨(R u88 Z1222 88),Z4816,(R Z7626 u108 108),(R u88 Z1222 88)⟩,⟨(R Z2130 u106 106),(R Z5402 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2846 127),(R Z6054 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3665,(R Z6980 u70 70),(R u65 Z446 65)⟩,⟨Z1394,Z5102,(R Z7754 u108 108),Z1394⟩,⟨Z2319,(R (R Z5556 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3009,Z6254,Z3009,Z3009⟩⟩,⟨⟨Z694,Z3843,(R Z7115 u74 74),Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5194 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3154 127),(R (R Z6514 u94 94) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z936,Z4512,(R Z7388 u108 108),Z936⟩,⟨(R Z1841 u40 40),(R (R Z5297 u84 84) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2678,(R (R Z5811 u38 38) u102 102),Z2678,Z2678⟩,⟨(R u63 Z3270 63),(R Z6682 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3539,Z6873,(R u1 Z211 1)⟩,⟨Z1261,Z4866,Z7651,Z1261⟩,⟨Z2148,Z5453,Z2148,Z2148⟩,⟨(R u104 Z2891 104),(R Z6091 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3715,(R (R Z7004 u70 70) u108 108),(R u15 Z524 15)⟩,⟨(R u76 Z1430 76),(R Z5120 u106 106),(R Z7788 u108 108),(R u76 Z1430 76)⟩,⟨Z2348,(R (R Z5599 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3050 127),(R Z6308 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z742 79),Z3874,(R Z7133 u74 74),(R u79 Z742 79)⟩,⟨(R u88 Z1652 88),(R Z5223 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2544 49),Z5749,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3198,Z6539,Z3198,Z3198⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R (R Z4612 u38 38) u102 102),(R Z7434 u94 94),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z1894 u38 38),Z5329,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2713 49),(R Z5846 u106 106),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3317,Z6712,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35934 ok35934)
