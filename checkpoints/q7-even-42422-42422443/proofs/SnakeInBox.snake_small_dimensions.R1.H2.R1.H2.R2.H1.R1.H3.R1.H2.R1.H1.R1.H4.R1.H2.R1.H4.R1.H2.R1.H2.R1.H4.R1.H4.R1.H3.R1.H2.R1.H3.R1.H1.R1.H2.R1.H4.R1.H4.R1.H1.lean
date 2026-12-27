import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s32086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 891794094777892884) (lf 90117)) (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 125358017388738) (lf 981902372551442476) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047258149) (lf 882810542942093372) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3162451) (lf 846766895268331556) (lf 5033271307)) (node (lf 837765199679471754) (lf 927820693310341136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140427) (lf 963882476215369804) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974501) (lf 1099000919121363032) (lf 1974501) (lf 1974501))) (node (node (lf 720655664502898824) (lf 918823943845543952) (lf 882798990016839722) (lf 720655664502898824)) (node (lf 33538930286629) (lf 837755298235498524) (lf 33538930286629) (lf 33538930286629)) (node (lf 133605361377491) (lf 990896930777956364) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 7453286321284087955464) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 100066497314860) (lf 972880879511273532) (lf 14698111115)) (node (lf 103916399583387) (lf 1080969471201902632) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191374874) (lf 860290894061338662) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 747674509326467084) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3408175) (lf 8560172037099036901396) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 963877535526600768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151111) (lf 864786791604420654) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 122608700489796) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 3440993) (lf 972867685371740196) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 9150395787665754980368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793849485) (lf 860277697908342792) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7969624018563054534664) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 810737553593761820) (lf 1044932977064607794) (lf 1220629)) (node (lf 134702322573461) (lf 8043708243428550230044) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076869) (lf 882810540257738772) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077753) (lf 7305757404690416893960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 131954482479148) (lf 1044942872669454404) (lf 86322065875085)) (node (lf 33539064438813) (lf 1080983764853276712) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869901) (lf 1099000915765919782) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 8560136003903971360780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 6567788577942053109796) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 113262784577614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047012361) (lf 927840484922605620) (lf 7047012361) (lf 7047012361)) (node (lf 62129454227497) (lf 1044957722384859206) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918813498284261508) (lf 3539313) (lf 801731996895559718) (lf 918813498284261508)) (node (lf 16107700398) (lf 918820090991149084) (lf 16107700398) (lf 16107700398)) (node (lf 1071978770998018190) (lf 1004418174752014344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 8559955857719852957704) (lf 1990771) (lf 1990771))) (node (node (lf 1237139) (lf 1080953531236483100) (lf 972880879511109688) (lf 1237139)) (node (lf 65424633258023) (lf 119852807585832) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713690646) (lf 1099000914557960212) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445854497302812360920) (lf 7748542312855034740744) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414157133615939732) (lf 963877534318641198) (lf 7969939304621831503942) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 1116991671687872556) (lf 12685058205) (lf 12685058205)) (node (lf 6241853521) (lf 860290894866645042) (lf 6241853521) (lf 6241853521)) (node (lf 3162371) (lf 1098955282677628940) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 6936777502612443775012) (lf 11208302727)) (node (lf 57727112224777) (lf 1080983768276009050) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 1116992771199762486) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 122610311200848) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706439) (lf 113260637044803) (lf 882796791798988838) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 6641611578635998052380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 925777) (lf 1004400582834143244) (lf 925777) (lf 925777)) (node (lf 2007157) (lf 747672310303211528) (lf 2007157) (lf 2007157))) (node (node (lf 87970997764232) (lf 112163272884264) (lf 127550328799288) (lf 87970997764232)) (node (lf 66524816023607) (lf 837769590141796392) (lf 66524816023607) (lf 66524816023607)) (node (lf 729175) (lf 105014366961700) (lf 729175) (lf 729175)) (node (lf 2056437) (lf 666609714423037964) (lf 2056437) (lf 2056437))) (node (node (lf 1269903) (lf 1116999922052169780) (lf 1099005860212703312) (lf 1269903)) (node (lf 11806492703664705568800) (lf 981890277923356716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 107764957872184) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 6936723450620822208532) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 990873288056438804) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 963872585778118714) (lf 12953329809) (lf 12953329809)) (node (lf 1026932878448541828) (lf 1117024657037197356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 972882535489667132) (lf 1908965) (lf 1908965))) (node (node (lf 9597722763) (lf 3359063) (lf 9002857874867945439268) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 810727101253910544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 1117005965339295822) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957100675276) (lf 1099005865245966440) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 5570207763) (lf 107212048072720) (lf 1098971775351849002) (lf 5570207763)) (node (lf 64325255864357) (lf 7527136358968959959068) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970752647314) (lf 1098983321835044876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 8560090965708674318344) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 105564055535660) (lf 8560262131081817030716) (lf 15944730714125)) (node (lf 138001260044443) (lf 981896874993221672) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733373595) (lf 909832139229970470) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 765688907835981836) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1044916484390387732) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 7084369478396991160372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 990899682979577924) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 8117513238520078680100) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 7600977371862391160848) (lf 11745452175) (lf 11745452175)) (node (lf 13758931085) (lf 860285394489851912) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161132323209296) (lf 6051198663690790535176) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981059645553156114) (lf 837759151358033948) (lf 882803388868755506) (lf 10182981059645553156114)) (node (lf 134702322458773) (lf 1080949679992766492) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 909832138022010900) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 7305793433487435923464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 878300895061114926) (lf 8560235113882099269700) (lf 121506572230797)) (node (lf 33538661785629) (lf 819750793317302316) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 1004410480452206634) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 7969876222341210996748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7305658340891777351716) (lf 13221601413)) (node (lf 1035927981531652258) (lf 1080977171206242382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047159877) (lf 9150512901047276126260) (lf 7047159877) (lf 7047159877)) (node (lf 7584161833) (lf 972888583004946506) (lf 7584161833) (lf 7584161833))) (node (node (lf 1171471) (lf 3342709) (lf 882796790993584166) (lf 1171471)) (node (lf 16107700368) (lf 783712100156801052) (lf 16107700368) (lf 16107700368)) (node (lf 62127843434573) (lf 1044940126038065160) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255332435) (lf 738665109437841416) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282159251) (lf 13086588968) (lf 107757508788280) (lf 12282159251)) (node (lf 100617327796375) (lf 819750793317302312) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 860285396368900132) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 945830694042075144) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270359) (lf 819754099167117364) (lf 945866977925791818) (lf 270359)) (node (lf 516155) (lf 927841584031383596) (lf 516155) (lf 516155)) (node (lf 1585337443753263136) (lf 1004411580500721714) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3285391) (lf 6567779561946705330196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 7969795170742057713700) (lf 11208417415)) (node (lf 32438747504683) (lf 702640709391581200) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 9150449853951027707962) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 134155384815696) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907356971112272592904) (lf 107212047712272) (lf 9002893904764476096550) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 6862999529118679597084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 882810539720867852) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272185396) (lf 8560036922513145774088) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 118757994430600) (lf 13086916648) (lf 1044953867785797688) (lf 118757994430600)) (node (lf 66524279119913) (lf 100061195714600) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901717) (lf 972882533879054372) (lf 8120901717) (lf 8120901717)) (node (lf 2105589) (lf 6125057699778824273932) (lf 2105589) (lf 2105589))) (node (node (lf 1564823) (lf 918841538581725238) (lf 9003002015344788996178) (lf 1564823)) (node (lf 1597507) (lf 112155823800364) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 12818448440) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 8560036929110215540756) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7305757411287486660628) (lf 1335429)) (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 7527082325669036064814) (lf 5302181895) (lf 5302181895)) (node (lf 2007269) (lf 1098983325056270396) (lf 2007269) (lf 2007269))) (node (node (lf 11476787339) (lf 3359067) (lf 7969876235535350530084) (lf 11476787339)) (node (lf 33538124849165) (lf 79170474704912) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 981902372551442516) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 6272523563778688778248) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 7305793452179133595690) (lf 10403094675)) (node (lf 64325524299797) (lf 9150449837458353291292) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610195) (lf 860278798225293332) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 891787497708126216) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 113260637044780) (lf 7969885260326791331908) (lf 33537319477261)) (node (lf 9224227824150619963546) (lf 981897974504865832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 1004418176765280294) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 801717704855011340) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 8560235087493820203028) (lf 1409392645)) (node (lf 1026919682161262724) (lf 927853686511222860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973270597) (lf 837768492375031860) (lf 5973270597) (lf 5973270597)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3342691) (lf 8560262117887677497380) (lf 112709673787531)) (node (lf 16040452239) (lf 8855364976076177129488) (lf 16040452239) (lf 16040452239)) (node (lf 44535523139655) (lf 882810539452432392) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 666607515399782408) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312403) (lf 918823944650850332) (lf 972875381953134642) (lf 10537312403)) (node (lf 1098977826827436180) (lf 98959536521256) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327672045589) (lf 945860935041040404) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 9002893888271801679880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914654638221) (lf 864786796906020910) (lf 9002983993249698086980) (lf 103914654638221)) (node (lf 106115557187741) (lf 95663149137964) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839352759550854397980) (lf 1004418177033715754) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8657969217) (lf 7969885229540465754124) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3506497) (lf 8117315080136474017828) (lf 1105927)) (node (lf 31338833174565) (lf 117660831105108) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973352457) (lf 1116991671688134708) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803301) (lf 1044957722653294666) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3449251) (lf 990883183661088806) (lf 5301985295)) (node (lf 63225878470707) (lf 864776894657429532) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465169) (lf 860268902083624972) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 7453223270889304653832) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 107214463729704) (lf 1098986069003108408) (lf 14429905047)) (node (lf 1107989974220161190) (lf 864790088797028392) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 860290893927120932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 1098953083654373384) (lf 2056427) (lf 2056427))) (node (node (lf 188431) (lf 864790095440904244) (lf 1098989367538090058) (lf 188431)) (node (lf 1564859) (lf 864793387331960876) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 972882534818578482) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3391821) (lf 846766893926121508) (lf 1122313)) (node (lf 32438747488267) (lf 7526974222785304559632) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813212455051) (lf 9150503900445091135552) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925291) (lf 1044950575089516626) (lf 1925291) (lf 1925291))) (node (node (lf 10035389081661512712200) (lf 878297594512916496) (lf 8560235097389424853030) (lf 10035389081661512712200)) (node (lf 31339638579221) (lf 8855247889082935050268) (lf 31339638579221) (lf 31339638579221)) (node (lf 63228026200147) (lf 909832137485139980) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 7453250292487068925960) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107389979) (lf 131952334995496) (lf 7453367414664683094076) (lf 6107389979)) (node (lf 1531963) (lf 918836583665713192) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1044957720103157796) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 6936714439023520940044) (lf 2007229) (lf 2007229))) (node (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 9003056064037875679324) (lf 8191210140627507527822)) (node (lf 680003) (lf 1117004865827602476) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 118760074313784) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 801722101290909716) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 882786896194338836) (lf 1335431)) (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 9150395804158429397038) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 909834889686761540) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3293533) (lf 891802891542118436) (lf 13624500363)) (node (lf 1351112876580175884) (lf 7600869285471334072336) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 121509793849541) (lf 1117024657037197396) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 7305541231908302716936) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 89620667007004) (lf 1044928579018293290) (lf 14161207443)) (node (lf 103915996995733) (lf 8043699236229295472668) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 1004400583371014164) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 990866690986672136) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 117658683621420) (lf 8117477227315245695044) (lf 51131384569869)) (node (lf 35738222026797) (lf 131948912214056) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029609626) (lf 1004423674323501094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1044912086343680012) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 8560280123490093989908) (lf 4630683653)) (node (lf 30239321546759) (lf 981896882039767116) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047094343) (lf 9150449850652492824628) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3441009) (lf 9003056033251550101540) (lf 112710479126669)) (node (lf 16174817455) (lf 810733698323644444) (lf 16174817455) (lf 16174817455)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 7453151213295266594824) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925125) (lf 89620667334684) (lf 9002983983354093436978) (lf 12147925125)) (node (lf 31339772796967) (lf 112155286667304) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1004423673115541524) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 8117459179931387346952) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 927837191689322542) (lf 7969903275824812474438) (lf 121508719730837)) (node (lf 12685107357) (lf 918833285130780716) (lf 12685107357) (lf 12685107357)) (node (lf 121510666272924) (lf 1044940128319766570) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105537) (lf 945832893065330700) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 765702101975515172) (lf 4764917767)) (node (lf 57728185999399) (lf 131954482479188) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 122609640030288) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13892722831) (lf 3416479) (lf 7748479278952925855782) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 963856087935975452) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 663629) (lf 860278797688422412) (lf 663629) (lf 663629)) (node (lf 16846315731) (lf 8560027915313891016712) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805747849) (lf 107214866432040) (lf 1044943972181000248) (lf 10805747849)) (node (lf 35737953558581) (lf 963869282075574312) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 891817740586237988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 8560262102494514708488) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 107214463991860) (lf 990910671452045392) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1116994970222805036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 1098983324385181746) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 8117306064141126238228) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9731907717) (lf 3440975) (lf 972867685371543588) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 79167790317584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 9150666030031676768320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 990910678095855704) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 878301992559493136) (lf 9003001991155533185062) (lf 88520417976457)) (node (lf 64325524299827) (lf 819740899725983772) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618214931) (lf 945860934504169484) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 8560054936911655288840) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698127515) (lf 95668450738220) (lf 8560172059089269456956) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 918839882200645672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 860285396503117862) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 9002749775282748817420) (lf 1056891) (lf 1056891))) (node (node (lf 4362346513) (lf 864793393975787578) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 117653516222508) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 127556167467064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7969795161945964691476) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 81369229623316) (lf 155653)) (node (lf 12953329821) (lf 927848738104918074) (lf 12953329821) (lf 12953329821)) (node (lf 112163408068740) (lf 1080981565829988396) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852564549) (lf 1004410481660166204) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3227987) (lf 7969840206738331500580) (lf 5033287691)) (node (lf 1053944579064422562) (lf 981863889644093456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388921869) (lf 981896874993287244) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175112397) (lf 1044957723861254236) (lf 16175112397) (lf 16175112397))) (node (node (lf 1204243) (lf 918841536031588368) (lf 93463857528874) (lf 1204243)) (node (lf 33538930286613) (lf 8043618171436002656284) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089990970954113218) (lf 1004423672578670604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 801715505831755784) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 107214597963820) (lf 990895278289190972) (lf 14698373275)) (node (lf 138001394393259) (lf 1116998268757737512) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696388745191309338) (lf 882810541465698342) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 974959) (lf 8560036924712169029644) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3440943) (lf 9002893894868871446548) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 981890282822516800) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127007486173319) (lf 9150449847353957941294) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3473761) (lf 990882084149657636) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 819734302656217104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 1004392885984198664) (lf 13758980237) (lf 13758980237)) (node (lf 16040714415) (lf 8117197971152999383048) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 1098976173398360114) (lf 46732801187861)) (node (lf 103915996881045) (lf 8855364982673246896156) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672078421) (lf 1004410478975811604) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 846751502105542664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 136350381572140) (lf 1098986069003206724) (lf 103914386186389)) (node (lf 35738221977645) (lf 1117012562409111592) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869853) (lf 860285396771553322) (lf 6241869853) (lf 6241869853)) (node (lf 1827007) (lf 7305793435686459179020) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 747687701855387684) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 963883583041880142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352517) (lf 7896134304032744914996) (lf 5973352517) (lf 5973352517)) (node (lf 8121032805) (lf 1099000917913403462) (lf 8121032805) (lf 8121032805))) (node (node (lf 918820095555379338) (lf 3178869) (lf 6936777503711955402790) (lf 918820095555379338)) (node (lf 16107552912) (lf 85767544438812) (lf 16107552912) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 1004421473286946824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 9002677715489687502856) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237127) (lf 1080971123422527516) (lf 1044938474622779448) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 131948911886376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 860278799299035172) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284712) (lf 8117477194329896861704) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615939724) (lf 981891932828155950) (lf 8117540278809540624454) (lf 8117414157133615939724)) (node (lf 864795044787683484) (lf 837769590141796396) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1585337443753328720) (lf 1004406082942500914) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3187075) (lf 8117513225325939146764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 7231925407792333471780) (lf 13355786375)) (node (lf 57728185999369) (lf 1080983770423492698) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385855918146) (lf 7527136375461634375738) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960491) (lf 127556167467088) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892968591) (lf 734172510832263184) (lf 7748515307749944885286) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 6715398554930970476572) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 663569) (lf 105012756152332) (lf 663569) (lf 663569)) (node (lf 66528305913909) (lf 7748380183268449107976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118757994446996) (lf 113260637044776) (lf 134148203872312) (lf 118757994446996)) (node (lf 66524279136297) (lf 864791188308672552) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901719) (lf 122606553006116) (lf 8120901719) (lf 8120901719)) (node (lf 16846332093) (lf 6936642381429482881036) (lf 16846332093) (lf 16846332093))) (node (node (lf 1564827) (lf 837769597188259894) (lf 8117540285406610391122) (lf 1564827)) (node (lf 12953559201) (lf 1080969471201902636) (lf 12953559201) (lf 12953559201)) (node (lf 1876163) (lf 122608700391480) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1044916484390191124) (lf 1106053)) (node (lf 1335331) (lf 981886984287633466) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 6715425586424339398702) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 990896933999181884) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3408215) (lf 7305793448880598712356) (lf 10403029131)) (node (lf 33538124898341) (lf 819734300642869264) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140421) (lf 8043744299713359953998) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1099005867393450088) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 963877532305375248) (lf 846770193803214890) (lf 3422773267)) (node (lf 64325255864341) (lf 864776895999770652) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 1099000914021089292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025429) (lf 107215269134380) (lf 9002983988851651575868) (lf 33537051025429)) (node (lf 7010609527555859234970) (lf 1080976068271767592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 105014501179430) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 7969759128750899150860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3227955) (lf 1098959680724140052) (lf 872488965)) (node (lf 98967120789636) (lf 1116998271643877440) (lf 98967120789636) (lf 98967120789636)) (node (lf 1035945575395639430) (lf 819754093865517108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1004423676336767044) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 8560235096289913225252) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 918813494458548240) (lf 16040452267) (lf 16040452267)) (node (lf 14832738445) (lf 105012487716872) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723048) (lf 6124985639985762959368) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182981059645083369476) (lf 878304192388087836) (lf 8560172053591711318066) (lf 10182981059645083369476)) (node (lf 846776247694688404) (lf 1116978477548601372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64327403610133) (lf 1004413777510744084) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 882780299124572168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730843) (lf 819750800632234030) (lf 9002956971651933814852) (lf 121508719730843)) (node (lf 11658630518499585720364) (lf 837765192095219756) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241820749) (lf 1004411579963850794) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 8117450174931155845132) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 747687703466000420) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1080977173353726030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973254153) (lf 963869282075836468) (lf 5973254153) (lf 5973254153)) (node (lf 8121032745) (lf 1004421477716131914) (lf 8121032745) (lf 8121032745))) (node (node (lf 3154255887) (lf 3252619) (lf 891803990382542886) (lf 3154255887)) (node (lf 1466419) (lf 810733698323677212) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 1044957718224109576) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 6936714436824497684488) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 95668450738216) (lf 945863679390810168) (lf 14429642899)) (node (lf 135801968418983) (lf 1116988373152940072) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 1004400584444756004) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180968664) (lf 972852292208951304) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 270351) (lf 878301994975412276) (lf 972888576092667978) (lf 270351)) (node (lf 516151) (lf 100061195714604) (lf 516151) (lf 516151)) (node (lf 1585337443484827680) (lf 105015306485810) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3293443) (lf 738671706507608084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 8117369123332002562084) (lf 13355901063)) (node (lf 58827026571307) (lf 702640709660016656) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 927843783457488954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958123) (lf 972892981051457618) (lf 1958123) (lf 1958123))) (node (node (lf 10035389073414974177288) (lf 89619861700624) (lf 8560181054193896308774) (lf 10035389073414974177288)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1004410478438940684) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434528969722038816768052) (lf 6567806576947399835656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 117658683621416) (lf 1098997064119550008) (lf 1269787)) (node (lf 66524816023593) (lf 1080963973643681832) (lf 66524816023593) (lf 66524816023593)) (node (lf 991321) (lf 990896932388569124) (lf 991321) (lf 991321)) (node (lf 2105565) (lf 6272631652368769122316) (lf 2105565) (lf 2105565))) (node (node (lf 1826967) (lf 927848737836482614) (lf 9003056058540317540434) (lf 1826967)) (node (lf 565315) (lf 963882476215304236) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 14965932088) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 9002758786880050085908) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 846758099175309332) (lf 1597573)) (node (lf 417827) (lf 1116994973108994106) (lf 417827) (lf 417827)) (node (lf 6912925767) (lf 7600869301964008489006) (lf 6912925767) (lf 6912925767)) (node (lf 1876165) (lf 1099000917242314812) (lf 1876165) (lf 1876165))) (node (node (lf 13624270987) (lf 3391835) (lf 8117450188125295378468) (lf 13624270987)) (node (lf 11068316684945203691532) (lf 1080943082922672144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 1117010363385823316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 6567671468958578475016) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 882798990822244394) (lf 12013707411)) (node (lf 64324987297813) (lf 7600977378459460927516) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 1004393986301149204) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 74772159856648) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 113262784528428) (lf 8560181070686570725444) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1080977167783411752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 972882534013272102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 846753699786588172) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 9002956945263654748180) (lf 2483134469)) (node (lf 1026919682161262724) (lf 112155823800355) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047012421) (lf 9150422829054728552500) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3211625) (lf 9002983975657512042532) (lf 112710479093899)) (node (lf 131403384971407) (lf 981863889644453904) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 1004410478170505224) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200673872) (lf 6936642379230459625480) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 990889780731052082) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 100059182366760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1004418175557320724) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 891787498379329544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719763613) (lf 878307492130979886) (lf 8560280149878373056580) (lf 121508719763613)) (node (lf 12953559227) (lf 819754091852234796) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 972882534281707562) (lf 14832853197) (lf 14832853197)) (node (lf 1056833) (lf 909804095912099852) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8560036937906308562980) (lf 2617319431)) (node (lf 22542605918217) (lf 119857706909780) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094281) (lf 9150566944242804670516) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465828) (lf 1098989372571549770) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956875) (lf 3539321) (lf 1044926379994841126) (lf 9731956875)) (node (lf 92484965266054652776169490) (lf 918820090991181852) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7583965263) (lf 1004384090159480844) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 738665111048454152) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 100066497314856) (lf 108857020432440) (lf 10134659209)) (node (lf 1107989974220161174) (lf 918833285130780712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 1004406082002976804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056411) (lf 8117513223126915891208) (lf 2056411) (lf 2056411))) (node (node (lf 10551816850932691550222) (lf 918841538447507508) (lf 8117540281008563880010) (lf 10551816850932691550222)) (node (lf 1564855) (lf 918836583665713196) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 990896933328093234) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 738671708118220820) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751602697) (lf 3457357) (lf 882795691481956388) (lf 2751602697)) (node (lf 58827831894059) (lf 702640712344371216) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456770) (lf 8855365002464456196160) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 9002956955159259398182) (lf 79724190736521)) (node (lf 64325255864371) (lf 9150395794262824747036) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033483997203) (lf 1004413776973873164) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662517) (lf 765686708812726280) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537361555) (lf 131954482479144) (lf 882808886426894396) (lf 10537361555)) (node (lf 33539064487979) (lf 102260219002920) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1098983323445657636) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443482301) (lf 738667310071709708) (lf 16443482301) (lf 16443482301))) (node (node (lf 2214830097) (lf 981891933365026870) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 113255335444524) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 122610042732600) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 7748515297854340235284) (lf 1597575)) (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 819750795330633774) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 1004413780731969604) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7969885242734605287460) (lf 7453250302387237781643)) (node (lf 1433647) (lf 810727103401459728) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1004379691844468744) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 7453115184498247565320) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 107212853051420) (lf 846774590507515954) (lf 12013756563)) (node (lf 134702859460787) (lf 8855355975473992138780) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158341) (lf 122605479067668) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 1044909887320424456) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127537679366701088780) (lf 119857706909740) (lf 945863679390908484) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 136347495596072) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956382669815962) (lf 1044940128051331110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 1098955282677432332) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 9003001981259928535060) (lf 4630814725)) (node (lf 56628540153895) (lf 1080976073842098252) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399625) (lf 918833285667848244) (lf 5436399625) (lf 5436399625)) (node (lf 62129454243881) (lf 1004421477447696454) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112710479093893) (lf 3457393) (lf 765703199876530214) (lf 112710479093893)) (node (lf 16174669969) (lf 819740897712603164) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998051014) (lf 105012487913480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952553) (lf 666607517010395144) (lf 17248952553) (lf 17248952553))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 9003056040948131495986) (lf 810733704834072708)) (node (lf 31339772796951) (lf 113254932512808) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 1044940126843371540) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283609) (lf 8560181037701221892104) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121508719730829) (lf 927848737299611694) (lf 972886377069412422) (lf 121508719730829)) (node (lf 106115557138589) (lf 98961684070444) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 972854491232206860) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 7969759141945038684196) (lf 4765048839)) (node (lf 57727112241161) (lf 136352529055828) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 864791189650931766) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 118760074313808) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11745222795) (lf 3359103) (lf 8117414160427787976742) (lf 11745222795)) (node (lf 102816619602099) (lf 981870486713892892) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 1004393985764278284) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 9002749773083725561864) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563942549) (lf 105564055535656) (lf 1098987168514752568) (lf 14563942549)) (node (lf 31339772813353) (lf 981883680853491752) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1004411579561197604) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 9003001974662858768392) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 981891933230809140) (lf 1044953867785797712) (lf 1564833)) (node (lf 11806492703664705601592) (lf 918839882200645676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 8560027921910960783380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79174032212100) (lf 3457359) (lf 990882084149461028) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 810727101253877776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 927853679062138956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1004423677678944344) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 801734195918815274) (lf 9731940489)) (node (lf 29140480991253) (lf 9150404801462079504412) (lf 29140480991253) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 1004418175020449804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498612) (lf 9002776794681489833992) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12550627475) (lf 98966985670700) (lf 891816085681651772) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 927847081589604392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1004400584578973734) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 6272640659568023879692) (lf 1056887) (lf 1056887))) (node (node (lf 270353) (lf 878307492936286266) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 119852807913516) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 127558314950712) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 8560090972305744085012) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 945837291111645204) (lf 155655)) (node (lf 1319057) (lf 102265520816186) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 1117010363385823276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 1004411581171810364) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3277139) (lf 8117414159328276348964) (lf 5033517067)) (node (lf 1053937981793255562) (lf 1080943082922639376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 9150666036628746534988) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974477) (lf 1098999268176199772) (lf 1974477) (lf 1974477))) (node (node (lf 1812111379) (lf 927831143100301328) (lf 972870983906426922) (lf 1812111379)) (node (lf 64325524332597) (lf 8855274910680699322396) (lf 64325524332597) (lf 64325524332597)) (node (lf 981902380672499858) (lf 1044940126306500620) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 7748434226463977652232) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 102265520603180) (lf 1044938474622943292) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 1004410480183771174) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 765688906225369100) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1597587) (lf 3506479) (lf 9002902902068126203924) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 981891934036115520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 981880382318870574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 1004418178778546244) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3490145) (lf 1044925280483409956) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 7084387473004291375120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738501) (lf 860278797419986952) (lf 14832738501) (lf 14832738501)) (node (lf 8855513644349823500462) (lf 8559919828922833928200) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 846774591849726002) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 963856087936303132) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076821) (lf 891817739512496148) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 7748479262460251439112) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230805) (lf 136352529055788) (lf 7969939303522319876164) (lf 121506572230805)) (node (lf 35738221977629) (lf 1117024657037197352) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294605) (lf 860290894329774122) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 7453367388276404027404) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 6936723459416915230756) (lf 10000375941)) (node (lf 127005875364007) (lf 981897979403911246) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094341) (lf 8043708256622689763380) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 122609103142986) (lf 8121098345) (lf 8121098345))) (node (node (lf 918820095354028164) (lf 3277173) (lf 9002812839971183280166) (lf 918820095354028164)) (node (lf 131954281660560) (lf 1080949679992406044) (lf 131954281660560) (lf 131954281660560)) (node (lf 5436465229) (lf 990866690986729480) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 6125057697579801018376) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499287) (lf 1116999920441557020) (lf 1098981670956531768) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 136347495268392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 1004393987374891044) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 8560199052099731406856) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8117414155484147122316) (lf 1080971124630487086) (lf 8560262136579375169606) (lf 8117414155484147122316)) (node (lf 1564735) (lf 864791188308672556) (lf 1564735) (lf 1564735)) (node (lf 1585317652275527712) (lf 882810542271004722) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3219847) (lf 8117540246923703418892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7305712384087305895972) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 1117012567442522202) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99739700883462732043010058) (lf 864793388674187322) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 127558314950736) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 878287698908119056) (lf 7969876236634862157862) (lf 1187857)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965201) (lf 122604942196748) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316500) (lf 7969741112153366380552) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 118757323341960) (lf 113262784528424) (lf 1044950569250865208) (lf 118757323341960)) (node (lf 35737953542185) (lf 918834384642424872) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 945860936114782244) (lf 8120901719) (lf 8120901719)) (node (lf 2056413) (lf 666609716033650700) (lf 2056413) (lf 2056413))) (node (node (lf 1826971) (lf 864791194952532022) (lf 8560262143176444936274) (lf 1826971)) (node (lf 17248559293) (lf 1116998268757737516) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 122608834625592) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 747678907372978196) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1098959680723943444) (lf 1138821)) (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 5839118407) (lf 6862999539014284247086) (lf 5839118407) (lf 5839118407)) (node (lf 15638241477) (lf 1004423675799896124) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3424599) (lf 882795692287361060) (lf 11476770955)) (node (lf 24741897609229) (lf 864770297587662864) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8855401038958056620110) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 5460866824533992112136) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 7969840210036866383914) (lf 5570453523)) (node (lf 33538661720085) (lf 8043645193033766928412) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076883) (lf 860277698713649172) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 846751500763332616) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 112161125400620) (lf 9003056046445689634876) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1117004865827602472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 122606687223846) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 8560054939110678544396) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 7969939277134040809492) (lf 1409359877)) (node (lf 125356406513826) (lf 1116999922857476160) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466157489704943750) (lf 9150404814656219037748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3260771) (lf 9002956954059747770404) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 8855355968876922372112) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 122604673761288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662138960) (lf 6272559592575707807752) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 83418980840616371454885892) (lf 864780749122306076) (lf 9002893911361545863218) (lf 83418980840616371454885892)) (node (lf 1098981675319574692) (lf 8855419025868775440412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327672045637) (lf 105013293219860) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 7969876220142187741192) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 878301994572759086) (lf 8117540277710028996676) (lf 88521223348365)) (node (lf 11658617006051033448476) (lf 864786790262095916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241820701) (lf 105014769614890) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 8560172032700990390284) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7748380198661611896868) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1117005968225271886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7046995977) (lf 981883680853753908) (lf 7046995977) (lf 7046995977)) (node (lf 108807751488355205487820840) (lf 990902981514461258) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301739535) (lf 3375481) (lf 91264834273318) (lf 5301739535)) (node (lf 32439284441139) (lf 819740897712635932) (lf 32439284441139) (lf 32439284441139)) (node (lf 663631) (lf 1098983321566609416) (lf 663631) (lf 663631)) (node (lf 16577896691) (lf 7231862342004387381256) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 107214061027368) (lf 972885277557686328) (lf 12282159239)) (node (lf 135801968320663) (lf 819754091852234792) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 105014366765092) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 990866690986868744) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 837768497676632116) (lf 990902974870585418) (lf 221207)) (node (lf 516143) (lf 1080963973643681836) (lf 516143) (lf 516143)) (node (lf 843877) (lf 122607492530226) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 6936714443421567451156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 8560090981101837107236) (lf 13356032135)) (node (lf 32438613270539) (lf 6715317483540607893520) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410416455883) (lf 981886979388637242) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056427) (lf 1004421478253002834) (lf 2056427) (lf 2056427))) (node (node (lf 10035389081661512728588) (lf 107212047745040) (lf 990883183661285414) (lf 10035389081661512728588)) (node (lf 33538930286643) (lf 7527082315773431414812) (lf 33538930286643) (lf 33538930286643)) (node (lf 63227757764691) (lf 891817738975625228) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724904574675183108148) (lf 7231889363602151653384) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959660571) (lf 117660831105064) (lf 1044956066809086008) (lf 3959660571)) (node (lf 11511308765289750364200) (lf 1116992771199516712) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711885015) (lf 1004423674189283364) (lf 16711885015) (lf 16711885015)) (node (lf 2105533) (lf 6567779557548658819084) (lf 2105533) (lf 2105533))) (node (node (lf 1564815) (lf 100066497560630) (lf 8560280160873489334360) (lf 1564815)) (node (lf 581699) (lf 981896874993221676) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 115461539381304) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 765693304271880212) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8560136008302017871892) (lf 1138823)) (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 5839052807) (lf 810743596075876398) (lf 5839052807) (lf 5839052807)) (node (lf 1876133) (lf 891820491177246788) (lf 1876133) (lf 1876133))) (node (node (lf 11476885643) (lf 3473755) (lf 8560172045895129923620) (lf 11476885643)) (node (lf 1351112876580225060) (lf 1116971880478507024) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12249052440094493458444) (lf 1080983764853276756) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194343) (lf 630578718380752904) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 89620666974236) (lf 7969876238833885413418) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 918820091528314908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 945830694041878536) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 10939433004) (lf 909834882237677636) (lf 51129237020685)) (node (lf 1548349) (lf 1117005965339246632) (lf 1548349) (lf 1548349)) (node (lf 8191345281055680184474) (lf 1004421475300212774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 76971183112204) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8117540251321749930004) (lf 4630618117)) (node (lf 1368103) (lf 112163272949836) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 864790090139303988) (lf 4765294601) (lf 4765294601)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3285391) (lf 8560280132286187012132) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1116971880478834704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551566) (lf 891817738707189768) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194345) (lf 7231790284410349322248) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 1044932977064804402) (lf 10537312389)) (node (lf 1098981675319459988) (lf 102258474057768) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1761367) (lf 972882532805312532) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 7748524298456525225992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914386137229) (lf 918829992434565166) (lf 9003002007648207601732) (lf 103914386137229)) (node (lf 103916399665309) (lf 837768490630152236) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832853149) (lf 990896932791222314) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 7969903243938975268876) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 765702100364902436) (lf 4764803079)) (node (lf 57727112241189) (lf 119859854393428) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159817) (lf 9150666023434607001652) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621465828) (lf 1099000918181838922) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956871) (lf 3187075) (lf 7231970444888118886438) (lf 9731956871)) (node (lf 92487031319406406334308386) (lf 927827290380140572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465169) (lf 860277698176778252) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7748371176069194350600) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860629) (lf 107214597963816) (lf 945864778902454328) (lf 14563860629)) (node (lf 1107989974220062870) (lf 927840484519739432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 882810541331480612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 8560235080896750436360) (lf 2056379) (lf 2056379))) (node (node (lf 1319067) (lf 927840490224205876) (lf 972892974139195472) (lf 1319067)) (node (lf 1564847) (lf 102260219002924) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1004423675128807474) (lf 876647) (lf 876647)) (node (lf 3457291) (lf 7748371182666264117268) (lf 3457291) (lf 3457291)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 891802890870915108) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8043483056850111528976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 981890277923520576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 878300893047848976) (lf 8560262118987189125158) (lf 9731956877)) (node (lf 33538661834789) (lf 7084369465202851627036) (lf 33538661834789) (lf 33538661834789)) (node (lf 63227623530515) (lf 105012756348940) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712114405) (lf 7748398197666958622728) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361547) (lf 136350381572136) (lf 7969876248729490063420) (lf 10537361547)) (node (lf 67624059232299) (lf 1080966172666970152) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278171) (lf 1099000915631702052) (lf 51133398278171) (lf 51133398278171)) (node (lf 1810621) (lf 7969732107153134878732) (lf 1810621) (lf 1810621))) (node (node (lf 4362346525) (lf 1080963977066709046) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 981897974504865836) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 120959097602104) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7305712375291212873748) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 7969876226739257507860) (lf 1204363)) (node (lf 1351717) (lf 927848738507571264) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8043600166933097791534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 107757508788287) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3375457) (lf 8560181053094384680996) (lf 1155085)) (node (lf 25841409253391) (lf 8043591143241168617488) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 860268901815189512) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 630578719991365640) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 97861904039986) (lf 14161240211)) (node (lf 99517816152213) (lf 9150503880653881835548) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 860290892853379092) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122617) (lf 1098953083654176776) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663781805736280084) (lf 119859854393388) (lf 972885277557784644) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 1080981565829988392) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 1044957720237375526) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 846753701128798220) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9003056024455457079316) (lf 9463472261)) (node (lf 30239724199943) (lf 1117004870861127756) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159879) (lf 8043699249423435006004) (lf 7047159879) (lf 7047159879)) (node (lf 8121032807) (lf 1004423676470984774) (lf 8121032807) (lf 8121032807))) (node (node (lf 702640716170477700) (lf 3482023) (lf 6936741474914936373286) (lf 702640716170477700)) (node (lf 16174817425) (lf 837755296490520604) (lf 16174817425) (lf 16174817425)) (node (lf 999912930287337614) (lf 122604673957896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974505) (lf 7748299118475156291592) (lf 1974505) (lf 1974505))) (node (node (lf 1237015) (lf 963877533110681628) (lf 882808885621522488) (lf 1237015)) (node (lf 65424767508531) (lf 5637505064) (lf 65424767508531) (lf 65424767508531)) (node (lf 12617969311018801217558) (lf 1044957719029415956) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 136905641238745) (lf 9002902895471056437256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6936696433977169445004) (lf 95668451049518) (lf 1044943972181082182) (lf 6936696433977169445004)) (node (lf 12953559221) (lf 981883680853491756) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 105015306289202) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 990868890010124300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8560054952304818077732) (lf 9597689991)) (node (lf 31338833158153) (lf 981902379597906006) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979623499) (lf 9150449851752004452406) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880548) (lf 122610042732624) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 13892706443) (lf 3383707) (lf 8560136018197622521894) (lf 13892706443)) (node (lf 100617462112403) (lf 1080949679992438812) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965261) (lf 860280996711710732) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 747672308692598792) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563844233) (lf 107215269134376) (lf 115454224498744) (lf 14563844233)) (node (lf 66524279136309) (lf 1080962874132037672) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 909832139095752740) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 1080962877555081268) (lf 1098997064119550032) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 927847081589604396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 105015977410616) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 9002749779680795328532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3490127) (lf 1044925280483213348) (lf 1138699)) (node (lf 102816082649227) (lf 819734300642836496) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 7896134317226884448332) (lf 1679437) (lf 1679437)) (node (lf 1974507) (lf 1044953873624399960) (lf 1974507) (lf 1974507))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 6936777505910978658346) (lf 10805715085)) (node (lf 64324987412517) (lf 7084387479601361141788) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438020455122562727954) (lf 972882532268441612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 7231925392399170682888) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 98960543219756) (lf 8560181066288524214332) (lf 14698111123)) (node (lf 103916399648939) (lf 105558753935400) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 105014500982822) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056879) (lf 747674507715854348) (lf 1056879) (lf 1056879))) (node (node (lf 532513) (lf 918836589504331834) (lf 532513) (lf 532513)) (node (lf 5704884293) (lf 131948912214060) (lf 5704884293) (lf 5704884293)) (node (lf 7852597349) (lf 134153237332024) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 846758097833099284) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 972858889278521364) (lf 155659)) (node (lf 1581217) (lf 107214866645050) (lf 1581217) (lf 1581217)) (node (lf 125357547602052) (lf 1080983764853276716) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 1004418178241675324) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 3342675) (lf 8560136017098110894116) (lf 80396297311661228071944203)) (node (lf 1053944578863022218) (lf 1116971880478474256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 981897974504915022) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876173) (lf 1099000919389798492) (lf 1876173) (lf 1876173))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 1044928579018096682) (lf 3422724115)) (node (lf 31339638464533) (lf 9150422815860589019164) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 1044957718492545036) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 8117369107938839773192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 107214866432044) (lf 1098981670956695612) (lf 1286173)) (node (lf 138001260109979) (lf 112155823800360) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 1004411579695415334) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 6936741460621285212172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 990873288056635412) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1080969474624847936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 6863008549512073887796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 1004421477313478724) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 1098968476817162276) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 837748701165731856) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 1004393985495842824) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 9002641686692668473352) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 878301993364799516) (lf 9002857882564526833714) (lf 10182981046450943836164)) (node (lf 134702859460757) (lf 981870486714220572) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 1004411578487455764) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 8560136001704948105224) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186381) (lf 810743601377476654) (lf 8117513256112264724548) (lf 103914386186381)) (node (lf 35738221912093) (lf 810743593928343596) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294557) (lf 882810541734133802) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 882782498147827724) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 7231871364596804927524) (lf 11074117765)) (node (lf 819750800901554310) (lf 981897981551394894) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383241) (lf 8855364995867386429492) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642281) (lf 1004418179181199434) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918820095555379332) (lf 3309941) (lf 846767993437749286) (lf 918820095555379332)) (node (lf 131954281660560) (lf 1116978477548240924) (lf 131954281660560) (lf 131954281660560)) (node (lf 5436465229) (lf 1004423672310235144) (lf 5436465229) (lf 5436465229)) (node (lf 7986896947) (lf 6567779555349635563528) (lf 7986896947) (lf 7986896947))) (node (node (lf 1761431) (lf 10939105320) (lf 891820483057057848) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 810743593928343592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 860280998322323492) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521933528) (lf 9002920909869565952008) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8117414157133615890572) (lf 1116999921649516590) (lf 9003056051943247773766) (lf 8117414157133615890572)) (node (lf 532543) (lf 918834384642424876) (lf 532543) (lf 532543)) (node (lf 1585337443753328672) (lf 1004410480989077554) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227907) (lf 8560262104693537964044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 801730898994544676) (lf 13355835527)) (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8855301948771138011194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266859) (lf 134153237332048) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361882121) (lf 89619861667856) (lf 8560172046994641551398) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 6715425576528734748700) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583965201) (lf 860290892316508172) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316468) (lf 8117315064743311228936) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 118757994446984) (lf 10939433000) (lf 1098993765584617528) (lf 118757994446984)) (node (lf 66524816023605) (lf 927841584031383592) (lf 66524816023605) (lf 66524816023605)) (node (lf 729173) (lf 1004418176631062564) (lf 729173) (lf 729173)) (node (lf 2056381) (lf 9002677717688710758412) (lf 2056381) (lf 2056381))) (node (node (lf 1237135) (lf 878307492667850806) (lf 9002984000946279481426) (lf 1237135)) (node (lf 1153027620231151776) (lf 927853678659469356) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 122609103093816) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 7748380189865518874644) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 7231970434992514236436) (lf 1204357)) (node (lf 319523) (lf 1080966176089964602) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 7084360467899201519662) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 1044957721713770556) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3473751) (lf 7748515306650433257508) (lf 13624254603)) (node (lf 33538124898317) (lf 927820693310373904) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 9150666037728258162766) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 6051162634893771505672) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 8560136020396645777450) (lf 10134659219)) (node (lf 64325524299813) (lf 8855301932278463594524) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972369477) (lf 1004392886789505044) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 882780298319167496) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 112163272884268) (lf 891820483728162884) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 113255335444520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 945860936248999974) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 801717703244398604) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 8117513229723985657876) (lf 2483101701)) (node (lf 125355399856260) (lf 927853684363739212) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436399685) (lf 7084387492795500675124) (lf 5436399685) (lf 5436399685)) (node (lf 16040911015) (lf 1044957722250641476) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3309923) (lf 8117540260117842952228) (lf 86321394720907)) (node (lf 16040452263) (lf 9150503874056812068880) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1004406080123928584) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723024) (lf 6567707497755597504520) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10182981059645553156100) (lf 878307490923020316) (lf 9002902918560800620594) (lf 10182981059645553156100)) (node (lf 1098981675319574676) (lf 95660598984744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 122605479264276) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 8560172030501967134728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 837765199141748782) (lf 8560262135479863541828) (lf 121506840682645)) (node (lf 106115557187765) (lf 918829986595848236) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241755165) (lf 122606955659306) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 891789697402585100) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1117005970372755534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159889) (lf 1080962874132299828) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803303) (lf 1004423676739420234) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154239499) (lf 3424633) (lf 972868784883171366) (lf 3154239499)) (node (lf 32439284424723) (lf 837755296490553372) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965263) (lf 1099000913752653832) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 7305649318299359805448) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 98966985670696) (lf 1044942872669356088) (lf 14429642887)) (node (lf 855784546461073558) (lf 837768490630152232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 122606552809508) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1044909887320621064) (lf 2056435) (lf 2056435))) (node (node (lf 221199) (lf 878304193998700596) (lf 1044946171204337738) (lf 221199)) (node (lf 1581247) (lf 1116992771199516716) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 7231862348601457147924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 9002812838871671652388) (lf 7305658333200028598407)) (node (lf 58827831877675) (lf 7084252365015470014480) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 1116994970223018042) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925323) (lf 1004423677276291154) (lf 1925323) (lf 1925323))) (node (node (lf 10035389081661512728584) (lf 783715955024183312) (lf 1044926379995037734) (lf 10035389081661512728584)) (node (lf 31339638579237) (lf 810733700471226396) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834460741651) (lf 1004411577950584844) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087123332661300) (lf 7305676339897124077576) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 6107144219) (lf 119857706909736) (lf 7305793462074738245692) (lf 6107144219)) (node (lf 11511308769138242388008) (lf 864793387331960872) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16644776150) (lf 1044940127917113380) (lf 16644776150) (lf 16644776150)) (node (lf 2007261) (lf 738667308461096972) (lf 2007261) (lf 2007261))) (node (node (lf 1826959) (lf 107214598209590) (lf 9003002018643323879512) (lf 1826959)) (node (lf 614467) (lf 1080976068271767596) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 122609640030264) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 6936741465019331723284) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 9002857866071852417044) (lf 1204359)) (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 6912794631) (lf 8043591159733843034158) (lf 6912794631) (lf 6912794631)) (node (lf 16443547845) (lf 1004411581708681284) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624369291) (lf 3490139) (lf 9002893903664964468772) (lf 13624369291)) (node (lf 1351112876580225036) (lf 7527082309176361648144) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12249052440094493409292) (lf 1117012562409111636) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 107212853018652) (lf 8560172049193664806954) (lf 12013723795)) (node (lf 103915996995749) (lf 7896125283639350624284) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327672045651) (lf 860285395295158292) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 972852292208754696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 13086916652) (lf 7969903274725300846660) (lf 51131384569877)) (node (lf 35738222026805) (lf 119852807913512) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 972854491232010252) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9002983966861419020308) (lf 2483200005)) (node (lf 30239724216359) (lf 963882483530252364) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352519) (lf 8043645206227906461748) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266164902) (lf 122608834707526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3375473) (lf 9003001990056021557284) (lf 112709673787525)) (node (lf 12953444497) (lf 85764860084252) (lf 12953444497) (lf 12953444497)) (node (lf 12322920481182758518798) (lf 1004411577682149384) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974511) (lf 7305577260705321746440) (lf 1974511) (lf 1974511))) (node (node (lf 12147990677) (lf 927848736091652124) (lf 1098976173398556722) (lf 12147990677)) (node (lf 1499191) (lf 105557411594280) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 990896931314827284) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456473) (lf 7969885227341442498568) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572181645) (lf 918841538044854318) (lf 9003056050843736145988) (lf 121506572181645)) (node (lf 12685107381) (lf 864790088797028396) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1004423674591936554) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 8117477196528920117260) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 6936741473815424745508) (lf 4764852231)) (node (lf 31338833174537) (lf 131952334995540) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098593296392) (lf 837769591886659638) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131957033582820) (lf 115461539381328) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745239183) (lf 3219847) (lf 846767994779959334) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 85767544471580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 1004392886252634124) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 8117306057544056471560) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563860617) (lf 102265520603176) (lf 972886377069330488) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 98961684070440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1004410480049553444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 9002956938666584981512) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 927848737702264884) (lf 1044950569250865232) (lf 1319063)) (node (lf 1581121) (lf 1080966172666970156) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1044957721042681906) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 7969732111551181389844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9731907719) (lf 3408207) (lf 90165322645540) (lf 9731907719)) (node (lf 90068884532267570048622626) (lf 9150287701274697891856) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 1116998268757901376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1099000918718709842) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 819744752043212816) (lf 8560280133385698639910) (lf 9731956873)) (node (lf 33538661834773) (lf 7527091322972686172188) (lf 33538661834773) (lf 33538661834773)) (node (lf 63228026216531) (lf 122604942393356) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 8117333079141820743688) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550643867) (lf 136352529055784) (lf 8117450201319434911804) (lf 12550643867)) (node (lf 67623924949035) (lf 1116994970222805032) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 860280998456541222) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058959936684220) (lf 8560027917512914272268) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 270365) (lf 1080971125167358006) (lf 270365) (lf 270365)) (node (lf 1663171) (lf 1080977167783411756) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 122610311200824) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 8117450179329202356244) (lf 1335435)) (node (lf 29140078370853) (lf 107215269298240) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 837765193840148526) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 107764957970500) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3408225) (lf 9002902910864219226148) (lf 24740957921293)) (node (lf 61026049810471) (lf 8855247882485865283600) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 1004384089891045384) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 7748263089678137262088) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 972875381952938034) (lf 14161436819)) (node (lf 134702322573477) (lf 927827290783072284) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 1004406080929234964) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 7231970428395444469768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 131952334995500) (lf 990899676335702084) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 1117010363385823272) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869909) (lf 1098983323579875366) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 7969840193544191967244) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 6272640672762163413028) (lf 10000343173)) (node (lf 56628540203047) (lf 113260637093966) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973270537) (lf 9150503893848021368884) (lf 5973270537) (lf 5973270537)) (node (lf 7047274537) (lf 1044943978019749958) (lf 7047274537) (lf 7047274537))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 8560054953404329705510) (lf 7526974222789667537028)) (node (lf 12886327440) (lf 864776894657396764) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998050958) (lf 945860934235734024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105585) (lf 8117233999950018412552) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 103359462211640) (lf 5838921751)) (node (lf 30239992635415) (lf 117653515894824) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 1098983322371915796) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956185305) (lf 909801896888844296) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117288054694580748428) (lf 107214061338670) (lf 1098987168514834502) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 1080962874132037676) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 122607492333618) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 1044912086343876620) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 801730897383931940) (lf 10134560903)) (node (lf 57728185999397) (lf 1080981571400237142) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829040082955) (lf 9150503894947532996662) (lf 58829040082955) (lf 58829040082955)) (node (lf 1925227) (lf 120959097602128) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3506559) (lf 7305793449980110340134) (lf 11745222791)) (node (lf 133602945179827) (lf 1116978477548273692) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 860285394758287372) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 6936723444023752441864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563942537) (lf 112161125400616) (lf 118753162035256) (lf 14563942537)) (node (lf 35737953558569) (lf 1116991671687872552) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1004413778584485924) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 6051198665889813790732) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1116991674574110772) (lf 1044956066809086032) (lf 1269911)) (node (lf 11806492703664705601568) (lf 105558753935404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 122608163455032) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 747678905762365460) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885787659) (lf 3539279) (lf 1098968476816965668) (lf 2885787659)) (node (lf 129205167055019) (lf 918813493921382416) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 8855365009061525962828) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925325) (lf 1098997069152944216) (lf 1925325) (lf 1925325))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 846770192461004842) (lf 10805715081)) (node (lf 64324987412501) (lf 7527109337371195686940) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020456222074355730) (lf 1004421473555382284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7305712368694143107080) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 107214463729708) (lf 8117477222917199183932) (lf 12550627467)) (node (lf 103916399648923) (lf 981890277923356712) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765561280206010400794) (lf 122606687027238) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1007735) (lf 6936723446222775697420) (lf 1007735) (lf 1007735))) (node (node (lf 1319069) (lf 918841538850160698) (lf 1319069) (lf 1319069)) (node (lf 97926681115943859833552900) (lf 136347495596076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 134155384815672) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 882786895388934164) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p32086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac293901aa62b0e6c988502da05a147c28d901ca05b40b429991a4a1c71d4c2da87768a0f0fe42834fe7a62a3f9c29990e2a62b147c28d8fe2a6270e9c988c5ad25e54c3e10a804125ca1774117530d83ea0e6c0b6819ca617147c8d351a98a66147c8d453098302034c0f8488b8f564c1427588911126237446c889d11164a940e4853ea60f182432c47f98f5615a42d692fb03ee22a40ce88550ff14bce0fe92f2a60b05c43a684eb0b014c0e1028160a1531d541c65093a152423c7e785192125101e0218406a60316f42b746938d2a1a4c2fc52ff87a605141a752fd9142233e46888cea5f707dc2d685c6a5f318ac32a52f7854e0a0a879c61b255943a681191b10a2646aa5ecd03b236a14748f445078dba141a583cbd916222c1c1cc8ade9fd73fac879851d21d14bd66a08e770a3a38ca283c11f0a0d4bce3d985c724de0f7a2bfc16f09d615fa637ca2d073628525eccc6f17ca0e6c5ec522f808a48ba253c049094d0e3e1e8838ea5e307540ef8160a5df07740f581608813013c20452eda5be07fc0ef81c0a5d7045428452e9a5c24b92973c2e9004e09f40bf8390a5cb018412652e38b7616f428152e18c6618bc3d242d784260b5a96fc1ff02c131be1d083a718d12cae5958c6f073631da96ec3f9022a141a96dc755071d42a68548fd50a2a3f62854c52f0a3a42a292fc7b724bd4b663dc83e6a5af0fe428352d58c2a08ba3e9c89b0fa547de3ce879b23ed4b4e1028166a5a305141aa52cf842e18ac124521f879e081c1de83e6903f487c40f52cd84020ee42db92c887230f441c852cb87a21d541c852c982ee070a963c67b01320a1a13ac21100fe09d2962c6a10d3a17e2961c21100fe09ea960d2c1235e11048c852c1889a10d48e252bf891e12342419198a57b1e443c38748a577051c2aa52b98422021413d4233842a08ca42dc89b10b54ade0ea81df02cd08c630d804f04614ad608480370626147c91d92b3a46e04aa958c89b0fd908ae023822a8467011c11952af87d612440ca923f24b221743f7c8470fdd4ab6027822ea5574aac29885191ead4aae7a9851f1eb5482e31a920aa553048c0ce52a78c1218ac06352a58ad2171a951c68f0fa14a8634783cd01960a8a94fc7af09ce172294bc21506524a5a94ec81510054a6e06387b50f494a661fa85bf0b7a10b213cc08504f120a646a8828a52f012c118416981b204020b2c16503ae05a294ac11f0a150d161e58344a4d30f1c934424b842e01b4157824aa527023c23a529189ce134c554528f90924a3646e881ea517076c0f68100833717240cd9289913e1fce46c87f2a50f081c942c14702cd4a0e90f8874818f1d443a785f88187030c00680c6a503085c125527f811e11da905c217241549f60e780eca4f705bc2c152798d1e1ac225fc5bf01c612fa93bc08f08f149d6304866f0d1149ce0fe926924e31724937c851114b229c452526d8c1e49ae023822ea4d307f41f05267808a043c0135265828a081c0b352638e9a05c41bc526187a21d7492fc6930f4949762dd83d10ebe1e92202c04d0809496e36e811f05c9071e36685f90e0e1bea0e2c1c503aa071a92cc2ff0a66041c09652578c02089a92ac2050201494e0899251808a06d409d474b8eaa1e923a3c74b0f121d1a927c1b70189490e30992432299493601e80fb0181492e106830f051608a2924c1ff02c506c60d880f901791f263e488c50dd9491638a815106a5490e9219244a48f455c217915ea48b18248b45243888a457a920c015001a01ea0acc15902a607c291fc603007214cc1ff44a7894e102235dc6bb0d6a1e9291ec51f021204b291dc605062608a291cc12d246f20243f5c8b50fd548d639987390f4948ce3a98596a463183c116522f811a02f2916c7370e7e1e92088c08d054e0a12087c111021e07c2915c82911aa230a25fc6a3097d48a62df86a30985100e1f98402a44f086c1909200a44b05140b052238b7e12fa910c7850d62236c90fc8dd116d219646a886490bf0fcc20447c38f86217a439c8bd10e548661f99218902b235440a48b3828e07c2442c7c91109220e25284088f8b1f14459482d8f9220b2433c8671196220a90ec60f045d486e1f984069023235c40852198c2e1022435c21504551f363e6886a9057207445e87f4845f0854117480f91aa203a40bc82b1196205a90bc2150465485608a813aa42703c43f1c8a3029b22f43f1414b8296053c0134149829a0524013521182860504013520f8ea605e42cb520d819603ba905c06d049948262dd846d097d0f7e1e383dea40f1a3c26e92058f5e07ec62ec5c90fa3228c3e888bb0d5d2db662e836706b20d945b64c5da40a31741ad8b82a40b0d741b48b62a4070e74632520182261b4c17251ff83fe05140b351fb82ea05e423c51f982ee05d48fc51f7834a06bc0f851f583b207840e15123886611342248f36844b0834112506fa0de448c8fb5127a3ea449c176830120cd449e89282ef2101448e8fd908905de449a837d123060a0bb4180906ea3fb13ac51b51fb85e60c2483051f7a24647da8fcc113004e17d41735123a2460be4187905ea24741fc17a9122a3ef41c488d82fd228947d688e907705ea44fa8f9c06500d207c27afc045027500ae8f991f5005600bc7af51f5a3e63aa40198e8ca3e700b401880371d1d) (ReplayFast.packedGroup 6 0x13849a6536b84d20a8a9b4c7e510a14d9614983bf18722f041dc8c33072a07f49b3826918324d9455084df26c54d9615d9364a6cf07f43d983df10960a5640d8294a6cb30e40fe8c5509ba4d8e93893618b5631429afc1fd0f660f7c42888a509b24d369a685caa69f0a6440e884e85272bcc9ab8292a6931ecc1ef52a7897e0b0a3fac041242d0a4e57981f7072a4d2455087f524e230e41d98293178230cc62a809f02da48ae94f882ba512067a3facaf326922a843fa8c3f03ee0e5426a84e7189231541498c390f660f7c42887f717820afc04f80e3033e48249154293872a0ecc15c8bc11866306404f816d04d2067c41582928feb07dc1ca84df014249c461c83b3186605b40cf87f50fe6053444f92a701d94d2657981f716be0e549a7927118720af415b8c55183219243d7934924f14d3e1ca84e118aa0af49a78c38a4e31ecc93883dea6bb033425a535b81b248229acc60b0cb14d5e2d68c50a6ab067c94485c8a6a71a3420684b69183214c460533380824cca9a8d3470b954d3e979934d8ace3142974d2e900f54d2e30a822ca69317249a3c8a5117d4d1634882a4a68718ac97253418c52196299fc0ef0fce1ac299ec14d0fe94cee4428858a6732284446853ea66f079c0b3533580964cce3079216a66322ac44e53098f9e227297bc0910132488a909c1fb09be028c90985c8a5d3017402f81f0a5cf1f2c3fe52d18c12195295ac4e724264a7a957c1d30f094a9e94f80cb18aa0ae460c52a581da1abc3f3c7e7118149ce34b84c0a4bf22b42ed52598c124be292bc0cd01dd492e020886aa477047c36e82e6a3f3002c00b813aa1d3086c97348df8b42481a445c6ff111523761e992d091b7085c974419b83ee066a46cd02d21d1235e3d592a491ab0f1c93948d1843647e2465c5bb26111d463a8925e918b085c97b48bd842e4a9a45dc20d256922d601c92ae84f319a413c48b1806e48ea453c6052495226e1069256836300f40d8489780724962088c21902210b4e10982d28443083411043e1878e0f82151c3cd054509de108827684f7084413d446b87de11aa42ac1f924190d1e1e583468487083c1214241841e0902152c3cd0549119e1f7846686870f2c1a142a1879a0a82113c20d044d088e10682228453083411442d984260b6216ac21305a90f761e383dc87b70f1c1ed43d9878e0f621ffc3eb07fd13ee1f884fa883b0fb420e44ff87e213fa3eac8550fa9214e42a8852904f2154413481390aa204a3f3c8550fcd074e45381d28fef229c3fb487d914e21f2423c8a7112d1f9645387e48013211c004480d908e20323eec8470fb920c642388308f97226c3e54899913622623edc89b0fb5021e45e8086915f22f445d487b917a21ea431c8bd10c5207645e881c90672344419488d91a22232430c8d110c1224e46c889290e32364438484191b2210240dc8d9103522ae46e88aa8f9f23743e7489191ba2242444c8dd111121d646e8874907f237441f483591ba20d2456c8b51189211645a8844907b22d441e47d991961f6241dc8d71075200646a88008f8323543e0488191aa22023c2c8df0f0922ae46d87848bb722b42ed48019156176a3ffc8b10bb51ff645785da83a71ffc0e947fb8ffa074a3eac80103a51f3e3fd81d2810f1f5404340098f9e00223e5c7cb00111f1e3e380088f831f04004437987920de21bdc3c906f511961f7846488d30fbc234446387de118a27ec3f109f94cae10c932a91070fcc44153238b764c8a98bc1fd262d42a61e890a8880f0fcc20352338b7648ca96cc3cf25b14b9610b92e4894f0fcc253440987e6102295dc5bd25754b6e1e892daa59b02e496652eb87f24baa115c21504554a7e0fd929ea4d31ecc93452b98cd24ae2949c3f725254a5636e9294a4ef0fdc93b523f87d648fa931c3c924c548c610a9230a4ff0fdc93f440587e61012997c60d2435483e2da920e856b0f5415a422d842a08b2261c5bf09850a0610c8280850b0864142428384320a0a2c9c5bb0b2510061f9840088f70fdc23d447587ee11d2239c3f708e5480610d9200897b16fc25e44bb8b7e12ea260c5bf09810d461e9835086ab0f4c1aa435787a60d5a281c3f90a050e4e1e88392871b0f441c6438b87a20e2a126c2170499092610b8248849f085c127428784320a1a170c21b05c10b9610d82e48a170fe4285450587f21412123c217048d10ae1fa842a8ab316f42ac45578b7a155a2aac5bd0aa90d3e1e9834e86a70f4c1a942e984360ba2171c21b05c50b9e10d82e685130864144442d87ea10b2214c3f5085110961fa8424884f0fd4213447787ee11da23cc3f708f114261fc85088aa316f42a845538b7a154a1f3c3cf07cd482634b92088b3716ec2cd45978b76165a2cac5bb0b2916662dd8598a3f70fdc8fd532187ea4c82996c61524d54b8e1fc92e2a58f086496352978c324a5a118c2150461496e10d925aa48b0f4c9225219809a4862125c635049548ae0b78c528fdb226c3f6812a906f234441b4feba4560b5a7f3cfe71fd54cae154809105094ca695888c6a64f18cc31587429107184c44153258cfa1a042fc5323830248ca990c06d0c6a10b298fc21b0eaa1d3c17440df81be036c013531d8026178c117531b8bd6006c940531987a61c2c0a28352a62f1ecc2e3529189ba4a42816d02d0a22)) (q (ReplayFast.packedGroup 6 0x4d260fe826907321d340b8934906f62106420884aa7a302349e7c67105094eee94782a2a74f0ee49e7481d83fa4d2240cc5b3274d0a5e1348399052e206440e928d109e0a8c3be83dea75705dc96d53a98da61bea9cec16f0b4e4aa232ec8ab27a5196e32d85dd0cb949f60f987e50fee49f29c4c7af03f64f8a9c1c03d01794d369a6817d05c14d3692d934d05c54dbe2f08232a6c319e4143534d8db6165a953c87b114547d6166926298ab22fc3574c5382260b82628c1510aad31260a385568b2b0fe41fb8594987f1c0c1a24c3983e6027c9524879a75621e2619c17d03e130b602280bc98330b2c1a94bc182de16025afc1e10b311f9e024888281db03b49c487e72739100e021840295430e9c9f449e18cf6488a4efc6310855209e3a992a68fcf138407642938956030a076c0ed15421f9c61c8293017203ec61f8b5f0456209c9b087b31e9a4fb446a482781da2a8414980fb016a02bc4f089df036e484496f42938fce30e45e080ed154208041498c4918aa0aec60c88272592070c6198175073209a4140910a904f03b46248c5516be0aec60c87e718722a843d98bc104020a4c2ce85b70b6a4e9446a8c3f18a631441cc835f186630b41e881770eaa05140de882702ba03dc2b38e5d03e131263f38c39154207f45e080ed04020a4c3538c49259230cc1cc934d2691312662487e718722a843d981fd178203b414989e113be16749d285c90732228c61988af02ee4b2c357868f183201dc13e93de98932a843d780ed04020a4c0808169019247d462485b70b6a30fc9eb8c52a6c705140b1535785163dca938c6490d5921fe1fe8496904f03b4149810102d203240f08c4907224f2c133887f104e4e0a579c5df0bde1bea550c0ed17822bcc55083a718720af462a82b718321a3c3d781f70d5e22fc45293570b91480630c822c95432bcc0fb87e726de30e23f3c0ed0526082496c40ed95422f049dd81fb27e230e40768c3f0fce05e40bb8c53186616841cc92708fcf03b49dd93f118721f9c9008bc105264d8c1cc8c330eaa0e4404680c1008a07fc0e05363954207ec9f88c3901da4d8c61f40ed8d0a315407693f118721ecc900809d154207ec9f240eda776480404e8bc1154230649e893a9183203b49cec68518a903b655093bb03f6480404e80cb01da1f7c9468bc105264e749508c3304ce4f3a3f3d201013a2a849dd81fb178216749fa93d10fce30e2900c29327762f049f88c3927f23e741cc8c3302ee1d544ef89e127ea071467b8cf5071e0b243db87770da6480435b93250e261e929fcd3f115422f040518c3f27ef1a1416453f5a7761ecc55081fb17820a4c2ce85b70b6a49c42e48c3f0732228c0518c33029a4f440bb8755072203b460c827f04fa033423c84bf18914fc614993bb04064b623f3cc19057231543f38b5ea7772f04550829315e6027c9f88c55277630e41d38f9d27e71a1406153bba7e231545e08aa115e6027c9dd85af0d0a30fa9f8cb5f17822a84579809f03e61f9a9f7c7e327714fb612e90a2a7d7224c44f53e987be067c3fb8850a7cf033407653e5894612fc62493e38d1a033495253e1911222742e553df840201e40138173026206f29eec1470ab14f6e0b98175004d4f6636892dc8fcf192403986ad0fce03c29ebc68d08b61abc94184b4a7ab224c43b53d3916e1aba99fc64900e64cfa9e8c1fb0526032c07687df029a4a3445185c90efa0a8c133826918664f3e0bb92caa79b1c343d253cb88b61a4425a53c98dae1e929e3c69105454f160259216a7871b1440053c190a222942e553bf8f9a1ff29dec7c1100608a29ddc1f305260ae460c8bc1019603b43ef814d251a228c2e4877d0546099c1348c332596075496c53b9819603b29dbc79905694ed60258160a76719c414153b18c2e486a459c5bd11654ebe0fc80a32715218e43188a2a70b04d49c253ad84d20dea9d5c88d0a814ea69b08c3ea74f1d4c0bc92a6a74b07f49385351a6a21aba9d1c04908054cf63d8933ca743203442e539f8fc6172a9cec0cb04d203b4950939ba51a1f7a9ccc1e702c14e5e3a6845b0b054e560a48354a727034425b42a18ebe166a0e7c1f709ce027c94f82a11146073c0a680eca7231584206938f8e0604fc2a0538d828a0d4a9aec68d26b94e2e1ef936901d94cf69b687f191821aba359c8910fe10a4e1498685072a30fc3598c3f05260e5457981f70b5e4e249388c3907660af415c8bc118662a8460c80a502da032c0cf933d01d94e2626c8c3ea70f05c42c153858262009a9c1c0c901b20a8c3488c48a70318ac9bfc061250149f693e819ea6fb18ac940537b8c2610029bcd36907bd4dde0bc8598a6eb01cc07753738c6a10aa9b8c1e102010a4e1ca8c5505260efc61c87b103fa0f7c9a6c851114a30e40fe8c550f624d32149cc55072a2bcc1498c3903ea13849b7d35724e14a9e236859885272bcc62a839507662f04619816d26de0a4c550809f26ae0a82915c46d254d0a860fb922a85270e545af829318aa2f041d98c3326ae07dc3d7816d0b92227c45287f3033e0a34150536f89c23152150c825108622fc1bd8781056e1aac60c825505414d7e0c1875f0b311ace1df935f18711ab6359877d0d594db60fa93658f620f7a149c293077e4d9461f868518720e540fe87b307be21444528c55269b) (ReplayFast.packedGroup 6 0x10066bc85fb1b3e14cc6c184011af217ec6cf85331b0614c42528d968bf735e409081e903b617ec6cb852f1b06185c20381608bf7363c6118d43006e0cec17585fb10164ac4a268124a84f150c6c0c063085535f604080ac9af3363c6118d43006e0cec1758d791b2e4acc2fdcd811846350c01b820d06760bac11488b10bf6181c6cf8d831afa1294a274d81a88a1dd46c04d799846350c01b820d06760bac1ea83cf284e367c3028d791162089ca238d77051a0afc1608cd90d7a03eca2e8d9a9af3509c6cf8d791846350c302833b05d61f2440454279b1e308c6a1803706760baca3392b31afb32946118d4306760baca138d7d281951a635e865aa84f5114a134d7d84ba35f2a33cc231a8600dc19d82eb07aa0f3ca198d830c0e519c4058229288e35dc14682bf01f63362a33cc231a86363c01b833b05d64ac40968197284d519638f852b0dd5518e1e883d50ce2220c0068288a8c3185c253545f901222b4373545d84c23292a2dc4a910bd51662548cd8a89b1dc46c081970ede365a6bcc6c5289a35e26c7c109020e363ca2a8d78a8af1834200545587a20f4ca29c11f0dba0ba2a27c04310bd51361e883d30d821b0c174811f1b1d512e1ea83cf0d7a0b02a24c221100e02aa000c001000609ec40b82d8a88b308c6a1828b2891308e9968c22a853186411752ad81f60afa634c3d107aa50da611cd7d06760f443c7879d07aa0f3ca2683251b3e513c95694291b361d0c3908c69184609a46bb82830502177c006822ea8530ceca26832303d2076ca14921ca55b336419d944d0646344401883251b3e0c5c6bc8d7d05d651149568d9aa88b336419d944d0646344401883251b3e0c5c6bc8d7d05d617f4a2285332895513e19d944d064a367c6be83d3289e5154a298d9b0e422f3c1af8b44a8a75134a27945519b20cec1918d1100620c946cf83171af235f417592ad8c1e514c9569444a8ab35f41e983cf17ca2f141b18b36a89f336419d944d0646344401883171af20c946cf8d7d05d60f3ca279453288a510c59b545386760c946cf86032895513e19d83250f1e1e743a1860f1b3e0c8c68892ad8a664ab46c1544d99b235f419d83d103b6078c1e983cf1b025134a2783291a2206f40c98acd15a20d8437b8b06a89f33646c0944d1afa076c0f183d3079e513c68881bd03262b34568945186be2adaa27cd9f1afa0cec3c7879d009648746cd87430e420f441e78137160d51361479448a89743cc6c154499aee511e1e883d52765511636281070fda0d84a2054438d8a041c3f68363288304ac99486eaa87f05743a2543d836a0f0aa1dc6d305c550e611583d103b6078c1e787752871201e3ec8806a87306fc1e15437811a0a0291bc12b246e226aa12c613094a1002a11c037284304ac91b8226a83f150c96e54198a8620be314842a867720bc6bc94190675302e4568808905f20bc6a1942106770f4c1ea833b18160f446138bb304d24ecc6bb482fa40250dc6bc82311b060cec6cf94231a22507c01c8533284a1b143f6c2d70fda20baa1bc3d107a60b8c17085e1286b003c90b5425a8320bfc6bc54239b3e0f441e98c53284650946bc54338c2e101aa15c6c50dd5509e3b88d80a83f0f441e98103020e0b846bc53b18c1a4ce6026921a8677509c0f4878f03b61e749d887430676360c306921b27c20cf6026816086770f3ca0f8d7d284e1e3c3ce93b10e8a50bc2b6855b1b3e50ac6a183d107a614cc28d852d1a22314c0ae8d79194a0cec19e825d16a24ce45ac542f96ae0d7c61a53e18c1a101a9d8cd7d2856350ca13941f079e4ec41af825f1b361cf46c9856718694ec66be83d307a24ec46298d79067a0cec9f0942ea8631b44975542f9b26507ca16c56716ad4f861e7941f16a2509c2ad873d02ba15b46cd8ca516b207f43d9844108a64f842a053b1a83e0f3c6be942b1a86509c0f481db1a2205840b1855b0e7a15b46cd825f16a22d645ab8703027e50b4a1793b11b0550be297851d26734ce498b542d879e2d443d983d5168e01c402180791b0629ec22288550fc64ff2a15c1e903b650b494b8619285550b6a0f9423284e07a43c781db0f3a1d0c307942ba42e50a60208160a84f507c1e780ed1afa0d841b18b50a847367c02592170c1e366ca1180ed0e4235f2a11c78f0f3a1d0aa0fd4191af2508c6a1941f1b3e50961798d7ca84750646bc942185de35f2a0fd4191af24a5c68882f11af95076020941b8c32485aa0cc3d107a60b8c1708c530bc21b4c0078d11242e367c1898d42a82f0f4c1ea941580c2091aa09c1f9271550469d08224a7931b6c9e4540fa006458c1899076a81b00dc110540b8c8a1ab2a04c7c10fd204aa447c0b90402070a444c0cd111e222443d889d096e1df49fe540783061d7c2cb540581a60354013417382ea05cca01c07900ee009a9b4d36907c150062d0845b098e47329ffc7b327f94f9e0fd84d527cd4ff60fd84e30b954fee381813f068d1e0e40687fe8d531e0c35453f98232009a933c08d0432499a647c4e1191d2c8e27084cd16454fd60fb816f0b4620ae41585c6a7e305442ac53ed8dfe1caa08cc11d023207c29f2c3d102ee07c2644c17707212ad664484d51569323e2668c8e93c30a1434d89e0a7c71a8c07184c0987f04fc61f53df863a4f129ebc2eb18a641ba420c84107bd))) (q (q (ReplayFast.packedGroup 6 0x1b046a883110f2e1e3c3bb86ed0956231c06292b1030e48f2595c8c30dcd14d64178535265a3422417c3d107a61b4c18f82e28a6b174c996853519c5174e1e883d3063a314a29ac535062e50e229ac1db03c6339c0de86e107a21e3c3ce83cf289634143a18721160d13ee03a84fb0bfa180c7168d5524da33a227dc07528aa0f441e98b2b0bfe14d436982e905c60c7c19081031aca13ec68645359ae634249368e8889f7147401c85ff0ba2174c19d820f07a20f4c36982e905c6005c175831f1ade33546348d4702561fa444084fb09fa14d42b88e1f1aba02143e0805b105e3562595c2cb1aaa50ec18f8e3080eb5154165833b00ea181c3028ce91c4650ec71882eb06360c846348de11c0234846d38251006e394c145940d10164ac409585190ede38a203ac0751b3d226e00a80c08fa717a42f0865880eb366c59580751cae334203ac33b113609440728d9b00765154183822710164ac43e980751bda37d4733851d01f632fa733ce53067600ec12883072841394e081947c9beb515429980fb290632fa6f6c33b00760944183822710164ac4a2a8cf902121474095489b9b362cac44d8e5319c6395c01d945507a20f4c6f681090a3a399c6fe86d305c60bac18d82271bba202c958812d032e1dbc6fa4e67862637a41134e5781f632742238d2c9ca73324a258d0499930cec12983d5079e03ec16086bd1991366e5958ce91a42366c6cf4de98a3e04249594d9b81ca0b2c6cd803706763784128822710161f4c03a80fb196101d602980749b370bac189943a9657226c19d83d107a651d462985ef05d60c645958e2d19d237847008cbb04a2369c145822310161f4c70a8cb1005e366c1ea83cf0d7a0b126cdc33b00a6039403a4ccd847e09cc4004b2b87a60f4462982eb06760f541e7803b16562324406822704a2395c9568ce296570f4c1e88c5305d651d42f086c10bd2489ca2a8b2b1a0a33e4684851b0dd61c6432c4b2b87a60f4462994750bc217a49139455199a366c59587191bd21b0417586ec9bd319647444cbb87a20f54a224b2ba8aa0f4c9138d9b00760f44629831905d651d42f786c106761e5c0f18cbb04a2089c405885b07fe1bac23e8e111656165c7429277090a394a595c1b707a21e3c3ce83cf287e2caa6cdcd9b1cea143c0ae8e7e9b37149c28d815d1cd533361e983d118a60baca3a86c1244e51546f486e7199a399c6cd4ccd8dd63334733c4471ccd32ee1e983d118a60baca3a86c10596520465d86ea9caf0cec1288253195537a638c83d307a2314ca3a85e10d8217a491394550cb20bac7388e890a361bb26cdccbf0a36333265dd4550596520428d8dec9137515419d83d107a609546cd803b1976489ca3a8c530d820bac44d8809115a111472b8e671bd2146ca26c7210dd532ee6cd8cbb246f11146964cbb9b3600ec19d825528aa48dc44d880b256232ec29984452906395a65dccbb19eb111467a4cbb997631a471fc4451b5932ee01d833b04aa226ca2a8cbb088a395a65dc80b10b64ac419d862107a20f4c084851d025a0ffc226818708fa111471f82e9001e007405f80fb197538fe36086d31c7d48de6cd83d107a60bac18982e30da611147334e3f87d60cec107880310162204400885b09fa19a41ff85711ca611f42004e1f894610026cdcce91b3632c470ac3d5079e4ab26cdc4531c3d308e2b984688677308c19d84a929193366674828d1b4d0cee6cd833b19b238fc03894651c2938fe6cd833b19b2513491b833a9b370ceca0b8d9b1992366c19d8cd91c7e10ec731548d8676505c9458d9e99e3337473e8cf0a9171f5c43284669c2b32c42208e14a913002c90d54659b36519419d54878da24b5aa42c60b2435520e084812aa9030f4c6fe92271b7932d639e816698470cec6118cb4a8ff1cf4329547d82120f441e9945505d21b4c73a547b820e04246a494551ac9386603f80811b4e39f470c54798612089a194c6190652485a6a1c6f70e8532d619d8d43196951de2ee85e70d1151d61e883d328e7044c17454718d8a1bb2a37c35f18c151b6337927ea8d714cc2978d7328cf1dbc6b554598e861c840764cb5a8b232d4a32c43519b2113471f4cb599b2519ca328cb4a8cf505c66454658866516666c8e1528b238b2a2ec7711aa150ee1e883d31c6250ec6e25459888248daa26c433089a32d2a22c08d05114b3e03f80aaa46f505c6584cb5a82e32d273ec3d107aa19ec04c82889a870cec1e983d51a8617741244d9b98460cea6c9c66908cd362e3e08803044d3626005885e9a87350c19d4d778bfa0bfc6bb4d83820e0bec91b4d778d8a51926a1c3d307aa217c00582469a231f2c4054cd987a60f5431a806d049d32966528cd91cfe1c8473e4cd98e4a1c8c7444ca59be237e438f8dfc98470f4c1ea92ce880319bc93b433b880234446c98d830676013442f8d930c26360a19dcd931b06308c6a1833b0066516219dc47d1b26360c30984a9093633646c48ca519b235dc6c98d830c26308c6a1833b05d60f541e782290c02366c35e82c7080e4a2a652cd770102362c6c98d8310161f6c05580e7080e32926bbcc231a86511c1468d769b3f0f541e782be9b2f01344414d939b1610046888443088e364c0ae8ca49af302042fdc80b0fb602b2200cd790bf6367c2998d830c2610026c7c58524ed) (ReplayFast.packedGroup 6 0xfac22f84a10ee238c2250c6050d8a089c16b88291005117e19d82511bc10fae03a82719b8a0cec11dc3391bc108e60f481db02c5062e043840100ea08e4668807519be062c11d8ce306760ce43fd426f86760f441e983d5185630c41388c14847714bc2998d010ee6342211cc2390476345c29785331ba61dcc6ec423b847208ec297826e847708e411d83eb0a66117c3b88e8488bf06ec3b983d1079e0cc41e143eb867634dc3b98bab1a7e0fac1298e1519390fae2938d350a3634c4303803b0676089c1f588030baa187431188651a4a150c212842b095e005c28285710b0a34a4042846a87d7181c01d83eb0676083c36282fd0a36089c69888031002197c33484a11a5109be29687711a7d09b60fa93e8847731a468a852f0a6636d43b98dba847331a411c8e3f18d2512c6dc42398472385465484471b9508e63b8803b0676303c11c82551b0508e63b88c0f175608e4a258e888473041c303803b07d60cec10783d107aa1b1422f88b1044e1fec11c823b046e307c136826f25cd303e5d58d3f0d8a48dc69d87fb181e34a425187ff8d7a49d2138c2710ffd303e303803b067619a460783ff090a1dd469b4c0f8c0e00ec1f5820f10ae2174400880d0476089a5d5c2fd05f634fa3ffc60700760fac1078237047a362a3fdc3d107a60f5462b8c1b04d22f2a22fc10725650b4608686cb09f9021e2008075010e3804673803b0c0e370468e82fb019e200c1f58c691b4a0cac168852f0a66382c3b78e1085a30cec10783d107a60f546158c31182a0b446664087880201d40ed81e3010e33a466f8cd1037a00ec30382f5031e08a4401880b101a4ac422f8333020e1ffc096852f0ff51ffe0cb87fb8ede340222fc10707d61fb422f87ff06e61fec66e47ff86760f4465f47fb8676083c1e883d5079e0b441cd8c0f047e08f43ff87c10cbe01f4144445f820e049213bc3d1079e2ed45db839b1595063e145818ba88e3372043c40100ea021c0c580751b8a0bd419d83d107a60f546348bab1b4d062e6e283331a420f440ed81e318d21dbc6d38e2903820a2c1b98197159d021e6868333010e345c0c58d590ede345c0ed81e31ba607040cb8ad683170a2c6a840878076181c17580cf10062054043818b031e0a2c6a3418f9a8e0dcc95c8d2907a2128c6968bd30ede122c69b418b8076181c17580cf100620a440a810703160a2c1b982d305b2176413b833b046e0f4459a418b98d214bc6a440cf86760f541e780ce810f0bac303803b06760f541e78d731ad6021c067c22704aa332415f4087820e0bac1f5833b041e0f141e983d5079e200c40592b110b604b41ff818f031635941cd8c5b18420cfc168823f047a20043e0845f019e021c3fd4d6586760f441e983d51ac935ae19d83d107a60f546b54d7386760f441e983d518d234546b5c3731acb315c60f823716e53576405885b07fd34361e88d0d1aba345c17a8c3106e6351a6aec3d1079e0c346188c3507322eea686cd0d1a2e14cc6ec8d598a5e1dbc6e94d5198d2368a686cd0d1a8e14cc2978c691b7635263b78db49a8f31a468a4d0d85ea0cec1e883d307aa2eaa613c85311a52eae1b98c0d1756309a65fc3d5181a2eae11b8b4e8a6b14d416c44a18942363a418c2d910621ffa573cbc315472eac11b8b34880301d46aa84011a99230e2b98c4c89f7061c1e1440199aa13ec20047ed87a20f4c1e78c2718520e6c57344fb89f651ac68644fb9a92011427d8d730a3614b46b28d6b036e48543ba832c89f70cec19c84fb1aca1454a3344fb808a31a46a3833b046a07a43cb83d103da078c1e983f9022a1b44284876f0ee235ac2cc8d510a42023c1b98d6913c6507c0ae806f004d10066a4833b06723354200860309f635ca3e4c10700721fb227dcc691a8e13ec1b9945c89f70f441e98c568803352466a84011a1a13ec1e883cf05d60bb4a1e8d5089f7343419d83391ac213ec6ac45359052230c37644fb8f1e0f4c3ce84fb02ba35cc3a28d690e46318227dc3d107a60f3c6158c5b18ae0c9c09b8d5107362be2200cd4906760ce466a810700720bc4200812b0fd621641ff8d6107a6136c55144019aba358203ac3d107a601d427d85351aaa335465f84011ae60c84369831b05d2003c00e87c91ac202f46aec0fb1ab3111c65047c983b6078c3b781c0880301d429a8d5509f6335465f840128ea343401c83d107a60ba408194551aca146c17587c908fa48fc65dc85d0fde04aa3e4c07528aa14d46b286c309f6335465f82eb1aaa146c20094751a1a0f441e982e9001e040c00e80390f92387c2b884fd110e1fbc096818701891f266b2851b1aba1f2442c923f08fe35823e4c0390fd604aa200d4551aca146c36182eb07d617bc2f08cbb1a8e10043e486ed1186220427e857124ee35743348d589b371f043f447c988fa12ac2518d6b1aba0214334857309fa219c2344401a8aa359428d86c305d6000ca3d8d0d0802165e3e48858880317bc2f08d650a361b0c17583eb07fe11f437688c3008a32ec6a3879703c635643348d5d011e100492785969ab30cec10788010c4235bc35e8688997f51541e883d307aa0b8462982e3001e00742f786d30512351c65f8d651aaa343428e83d10f460f541e783c30376483c6b58e1f1aba15cc6368c2504d22fea65fcd731aca3554686851d0072)) (q (ReplayFast.packedGroup 6 0x49c2ff8d731cde02041f785bd0b7616fc7208c81190631ec51983ff09ee13e4230885700a31f0440080510836383a720c4871ae639bc72085bd0b762fb42758bea9c834a5c6b68e0d85221dc47064cbf9cca35cc3ca8e671c8232fc2228e58997f145465f4e41891235cc04e879503ba07942dd8e250ae632fc2d68e411631399e04e84ac9ccb35cc04e8e471c9e386c2488515095a07740f285bb1906168c7208b14916b185c99c45378ae607bc0ee85bb0b7e321c29b85c10962135471d88b5156514de2dd85bd1922049c2df8e5d0a6e38dc99088971b1a32f412d8b969ca3393c2e08e449c831dc40e14a759ae602740f781dd03ca16ec69c8d2b037e34cc2b98e41164e14546919433193e34bc08080e714e9390669c81990ee2347a717c601006608a2168c57305a1383e30e92991c7937ee1b992b89baf1b4c089832105cd35aea3081dd03ca16ec90c8d6a98af1b0c62b4dd38092184ca2d4d3d8b7616fc25885731641341e2de85bb0a0a4b8c00b85e92531334697e872e80af015c3e04c7d80c64a6245ac101112f16f42df8d2c824f049c68385bd0b7622d473983f9252a359428292e31ae6375c69e800f002e17a436085e11d164a6472088971d0631f42548e2f085e399263ec5311ba6394463e85bf10be38bc242840d18f5225e17f85bb09561f9c73385b91c5e061c30186ed2652225a45ac1271a0e16ec6688e8b0d8622d474184ab0fce16e43ba8e2f030e06dc70786030a3634f41888039184204ba45accd11d16374c72885730a2e22d26b8c4d3192933463b78e83024e341c6e98e510ae622d428c85151a7a38bc645c4a9243122d60938d071ba639442dd85bf190e399424084d51906322c55941279ba639442dd809d024e1dbc7418489116a38bc6b98e730ae614542568c82916b1dbc74186111ba639446b98e730b2e4ce469e4597813a07740f285bb024206540df85730a322c9a093ce8b024e3a0c45a859719a237ea2cbcd651ce6365c717851b1ba639447388d710c0a00cc2cb8e85890e0ffa2cbc6051aca39cc36185969ce3359473986c31ba6394402588831c5e121c01a86030a36165c1ff4e3f8e864c02668c309060a38fa45ace8b116a34f4018809d03ba07942dd8e711ce633443f58859247e38bc2528e758b721dd40de4cd1806233443ba8e0e9ce3399c2de85bb07f24a542828dd7001e040c17f8883025638bc3f58859247d399e2de85bb0a66147c7178e731c23220c0078504916b374c72884831cc9049e0938031006a34f42348e2e824f3a2c09384691c22374c7288e8b1c5e14b42ce809d0f2a12b465f44698c264ce2093cdd31ca216f42dd8d3d032a14c40938e2f07e643cc6b88605062611a40978e7325624a5446394711bad049e29881951ba6394424488b5247e375c42e8dd90fde39cc084812684f70ffc9d0827a9caf16ec2df80990cf611ea71fce0f1a7e35c26e9cd3b09363994717842f1ba6390270ac0e714e538466b28e7288eb16ec2df847508e600342ef885e9c171df42e44df583ba07946a38ded845606fa119c619046537662de85bb1ab1374e2de85bb0b7e109421385e7002a11ea6e5d41107fd370624883fe9b7713540fd80cd271536d606893c69b47184c2024ccb893e34ea646c1f71b3e172263ecc7d0d0a3232645c0fb0952332c2238e2e98fb16f42df8c8b1b4631f26d2c0d10d224eea6d1c4cd1cc9322e2de85bb0b7e34ec7288da3191616847418da51c5e39942418613094e341a6d2c47f1cc9368e2638e649b3f4d1c3584c8d8b7a16fc73284e1099a32326c7c7b107b534c66988d069b1704542854d658b7a16ec6b24d738da24b8a6b5c1bd0b71359608a85049ab30fe494a4d5180824b526a4c313044d336e677932119b5351e30a93c49a7f185419193c49a7716ec2df8d378cde11ca698c5bd0b7e11342198c9b19de34b603184269a531d7c0c183909a4b01b49b94d1da5fa1caa68bc3b725b534563dd87488e971edc3a54d0d83aa4dc2684c371050d340602d8240984702042448c2288d302040848195091215cc09687e910ca22042348cf98bb213f266fc67119bd33c6314842897570a445d54cbf89d2167465f4ced861e0a441144cdf86fa0a1a668c311032648f2664c7530b2532fe2c985730912320a654c573190522ee14688ba993b19c43444c57a47a308695888c70dd9307e15393ce98371a9c3444c0f8bd209325d5c30d032648e411448c38cde11da408c5e725011fee33d84788aa71eb495744a185fa3fda200c1470aa50fae38a93f084f700ec1144001800217441118803102a20a413d400185aa0004416880904410b4e2e8822884df0c849d4418b99be062c17a877119cd063e99d83fe8317062c67387731a020c9c303803b0676063c67882d319f21b44137852119fa507c6718ced06720944311805b044e090c408880484df0f441e98c2b18620b3c13742d38a2a0434137418f9a021e5c0f184590b3250c467c85151185062e0c7803b0c0e08a440188151052062c66e8e7d101e0cec3cb81e319c60ce412882d305ae1b043658cf925d61dbc2cc42d384320cec002810d048633e430e862107f21b44682860b0ce217e20c5c33b06e6062c13dc2d505a61764003827a83170ce467140cf8c0e00ec0674087880201d4043818b1b8a348401b82fb020e) (q (ReplayFast.packedGroup 6 0x4ac40958d950c7238fa095c1090a2604aa949c51f0dd5399663e8d8700c207ac3cd82cb06a60932684c8290426200416c865f1a1135ee01e8d6b81f601ea29bc61d0c42187c7328ca718fa14dc6bd92148a6f188430f8e65194e14dc175924f1ad6507465f830b2429493e18392148c7b16f42df863c9ccb493c2268e64a49f14dc175861f0c42187491b92151af60c1c1188d6a9af714dc175861f0c4218e401488310836336c6b582ef060237249298e049817042428f812a9467098411345cd9816089a29bc61f0c4218e429b8d950b9a00a466d8d7b0bae493c286850f0a2228cc7329461197d493e310861f242a18e42e688311ad6097c29b8d950e4a1e6c3c68749173536460db85b89af718e42e68d65083518f66e493211af517360f581dd0a6e04840b145378a6e18fc2e645d78b7a16fc6c893211c7117362eb86210c3e485429b8ca704c6493c2e686391062106c6b59227005e0cdc1138809107a18f41b645d78c42187c90a8537194e098c9278dd90b9a187431c8cbf252600a44188cdb1ad600bc1138809115a374c91b85d71cca4ab628d8e38a52714dc31fc12125dd14de9278dd90c3e225c71c815d0a6e4ab494981090c4248542e6812b0fd64ac440488c70bae32fc31f82271ad61fd630c831f0fe9175e2e685d7289938fe3c6879b286638fa956c61f0c42147428f8e65286632fa949d293006e35aa949c639106200e48798e64a49f493c0f5879b06a6187c310861d25de225c9728d86a49f188430f861d02ba329c91b84531c6d48de2de85bf0849329e2de85bf196e4c846535219861248562de85bf1bca4c846bf4cdb8b7a16fc66d4d6b8b7a16fc6b54e8b811a0a1242cc41b005221646814e899d120bbc1808dc29d13377c17a8dbe995314542428ca89a6334c46754e838b7616fc047847a9c4f012490d449d8b7616fc24e92929b1710f42198e2699a707ec95a48599a62365c6754831805239d49968cd2865304343658830805316ec2df802900fa19bc23d800d065221625f9c28f033202b2194cd3b0b7616fc337847b001a126c66581270652358c2228d5686531e543c68d3f06521dda42cd2d51a1d1f7636186ea80fb049c0148e571a76126c03e828d1c5e36a203ec0291a76126c0938e2f1c4216ec01485bf0cde11ec03e8d3b0936332c01981270c0238ac3ee87db1016089412f8de28fbb11f401980ad0156139c34285bb0b46301a372c82905a91706310805304b60902028c701115500a62e080511b2e1f74372803300511b9673a8e831d1235946b381271b2e2fcc3b78d8b1aea216428d86c3115a1b943908d4e9d130a447448e829c271dd47094e89824e1dd42198e05089a225c6574e839b2e39d46ab82910eea380a5f9c6010bfe17f46ab92971c6500a6014803525aa355a3eec0510b822fcc0938e750ede365c6b287dc9d0319c41434e7580964b525f9cd650ede2fca717c44d0866111471b889719792fce01981270c02365c5f98e331b162174406822504be37fa5f9c033024e18045f98d971cea362c42e880d1c5e0c3c17e87751b8539d601981270c0208345f98d971c3638947328dc707de020408686cb05fa38bc40188290f82200416c865f0cd20dc46d488c51b0a014c02d8cb3112e385a6c5c1270f1a1e6c3a18d8a9ad7188430f8d459a8a4c846ad4bf38ede37646cb81271ad629d43eec5bf1aae35d46b38d5f0bfe00d428d8081090e3a145f9885d0fba02ac723c4d51ac5362e22493011c8d35ae0938d971ad6362a728c1fd0f660f8493793169c8f389c7258e811cda146c7424d8b8066049c3008dd903d61e343cd8355244e1d0c6c58de31bde379c6bf8dff090e095428d8dca9b171e340ee825f16662d141ae836116622cdc18c83e69ad7365c2de85bf2642362c12f8d6a9b17362c70d84331c69362e3008033044a202c3ed85bb168216fc59d808108b602ac26a8e21086638da6b5cde3192f10cc6f245c1992e1702689c1dd03ca16ec73a4c9f8ee635aa64bc127087234ba2e0c0511a4e17046918613094a2ad62de85bf1b12109a2e0cd270b82049a028c0510835170644b844d193d14de2de85bf0c42187c68993211a4d106e0938d2f0872349c44b8453193d014620d8051156a14dc2e08c818f1a1e6c71f45c19aca1e343cd85bb0e8232042e085730a1a325a2e0c5c11cb132062dd8e811cda145c640453780a2106c55a8d651c8e16f42dd85371d0239dc2868d8a8a6f0274093871f1cda145c29b4e478e324c0255ac1271caa391c55a87211bcd391e3c6879b0e852ad672a8d651c8e145c04e81ef03ba16fc7288e4b1c8a05740808ab49ce711346564e7189aa03340fd8e67a73e03ba732c5bd0b7e188430f8e0f9b0a4c8470b4d958b7a16fc6ca93211c75362e2b98563192132fe2de85bf1b424c847214c818ae6325a63dc5bd0b76362a42bc11305cd014620d805089f3331c44b8e3c80a301440148035006638ac6b6861b243501467438d651cde1b0c09385fd1c9e02047078cbf1b4638ac28d84870b7a16ec2df8c81190631ec1ff84f908c2014442b4e0f9c1e11a47154e418c26486a707c09d07f612b265fc20d042635b46ea8a758c2a4f7a519c5bd0b7e188430f84f79b324c8471e441b813a049c53a88b51cca32fc71584ad0835014643283ef00a2119a20dc487006a) (ReplayFast.packedGroup 6 0x463a799d0a5087642726f7cdef2341383e2238e0e9ccb10cc22290989c97041c29b44a189420bec1899136894312848154e159c2a0bf417d90249c2b3fd4189912e9c23384489d83131ff5384617e82fb2079383e2268435237937be229843b232536ae6d58f4f08663cca6d5c445085e3cea6c5c44d086a43aa6a2c33b04aa09446fc418b831633a269ed2e123e6093267fc1e503c633069e482e6997316fc06c81f0995f085c1fa8635018d327e2d185c68d371a6c2fc4aa183ee1ecc55048d58f66235264dc0cd09ae1a3425b4589812e162423c427b807609ea619c08d050d232e10288cb280616ec6194c7b840202e40b44c5784060f9a607d21102c12ad60b7819e90bf157498293eb0b89067e0fb819e8bb722a442992688813186c2044597806e0c4c62b42d78d8a0b5a24ec31305fe352a23ac1dd03ca16ec31c8475093a35cc2ed8ab519fe39b4014812118f606fc73d81950b2e217c69d8e4a90bf15cc2448b188b2f18e40148e7b0b2e126c72545db9ba6127623a8d8b009d11d60278639181e11d424e841b088205746594537806e48e4113449d981e14dc23a8d57006e35cc712810900fa180424e804f088232cc2ed94208c7f06d49174475809e1104a19863908ea00a420d8c8b193511d66b994331982185c42f8049193632bc64f84750c7d217e42f8caf9ba6129424d8c9b0c7f331c2cb8cb88a6f18e431f8830893b303c24e8537025632cc1318de28a6f4a5ca1992ee893b303c0f781dd03ca3844657812100fa127429b8d3d286604046a28e0f19ae358c65180e70ee606fc5394d4584c232b269ece111bc514de6078e111ba6355c1308537196532be60786390052378c6e98ce4893b303c7088d73009e07740f2812100fa36ac6578d571ace1274a308d5f1ac635b40e08d451a7932be0908c0f1ae6013c0ee81e504c237bc29b8cb3195e1274a308cb9197a331c0e081971a7936ae70a860104c200dc6b98dab286638947018ceb02122eaa6d5ccc1021236aa70ac1dd03ca04840de81ef1aae354c66b94330326328c0808e151ac5384612f82631aae50cc6514e0f8ee6335c0ca8d6c9b5732bc5d58c9a9b431864192822c9b0f0c1c1134d778f564fd26a2cd6d032e354a67cc2a70501336ea178c2a997f15cc67c8c22994f013c21c8d8c98fb16f42dd92e30a0a1784007921a956b10f402748b1820e1b147f58d76905b0834458929d04f1176e18983071bfe0c1c29bd4331bc501f602784330a6e35cc03e8e250a321dbc7154537956a1804106807d009e0fb429b85bd0b7616fc6078d851c660c4c28f8e2507f24a5428292e31b8e040c00e80170bd21b042f7847b1c36110465992e5066e4a0416b882d0bb60a9c3348da8981f10cc0274ab580fa2ad463e81eb0b7a1e6c2dd8ca71b0a38941fc92950a0a4b8c1a98017181d329e09081eb0b7a1e6c2dd853325ea36841fc929525c64bbc1a985e925c931f655a8d730c7e359a55ac07d0a3a147c6ab8e330c7f18fc095c6190fe901f63098407009e16f42dd807d1c221104660851f18f6333a03ec12b00fa14642208cc08c7b126c23a412b9ae601f42988441199d01f62208cc6809f04ac2eb807d194e4b54027844d0c79175e2de85bf1a8904ae31c812b08362ad46b285d6956b18e4095802919b601f4653802f0c02083429b83f118fa32fc3618ab51b0e36ac4008803243228ca6d5c65f1d0636ac71a4ab5825618e40148cdb00fa329c226863d0c2612a455a4c7d825618e420d802919b631f4645863c98fb01f42268ca68c7b16f42df8e0e825716f42df812b0c7a175c28f851d0a3232fc63e93211b0a185c702d489084d31f670b8e3d18f7129464f463d8b7a16ec6b9850525c632fc00780170bd214c429992991c7a220c70b412b825601f4653802f04c218049279420825704240838c7d0bae1b7431e407d912e31ec03e87711c0901f644b812b0bba399466d807d0fea356a03ec12b0bd218e4300807c9ccb225c6c38e3f80c235ea03ec07d18fa0c3401b8291032608a46cac80b2562049263ec5bd0b76040c084850b0bad31ee09585eb197e31f444b8c7a98fb16f42dd86c30d8a175c94a863c98f731f46ad820d1b0e32fc2fe812b0bd2179c29b86391b2a38fc014841b19b631ec74185d71c6a0fc44008dab8cd204446d54e3f98fa356c65f85fd0f1a1e6c31c8121006e0c4c90a87430e42097c0768227066220246ec88ad2526175a6cac5fd100638fc01b83131b2a089a71fc8030bfa04ac2ee86390836365401f9219044e00ec90d8e169b2b097c90a4c7d825617743fac041045d04ae31c8c7d1cca18f46ec85d7242a04ac6ad88310fea32fc18587211b2a43cc70b4d958d8604242ff80390a3a5102095ce650c7a485463e863902560bac92783010052106c702925319b504ae732863d242a097c300820d1bb2175c1f88c7d0a6e1e343cd8639256a36ac7178e170256336c24e8e350cd24acc20d8d95197e1d0c39086c301da200418c88031c0a0a2c1114d958f1a1e6c71f86170e9209ba095cc7d1c5e385c732863d242a097c3008dd90bae18e403e8033044e202c958812b1c7e365295ace650c7a31f46c38061042e18e497380290836336c01f8113011a009c1f992b4a5cf31f495992b59c5e385a959ce650c7a37642eb9215006e097c30082271016))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9296dc3a707362f5a967c28d259d45fe85494d125b545de0eb81e7020145c68bb848b090245c28bbd17f08fe45daa49d49305d1026e0ef81e701364842a8fc1cd06f14d560fd80a10b5e4d52613cc270e591bce02d824286671bcc19953ed984e4fb2a8ec30d2055546e8b0871f22c554668af91dd0e42476a88dcffd22360bec838551783fa172a074c0e90b91545608f8508aa273c7421a9150a8b7516c18491a3237e10d47a85511826e4b7aa87c137066953ae16d94eb071d46ee3808361237554360fd87ab09c63342a85c42100dd542626684d91461067e0b6819ea2af455c8b484332299524e3d0879f022e524a431c86308ad541e89b82f5214d5416840912505fa461aa81c3c9266151ee06c84bca3771eb4a3d4f4b81aa01ba79bcf4b2376114c21c8f36a3773d6421d91c49e973d2c8dd844123b5485690a8f4b233a10d48dd55019e96467422691daa9ff18b421251cba39646748ea8ca923b153f630494caa7f31e843cf879900de15641fc93f8a9f7022c04481f08a83046c1bf82e083a31bfc20681d10a8153e633a8284987f0b3461f4b9f8ac22e7aa7bc09503e153d62d69438826748440998026a9e71334a514d1d8ad23472a78c1a1018953be2fb8508a9db0b6c68b94eb83be0d4aa74c00b002a0312750c44d1d41539e00a8428a6634cc464f54e58de61e4c3c584ab0eed538e1d2939ca9c308dc9fd54df872e2cd2a6dc4cd081a536c2e554dd8c4a195aa6dd2a72725536600c842890f303442668878826704cc0b0549186ce5242a6bc4c726e5535634285b8a9a7534c565839b1769534e1d28397159d53460bf82848653084c19452a982da0e7c95454cf82ee0ed416d838ea99b085c10d8350a5fb4bf439654cb8c4a194aa64c66b0d111a6e34f869a9ecf1b8c09180a11ecd15462aa8551029e10a2a63c3f907ea15424d2c9a3134a17e20d4c00b002a06a406254c586c25072a61c14525a50b7e16f938ca0d30bfc8344c058ad61584602477ba13a10d484a47318c8a192c5a1472d8e621dec39654c182f206fa68ec7ab0dc616ac68e4ab583ee2ad20cfc19f0b892ad62e2889f014a1fcc55a54bf81220a12a5ed1db233a10cc8dd53d5a6e24f549b954bb81a221e609f8878898b30ec2628c4090f310343818878a973362c87354b789b213345f354b5a2c2454c21991489a3b34742e153778b6a4ddaa59c37d05054a263d585caa1730b6c922506da2321134889415182a20d5a7e8c5af01423ef229fc13f0a7d2a3e27384d3151d38467088fd120da42e2250c4a1214e3f4c17f9066833f4a240cf54b19f7e1c847e054af9d3a3efc2268fa6a0db0bfc189906ca95b10bc84a52c189c24b02a55c3b3077a0b9a43cc879096d46662d2845b233152a68528e659cca4232a53c2db1a2d52962cc859302fa4b5aa4cc64503fa5262a51c3a3285d52863d785caa93f1ebc2e14fd19c223f6a70ace151fa1497e92f86eca5831914a4c41d183a212da891d2c12245422e226844121155276769908d089a4292a4dc4cd285d52662b59494a92f00ec1ff54958f5e367c2e55493823607c2a48c3a52871303e2f285e3181d523e0a88354a91b00ec11340e98fc603a2680c6231a0120d68a48f13086a454a1a3c835068d4b3e01992cf100e0892a40c37d06611fe609187f8a13f311c26a8a9e96d72e041b08b6a95032a142698a80a0cb01a41264fd1a13e3f4417f9064a8cb022ca32547d80da4a02639c4cd18e52ac655884c7155951eea3883dca8b73b4ca2d908ca8e3309c39751239eb2448c796454b80d6152c215546ba04237bc81e5467a14e0bcc8335445a88a2f3c1ac8be4a8cb069c05e542f83fa50baa2ec08b034e0312a2dc4352131218e43185caa89b2334469883510a60d1c0e483dca8970e04143544586ba0d9c5e254438376030aa1cd31724de4ceaa17c7b327824cea998c74d2661508608c850a99a315ac66885caa83b1c04397541180c633c29fac4d517ed4fc604680c09b37366c09653e9840206f29efc06308514f2e362810705b14f1e096800701594eee00a828486530fc419453a98616510a9cfc5fd2899062e03a818a90bf167c42f4bf380fe2fca5d5c0331755222626888889b0700dc6c1538989ae4e22445c5631115236ea0b88daa073189481c4cff823633fa64fc1f7193d09ee303827a956b168c55a4a338c0228ca9cbc0fb2705361e01b8d869d0b00d474248b185fe22c23a5c3d10e95370601a8dc0a717081c0b0537381a24f2a9b8c171272d4d4e26793528aff169c2bf4827874e4db213cc5b3104d08461088278a6771ecc1ed532980824872939c1211061487e06c9272a41f1ee490f4d9d8b76483a653cca71b394bd626689d4a5cf286c2628a16a56b10e4222908aa56705dc1c9529d8c0e14bc13d45978a3e165a94cc10f02754a5623880dd0979314638a8c50a4a7189431387a4a49f0c1c1858edaa47317ac2f18652a43301ac2135215a42a111c21d9190a42b3cdc2178f2ca3e719cc23d50398cd618242fc4ffb89c613842668ab09feb18b42144feb8f421e642de814f0aae3cee03381f09553136427184cd15513ca627184e109b22ab2707c20101aa07c26f7c52d0a6640e26d5cf291b56383c2208dee9b573ca46d58f2b08723cba794cf291c1e3cec6f74f299b563ca279dce0f08a6) (ReplayFast.packedGroup 6 0x1a343d486450d6222e445f888d03a1365601b8d95044d074643e81d0a8e31b442815203a40651c45dd839717a951c61d183991861480e5ef9203186942b685691b6a89317b4a6c5379a6f203c29e0c68d025d4eae03d805d00c613029c9c06300f54ddea3883e0a6cb0eec62b4345909a212441b883f2a3e0d1299fc7ad03fa49a42b593c09b4b194432780c68fe3369440e447588ea049a097c7b10fe20f6a094c6070a3a0424a114003825e000c09447ff89361ffa8f9c6290cad34466888220991b1ebc6464fc38a5e14747e14b0d8b5a167c5864b2d8b5a167c59651d3840a04dc0b981bca37b52d4a9d914f085e45622cbc6050b2d222e2cf888aa19f1ad4a7e506d8d224e4a519c02f14650b7e38782de98e31d4c9bb4c5f8e2a523a62cc63528f9309e1dc93aa96cb139499f46f996ca309c37c8c70984f0d7c1b58c5e96cf07d461346f986c631620d4c6f922ce54840d48d511e4603943cc80fb0d6e0b049b2906d0d421a8c9ef88dd189255948678b67173e474c8de955c96cf413c5b594bd18e6323c267836116cd433e17590cf173e4334a9d8443229d433e8af914d1f2e123486746f9a2ce1be28e9cc8f06d631ca8b3c6b52a811be60d48d510cd63c8c3d0879f0f325484aad820502ae057403b910501ee1adc160916703e21a8435188dd27be1be48e98689080e12b28e9c799012e47cc2c693dc8df3178437c833506620edca4951058eea1dbc19a504fa20a097c12c904ea20b42c412890f4a1cb43941289090a19b4584866825520ed3f168d68fc5090e474a867d079219e3e5c8b4910500660954a24516da1de0944852505184b2097c82850d1a1a245b412a907aaafb0ef4160557b94be298c2758a5897a72f6c5e98ad2887b46f48c7843d234146f62248431237955e627084d9099a31faabbc255215955d60318ff4aae710c42248443237955c646c902d0a52143c819556fa10e3e84146910eaadb2c2c2d18c74aad74b1c25655699f1a41641478f72aacf010c441517d885e11148be55658c26101aab1c4851f65558604b858d0309557e146910aa3d73da4147903e9f1b0a44145908304aa3e32856d1eb0a3a40f2054c51b0a6602a412a90309fc73f8c12a91a9236d3f5605490ad1fb902a628d85331fa9001e0ca812d000e02a27f1cfcf1fc60954810555da11a438412a91a0a1f347c485b825521f120b6146882caab703ec0d45559811e128c06241a98d6e06a25b4c36116d1555e3e8949eaaab28441cd8942aaa71ebc62e5551966e2d141b08b3296cb2e345bc836116c94d9615582c09b27364c9b2552f83fa07dc55f4c998c96192464c4d93918254ba042c0851b25553e1b98aceaa9b2c145f1510d97be2b5c1cd8bd4a1070a441458f7a9f3f3e7c841828d2219552e99188c28353483c0d44f2384123c8a0d4c1a92a960b0251fca5709a628faaa5c0d724a941b683682af04120b02aa4d211260540167ff900d0a364012774c36b06c62f1212dc25b1dba3b6476282591d913b7676e825f04a23ba276ecedd1e35096e12d826304ae0974829425ba156410c12d907ca157098412990d292ef25dc4aa836112b93f6e7ed851d2155459e31782af25013b7612a8edca2a34544299851d22cd45468a8851f229542b628e90acaa8b1b0c3764edfaa8a3c9c76582551dbd5516aa2908704b64112aa2c25304c24372847d08f1f9e147c84b55418c4a54d63048656a7bb4f742b754e589c2267a9fcd3a31b553fae1cd954096d72dac5d24b9f8ad62e7a770cee11fd5445e9798b369dc3445c7708ed2a22f095c12e904a9fd7433483b82531e253b861288ee09e2f4524789844d22c13be6011821b215206122c3d0cf22d2096c78b41a99ba61adc0d48687222e1a8432b80fd017202c42c38dab0d461a841fa84251fea54d400c80171fd64b14a728501076e06122c3c1a90d0e1adc90782c10d42195ca9086b70352483c1608dd30ade36ac350854b0d4602dc05c868701fa0fd47fa8019002e4b149fc83b729c906a635b866b0d12182437c878b1ba61e4c77c86b70cd61a2430480fd0bba06a42f08dd3222e1a8c6d584251fea54d4aa285871fd5445e35b920f058141b615782c11e470ef496c41a98d6e19ac34486090df2374c3c9878b03523be63bb83c1077a53a416086a31fea36aa0d4c6b70cd61a2430485dd1ba603f407a920f05821a8c6d587a10f3e152c7fa81a903e13216325864919093bce81084471d813bb67918eed1df211147794f23a0da114c88b4f1faa923c9c78f84451e455526aa48453089a45caaa4d179088e4612aa3d21102cd55167fa9535002e1422a8ac6dd2a29512603f828d2891550e1b088d49907168c641554182da09b2a9fc56f256d54f60b08165028e15baa9dd4b5088a10e48a353518f5e4d425e9c39b074e2f4a613c7ad184e0f82631c3a118c54b6e08c8504960b4b6c56e8399160954e6008801f01894d4626e9350aa6f191435855358f3218b42a894fea05f40bc28d901e98e71384639549989c25262a99c7b107c154c637b8334aa5f1ec4357552da93e54ae9a386acaa534f0493453f98cd61e843c9879f280a04040f884a3095602c40c285930a8614049fc862f0bf1445e2239116aa4f1ebc9a8552583fa548e3d985cb24de2072355c7b10d5554863c587991a8553463d886ab1182)) (q (ReplayFast.packedGroup 6 0x23340e4834687ff1bdc2a8404b809648720c0cd510201015602a8d6d0a6a43cc715407d8b7a16fc0c040558a6a38ac6e98cdf0b7e015466384f900fa5724a088e3d0c7a398472785bf09621af42708bf680fb0ffc715807d0c7a393a03ec055198e0ffc715807d0c0a50cc743407d9a06020402a8cc707fe38ac44b8e3d07da00cc27c820d044a202c30e95c50f96016c03e943309ee3a1a03ec07d27c2049a30ecd39276200a227bd5c50626508a1ffc055198e340c01984f90c0e0894405885b09ee3a141ff8e4e89ef1e6c2df84f71d0e35cc737851d0a1e00a473d94110e7a4f7227bc5330a36573469c43ff8fb20ffa02ac0551c9e187431e8e2a80ab13dc74386051a060154ae482531b3218ac3e3861d1c551f1e30684058d7a195a02ac08107de015401984f9041a089430e8803101638ac3e087db2b8a34e4014860d19f202ac23e840489ef1f1c02ac5bd0b7e014c02a84f68f8f340c3e387d91c9e120c73047d988fa34ea3e3cd030f2a07946848e4f1cae36dc03f861d1c5635cc73783f10f8e040cae2810d0fb234e2684cd0307de020430e8e2b0f8e57146fb47d99baa01346eb832102760ee41c847c7806613e410687c70fb234226fbc617267234e2684c0ab19f3039c73044f989f2337e29a8e2a8c3b16f42df844d086a049c0c08e3c8a6b16fc7308e2f085e111c0938e3d2822331a27cc4f91ba6383468144f989f236dc1468d031cc2572c2de85bf085e111c71e8d2d198d13e67438e571c9e573c9cb85351a0602043388313006e5714ae38605041a07ac3cd84f91006089c30e8d99118a0a9c60f837d002a0d4c123461d84a237da27cce571c9e0fbc41487c10c3a23146cc805b00a613e230ec37106fa0b646ea45359d0e4e5c18995c52b9e395c72783ef2b8e181404685352ba23754ae988291a120b6430e8cdf06e233e46cc55d3862600dc3028803044e5754ae981111b3157563028313006e200c11395d103d61e6c2f395d31b320a9c1a98248aba70954129812727c2331aae8c08d062600dc72b8e4f07de571c302820d1bb20df473782870502197c2f382a71b32337c40087e9100648f4113818704a6574266fc5bd0b7e188c2128e3c8a6b0234ae78e2b0a6a337c6ea4535a72e3a1cae295c70a660c4c3028e8106e214d2ae6cd651cdd4e5eae78d392b9a049c33886090d7a1a2472b9397276212b22e6c6050b9a55129cbc08d036a12a49cb8e611c56111c66355cd8c7200a4ae68d02aba34e5c66355cf8f2a1e343bb55cd9c5e572e6e98e2aab8b042408395c4ab93049c12f8df6ab8f1b1436195c59baa376473752f789ba4bda937cdbd24de54ca5e0c5a717811ace2d3939d0d664c12350c3d50d421e92415c1f710550606314842482fb06040be55c3840e0f9aae0c6291b0156fe34f841f098156f607d84ac82fb05f401345518f6a1d12280c5010e1a1542addc69729b94f669ec85f8ab7319bc23c55b7897612f43cc81e70ab1166e3a9859a96bf12ec25e879316bd0a860c182a0ab6b0ef41f347578eae1d6c2fc55b38d2e488aad8c6050a2e0c3caa255af8d0a196aad6c0d9098156ae1de82beab53532c32986290981569e35b87a4a4ff5564047927f0a9a0302a3cc25f28f1564e0229592ab4b023c02280c0ab47128c04780c0ab430a6c161559f802e4b5aacec0fb017d566e044808f2445566612f8d86ab2f039403d5595822a009aac9c1b52ab1564628a827aab1f01dc969558d8d1a16b42698c8c864b15b419252f78f5e1722372c69725ee4f3a000c2510672088400088030bb21b92ac5c6f10dea1a6aac4c3d30e161e923fdc0990ff5194603695888c9f194432785f8a6c31c243a14ff38022007c0604fcf9f9e0c4c17e8ff2a11702840518aca8ef74d84845877aab1318d421453619db23b342198ece8aaf1c442ab506387064d827e7cfcf05fe418aac3d3c905c51b5636c86d50f49561638687a50db21562ac1c3130a6d4fb6315824c8d9f1b3c36687a487c307e43d693ed07c156063aa8392a68b07e41cc83de9be703449a24df19be637c40f855298f6207f42709528aaff1c1c38285f8aab719c461953698f6a1bdc87152778f764c9438286f10e8547ee34684d70d5d45ae0fc936901dd36f63d78dbc8e4f1ea42738dbd1142228c46788af0d521c9a6dec1fb09ce172a2a6c685040203648b582bd243e15341fa8697244616fc35e867d1aa247ecaa0815d24ee1e741e983d1026204dc68a82e12ab6070c3b88ca51b7a03b2aadc1b90ede41bc65280ecaa8308049f48775037d4f6600f8478a4ef05640b985f323f545ae07d854d81b21a5c911921f0b7e08040808c7b0a9a16fc34b916b1c3e1edc6e986811b3a4f642a192848a9b1e74318866f23f649dc0f8854d1b3945ae3db87510f4a1d4c93b511fa23e45ac17e90788533087c14c53d99b3a0274935808727b206d4871553b837e0274043454d8a9a01ac21543258e12155a119c325046554de1da8c88aa431a3c0658b6488f719bc23d551f884a53fca89c6310f4937f692986529b7b2db46a68dfd05fa36f28adce4109591596a89915a83a315940e854fd826a04c41ea80df03e205d49c254d9a15a46a4a3554b58c8a2d72a49c21705694ede008801900f50d5e9db8356a91f177490d547d80ce109a45cc1f907bd1ac63d4953683a3) (ReplayFast.packedGroup 6 0x168467e8c1700921664337927f0d1109d60858e0900ea0f441e784fa832301d41e883d319d1042e000805303b6078c1ca810b1a6a064413b82750326065c67e94611cf109de0e09461037909d603a82750fda0cec1ea8ae1046e2ae213ac191021634d418682f71ad220bc6e84191872a000402987970f1e1ddc30984a70f2e0e543c78777032235a40858d351cfe0c4403a800100a60f440ed81e319fa06f40c98ae90b2e39aca2a8dd128c60dcc6d9410b80ea0004029810b047308c46b4410b8002014c11c859d0002014c13a83d100ea0f4c6298dd105ea0e540ed81e31916042c0e1827684eb0e543cb878f0eee00046cb80528473365c73c4075867607a40f681db03c60bac03a8dd128aa39ac11c8e7904ea382414e8d350ba60c846b48df11cfe0944ad88605119220340858222853b09d411c80751ba21e5c3c7829d1ad220bc3bb429d80ea3744a2a8e6b047239e428c82751c12065c08482eb067607a40f681db03c600dc09687eb101237c4128810b281909d60f180751ba2515411c8e7903b639ac175833b03d207b418b831b063235a473f8d351be2181428b810904a2508a11cc00100a607a40ed8d9702c501d603a8d69032300048798052815b02040cc8489015901d645d80751c12042c19d83d107a60f541b98ae682170a2c45d40cfa88e36cc0008053051a374c67e4075819e33f403a8d69288e36cc1468d69067607a40f681db03c60f4c6f8833907e1033e0008dd300a501d60f481db0646058a000c23900ea0004a238db31a7e382414785d31ba20dcc19d81e907a207b40ed81e307a637c419c8bc280eb00049968cfc800300043b880ce800335a403a8dd11c120bd4067803b067607a40f681db03c60f543b7810b19fa4f446d98373051600046f8410b9cf235a403a8dd105ea033c01d86070f2e078c14884910452564494e880b1cd634d43ed943117e6166473e8db2819f35a403a8dd10076181c19d83c51cfe0bf436280cf114e382414888111006202440a8829115a211437388bb0d8a0dcc16a92c304ea0b641d683ab067e0d043318667053a042c0c885529177511c6d948a780ea374473f82fd0076181ca238db3051a08a4405885b0b0a1bb63ba8e788b0b14b46e040cf9ad201d46e882fd0076181c1fd8cfd010e161470487752b2639e472480cf0a5a12146ae458587aa4f446d980751ba21b1417e803b0c0e0a2c45383731006202440a88ad2572392470f85850dd901d61e883d3175639fc03a82eb0626314c69a4075a8aa39ac5d58e7f07f601d41e883d307aa33b462982e305c234d42f7801d051222ec6d94ceda8aa39ac5d58e7f0a360fec03a823906323824148827b091a396a5d5d4551cd60fec03a860707a20f4c3708dd70da634d41718e530a3a0c6c5d58e08997700e465d4ce986260bf469a8c531ba1161628d852d1cd6161473c4cdf9f6210bc7d4484f909e22bc8fd4cc78b7a4f3244ad3c905d121ee26b8d9284db029413641cb88b61d340b89371198e22540e5887b09693366361810928813346156928086ff0dfc17448118c0a33b2088c03f2b2903c61538811022103ae07581cb01e133362d0845b198f17249f585829963137c9aa4c859a1e12746ba4c518492091c2f393ba983b02749c44ba989ce54ac94f45b582f231c42da81c10386128cad24b4985020244a7b4ae386d649a216ac6c506e60b52551c7af1b7a139c95148cda2a24012403d51507d51f6650c8a17004d1f2e30082228f8f45e48b9843922dd062e0c58cd48c3b11ec2564551823a53bc9ed4535843a3f3c89682fb204513de6428b8d0c8a2e2a053c0330452201c053445f8bda179432a42cf8432524a138cc5118b2317a11ec70b06a508ee9ed81bc80a7014c6aa83d30aa208ec138845f1c3200cc1678d21047a3714a1d83130f8e2eca11ec33b07a60bec27b823d17650b3e0298d5508be00cc70c823b04e2154419d83d107a6314c6e284f7047a2ecc1778de0847b083c16782cd046e08f44be8d1089ef0f4c1ea8ba7059a2ea222fc23b04e2154402983d1079e33a403a808718d237146d38373287a380211dc55100a61e5c0f183d307aa14d430e8e0119d2021c0da8c690476369c1348ae309ee1dd471485990b463072138c3d304e2117a1f8c251166509c613882eb0aa2014c6aa833b041e0f441e983d5079e514c03a8e2300660fc43e58d21063251d41908de11c021b042f78e3104a20a0c30282211b4e200c40488ad0fb223346668bac919b0d8437347d987a60f3c5e2839b026e2b323e5c3d305d61f1c22fcb3300a6117c6aa47c780a6355419d83d5079e1f1c12a82c10d7a38b23e3c3d307a2514c71183f100a6355419d807500663864084820f07aa088440187c1047a2cba2a8c55106760f441ea8aa304770cec30e80750476371230ec0531aaa0274a238cd88aa30f4c1e880531aaa0cec6f0825116c114d60298d5505161872029c0531b8a0cec6f083390aa20f441e9853516c22ccc134861da88e369a029c0531bc1154619d83d307aa37840298dc506722d2429ac33b04ae096465893291c59014e19d83d107a6514c03a882f0ba6388c70c8e311a420fc4084851f00620c2c0298d511961014e1078053281113e65e38bdb06c22fc227bcce92b26021a1a3c691297507262b587ab0c960d8c11b941d19a2))) (q (q (ReplayFast.packedGroup 6 0x12544d980d10d22345c1e685f5004a006c1f985eb07f207dc2d785c5113a21d425b9373081a289451082a10b360fac1748a1f02d6093c4f383fd0f9e438419f91288b4b0fd416383f728f628742668495136603443488d17079a0fe43bc87d910ee289449785a303ee171444e88750f9e12dc09e840d14420fac2ac89e70e12169243bc77900420fcc2db80b90c391f663bc8a25058e05ac0b78171125e27ec2db83b9111d1de62d98cc8896b0fd41fb947a858f125416380250036008400984b50d0a1f622d2ca2d0392257225ac4b51b6d166e1fb83f90b3515f62ad9570896b23fc51481fb092a26cc1fb83f91316028c9dc8ce90fbe09a443a89fb26e63442249c5a526e6116c43b8875096a224c44e84930b92171428787790af928a627384d5145236de50e8d9987ea0fdc6764495892a0adc24a8dc51b32289466485b31b8136666db892f0b4607dc6848a1d092a36646e08dc5857628a26e0c5e30be2306a6ccc6851b3228a26dbc4950576178c2f883f307ee1a2405c8db38b6e12b26d3c2ad03e1367e3ba92d8924f249c1018944924f17d40128d21124e0124a5593189a430efc0244495892a34843dc87752b8536663468c5d8f5e134c62e4d97876601226bbc8f907d6242a0eac1d507cd35b63d5856b0b8535a66cf85c29abb0fcc1fc91ed23ca14548d745958b5a167c47285951219348624a82031a4135563d587af14cd080e10183bf25b1348624a8021002602f4690493d924e0fac49e4d2187ee0fcc2568d209a7342dc83582f320f533261fb83f9199134d634695269a43178c2f882b90d11135e4e9892313b603b48458d76892b125434c84d690e7008400980c090df1c24a63449587f20fdc24a8a25054227ec1e485bb1a6a167447f81fb1a1228746908a190996135c06683d50f6e36743a9892f0f4a287c0b6886f145a1eac2b4882b131521beac4870913ce28842ae813f2612171224acd350b3a23fc0fd8d09143a348450c84cb019a116c25a84950146262a25ac86f10e621d44518e0b096934d66848a1d1a4223fc50c84cb0042004c1fb9401144a165449780bf1fa1348634284d69a2f159c50f44d789ae2572669c3fd143d135e47f80731452342450e84d7019a334c51281fb01de0534451929f0b3e287a669c3f707f231c43a9892f0b2616742d98a190142334a684c6a31a1134461508a24911310349c88561111134261fa83f701c6130a681c1d9056933f68f191ad0a3647ba5e1cbc3129133e61fe83f307ee10348cc8a5c8b2b05e42ca4c5398a603c40bc8a5519f224241f983f7095a265c51a85a10146137c7de4cf9932e314c078817914aa05dc50383f307ee33f450f82bd19f133f61f983f7269226fc15d8cf9895a322e2f185f10d11314e078817914aa05dc50381e107e60fdc6298a1f1916242405c8a35132e16841cc91712305322e3d9809d0f4e322c52084d5132e0e64a094c8b87ea0fdc26186a3137e4d244cb4c53813a03c40bb8a0707ea0fdc629890919160ae44cb89bf04d233a45208ced8d2e12ea674d3e7273636d2645c0f103c2314c48487a703f602741fa83f714b21ebc27384bd14821a349524c538bc617c415e80b90d111e9e1fa83f7019603343d34c299a2e1d54190877681e303c460989d8982f038c9144c1383fe04dc0e0423d85b608f2427c9ef07d629423d3ca41245226fa078c2eb0bea178c2f883f507ee03c452d86fb18261d543bb87a70f161edc3dc899714b21a2450f83a3259a12ec1b3933b1212213c5204c1385d6178c2fa80f10df6009417381ff038608ac83740f185d6165452a85f5004a03c44f782e5184e281c3a682cd07f2012418b8a1f14a20d641cb8703068a4cea078c2eb0bea009400d931905ce1d546448c1301e2029a609c1ff25912f0e4a883a312b92ee6a408334976b07fc9f24bab83fe53022c5c7a50b16042a5d3c76b0eca1e92573d00b229e14748b2497d86aa22ee31887151b01072638081c8905705b42d783a1014a20aa453c159037d20be2d085af0b562c9a408c6310e1236023f6c491090e39323f5c6972ae908fe7e7823e8cd719ac33687a48f1f2e1c5c79401172d1bb6a00896e8dcf40dc7eb82fd1ff119ee3da87488ccf4fd4549466389aa2e4a2e9c7990f161d222cbc6f10dea17e22a9d0b10e4242ca06dc3d501b6025c0f84535a046148c80f44fb837204ea253c6310e1210b21f8c7090aa90f16251946c87570204055434181b2034c23b431ba0fa1c7c83f431981b256ca18bc1470e1215b42aa42d5819a15849a992a71b790a760fb85a30b9109de1b18c2884eb07ec9444273828a41920a8c71502a108fe29a90968473081c9124191813219ec142410b8daa1422067c5e90bc2194a053c70b11b901fe2d688d480eb07e41d3809f26f101263de95c2800301d400080530472042c7048771288e36cc13a80750002014c3d081ed07aa39fc30281910092033c60884a9093633f49118e5b051a01fc05384d51825033e73f819100921814a238db300ea0004029833b07a60f541e780cf17722ecc34284a9046e0b1467e80e5259d01260858e090dda39fc0c88605288e36cc03a833b041e0f441e9859d0092033c5da897d17661684139823f046e2ef4111934d10064f0c6e8404980ea167423e94471b66000402986130f2e078c1ea8ba7051a) (ReplayFast.packedGroup 6 0xb646de88a9113a07ec1fa83f90396132445586fd0ab204f43ea80cb019a1042264c68d0d1e10462798d0909dd072e16c8dbd113a07ec38088ab0d1a1a3c0e5849506c249ba0e5c3f507ee0fe4adb89ba80a335541e4812307ea0fe443681cb146a28ec4d98a391206222c2cf874d253e014451b41cb82460fd41fb83f903961f442088a5914c6222cadb8a5e8823072c3e88d0909921d346848d550792048c16c83f507ee168426e85c3114a205c2088784902f1bfc38084ef11be13c2264ca55138624342d592068397355440b849510ea1a3426481cb14aa24342d5920490f74c54163487594c62714437c4c7067d21b625a87d110de21b443a868d0d22271243acd5505b2072c52a8a630b56131caab441d87ea0fe437f8701083921be6aa83c902460b641fa83f9146a28ec4d98a391116167c269874d146e0144a4f486d9aaa0f2409183f507f212544368a35147626cc51c888b03fa167c3a68a3711ae01461f5889d00a227a2436c495096a1f4440bcd5505b2205c0e58a6303fa4d420e5c5a1098e072a40bc7810d1a298c0fe84c702e233323e8cd550792048c16c8a411496291c518888b09ba167c3a684f30b861c0445287850d1e26ecaa18494833f34241e6412385b21f4451e812314ce137452d85ab293e228c457895d10d9048e09183f9033e3674532419f8fa228f41fa886f243e293c2638a5b0b560b6415e82c7262e227443a9373102d048e43787d1147a0fd41fb819f0b722994091921f2802293a091c945033e29940b7888503ee296c3e88a3d0b5617d42f185f10bd6299c6aa84dd25ee066c454812310a603b490782c7104e26920cfc9450fa228f416c85f50bc617c42f583f707f20a8450a819f1aaa21ea0cfca15110a25140fb886f14b61f4451e85ab05b20fd490f8a4f098e067c15e8c6e910b25143e88a3d0bea178c2f885eb014a269243dc82b134921be489887b0fa228f426f8a5b0b560b640fd85c51146053405193b9138e34249f38a4e90db355435747d190de1a146aa8a6712ba21b43e8487b8bea178c2f885eb134921b63428a6709ce21b2437ca5b0ef229942cf86851aaa299c16c8dbd0b8621b648984d3096a293a434c4e70d5d218e28d8fc0902f0aec4e348018c960d8ca8645db8bb6545a3fec4d31a691f3626684e114951f0e1d992d88f070e9c55a46cb8f56327a27fc495123d13ee34894da89eb0dac15e82c689e70fd41fc89eb07d6290a278c3f507f235da277c3f507f226b41f589c089db0fd41fc896d07d6255222ec3f507f21bfc380893c883b29741f589f2882f1a3443d441587e60fd407d8daa818b1b2c062441383fe06f40ef816288231a2c25d440f889e464a200c7af09a61a3420742d98ac2156c16c8400881f1e14452829c8803159c52843e99a1226fa16cc3f507f21002169c2bb00f50b460f287a4831f00ec3038485031e0b4213dcd9f095906de303948c821b1c2c1a840c5821a0dcc16c88172571002698e8008810705dc1c5400980120fcc1fa8083015752f421784452389020e2f185eb0809015e0418056801309ec4f3801b07d20fcc00983f507ee0fe48c89197234a42444cb84fb001213c427980c51f5200cc04082d3045206dc405845d0fb6565c05542d387e621a20dbc033041a218c11484170f0503164f3801b002635aa004c2d304f60fcc848899709f60fe48d283f7232e0fd48c88411036e3ea401980090b9e17542ec822910061f0c44084ff000a287420e400987e6424413d899705a606dc7d48033018a13ec10683f9234a0fdc8cb83f523220fa400484f50ede46c4302822910062194400840f08d506de4f38021002606dc255959c882309ec16980c507e642444cb84fb041a0fe48d283f7232e0fd48c883e90826103420a84ef09da104423587cd0ffa21a6302876f236103161f983f7232e00840098081018910461f983f7232e00841f480130b9e218c062cfa9036e12ac06242d384f6265c3b788fe801308344348411081a00243e0888710060b4a434c20d08d621bc4368869082a203444282d385a613fa437c00910da11aa27dc3f309f6407447f830d0ee645d227dc2eb07e613ec8ba83012299218e106803301024ef213dc0130036279c03d83f307ea09ec848909b085e428213dca1f13ce01c42f185eb07ea288451286390cae196490f82bd10de0b1c5168cd30a2a09ec4b289fb099a07f43d9886284f7279c1f983f706ca09ec07d8a1899a70fd41fc91c1085e4752516c3f5243e0fcc8c889fb21ca28a615d931a944b28841f983f5144a28a46ae8439297928a651083f3145246bc12f8968945328941f983f5085e52f2512c3f307ea0fdc1fc91b9232247048e284850c0e00ec28a825f1b9528861f983f5248e453250fc3f307ea46b48e1842f23b128667e28a19232e12247d44a1d8962467250cc48509223ed24fdc96d081a25924f3c3f307ea485227dc025002613ea4d9c68f0d1a26dc6848a3093171bf437f94c7146d2576347868d149e34244e346f38f221e1c3a246238c461bca497c3d7059123fe1f983f9205a46c4449d0370a3a479a3ecc4351f5d169603d8daa896f1a3496043cd804217c414293a6867f16849ea42c7858e0fcc1fa83f728f6287426685a514320cfc4978c71144a116c6699194867f169450c83f5058e0fdca3d8a1d099a)) (q (ReplayFast.packedGroup 6 0x223414280d7116615bc51b841d1316103429d40bf817e030402881230336240c47e8685274e05bc48893d10396526424a419b80360fcc00983f5033648e42d2419b8182014434289ff079a030409182d909c609d4454885315c625820b7c5e30be20fcc1fb8db30d1102fe0608123017e24cc47281fb0d0a250c14492c0817f0304028812300420fcc00983f707f2132c4ff8a3504da240c05f82a10b4e1eac0b784e30b7213c404f8fab1f86066a278c0c1131d13be16c83f90ade10748f144cb8d0a48e400d83f300260fd42d2445b86d625da20ec0c1146a47f4136c0c100a20fdc1fc89ff054228e2060c0c104da366423e950881e31eac2e140c1818203c41f983f707f246548e4841d0a2a47443b791cc883b0fcc1fb83f9232a146c8e440c181e216ac07880c107fa0fe40288d9d02461eac16c85c3113e21c41fc83f7054224ac4c380a5092d03061368d9901e211f4028812305b217d42f187ab0b86228444688cf083a280c523845b0b720f343aa80c10dc21beca6789eb09931c041b0872a81831d541dc93a703fe05dc1e8847d05b200842f88013050a132437189d7026e533c0de89eb01821c041f480d71166290a264c3f307fa468a22dc051140609b407881230bea00942f183f300260fe43aa87b708b61bec4eb87770dc60ee409d8bd888b70b6490783b7058e264c3c1893702ee304a20ec1230f560b642e188a1119e09b407880510bea178c22d841d141a13bc4f984c90eaa1edc26587770dc21bec395920f06c20b1a265c41d07660edc26544c993e60144506812308fa0b642dc84c9079913be22d84ee8997132c16344ef87ea0fe41f58051141a03c409184ef08fa16e407882d907e60fd42b783fd19f24642277c755083a533c1e684cb8996276a26bc0a327cd132e1b38d1c88bb1e443bb40f181e209b623e8c8a81e3265c091845d0f5a0fe41fb8051140e0a8452a82d904da24ec0bb83b901e216744b4836b1ca109b60b785a9074e09b222ec051140e0fe41fb82a114aa11f416382bd121221cc1e6893b01423664520845b09963eca1e6c495079903a61b0933a80a301443bc8cc90b3a03a422e8c8b05b20af4163839b25e511760748051199216742cd81e107f236743bc81231266135c22e891689af0fd41fb84c7097a24da22ec7ab08ba0b642e188a11146233c45784d71286192c27a872e89af117416c86470e5e49e41b584fe81d30144664859d07f236743bc812305b203a4499893b11ca1eac0fd85c71152214c26f845d09ae248c68e8369122d135e90782c715c6245a074c0510ef233242ce812305b203a426b87ab03ee4bec44f87f32552274c907887a89af048c3d584d7058e0e6c0288cc90b3a166c0b5812305b232c4a1c836b11d1135e074802100a21de400983f91b3a02fc2cd816b024617d401285e3241e1bec09d84d711ea0e7c3fc44d7a41e0b647b3882b12fd10464d489cb046e2542074c051199216742cd81e103be05ac3bc8123146a24243d387ab03ee32c426f80a101d20e6c0cd8071058e04849c5428987ea0fdc345868d097624da09ecfa710c63ee2028c12300a204f452a899d05121a1451c42898f560b642d58289121a137c0fd87d10b96270c454849510a64d12144c3f5243e0af452382c7098e0e649d2413d80a204f420882c7057a048c028813d0f5613b42088495058e13cc445802102e21d3400980c109ae4c7414484ee89af048c16c85f5004a178c1f9801307f20e541df83bd0b721bec09d8bd90dc6135c47a44ef8f56263c47684df03f633346cc899285134c6c01083710be20a241fa83f909de26dc51b896104d20fac40b89e889df4c6c01083710be20a2427884ef11e22534380880089e30b6413487d111d213c440bc237217a1f5684191ea8fa3137c0fd827501464fba279c02106e217c41448013146a26fc4cb8269057a24240608969263a4c6c90980a31ed6094c7bd441189da0b6498b889d112213cc9b88d99082113ce276812305b20fd41fc8a35111628dc1f584c913d113b62cf85a11469104609182d91482222c276413d8d0a014609183f507ee0fe46aa8051027a2964531888b0b3e297c1f589f7082213cc24a89c50d2256dc52544f385b20d84a1c8399134110461fa83f91116297c1f589f70e021d342cf83c905b20fdc99888ab1286227446b81fb2b6e21dc488413d80a2355416c813d0822291c68484b513862a8c486441188224a34269868d09e60b640fe952689e712544e180d126d62672208c4d30d1a4f4a1f4c4eb0a7d04f66aa812305b204f41f484b508221a343478a411376222c2cf849509db13cc264c3611ca110466aa813d07d2048c1fa83f90822134c26484ed0dfe1c0442744ed8e9a0f2416c88ab2662227449d95170b6e314c1df82c68993355409e83e90822134c3a683c902460b64445859f0b86227445587010992191c27644c985b235a2208c4b50792048c16c8a41111613cc380933110ee24da1f4c74d0792048c1fa83f707f22424445859f121613c438081cb115622746b684d32b6e241a0e5c68d0d1e241c68488f0827b05c43a683c902460b640fd84e71b7a227409e86ff10be072a09ec13d0245072e455868d0d1e0fa4520413d85b236f444e813d03961c04455868d0d1e290c68489c083970b646de88a3115e139c26486ae827b) (q (ReplayFast.packedGroup 6 0x13ce10d821506b6087c82f445f88be191c84343f78ada0fda278c21b04320ecc85440138306004a25ac21b04320edc8544495936a24744d785af1fd5104634e82b487f300241028135270a5014057810087ef1c246248147040e0af49438163007e4e4a0eac7910f120ebc0ea838e82df05bc9ff43f5801203ec8e943f38a8634921f4c38f071619e474543e18e6a1cec3d2439384aa360a16cc7990f161d02169c7070c6d0b1e81688d90afa224a097c04300f503a63d9916a80a300243ac875d0c9d00962938511234d008629185210a1a46aa00dcf9d230606548094013843608643af83928013002400d86a701d201442f185eb0cae004c24a82c72636029c9078951082219248694013803603a416c9528801304bc454885300260bac004801b01d2014401283f307f200840c3882702760b1c02482d30ee22332169c0510bea0094004801b025e22a44298021104e0b1c02494ab2632081c3e188a1106e0fe418b80e914a2281c61f89ee825f0b4c010801b05b207dca50402185a6002400d80e9004204bc48f8d09092a24dc1d193c0825f0144169800901d20b6469094a3058d00861698009003603a43478021058e0e8c0974021801200842f8829b050a03a402887190bea00940248927077e0ecca55892b04d20b3487d400980120b4e270801a80130b6400483e105a60bac074805107e60fd40ae91bd0e7a4ccca0743e181d20fcc25a8435229108f6220914680370fa411e801b002613c41f083f5243e03a416c83f307ee13cc72895090b3a56f416944f1858e006c00982bd07c10fa62f580e90bc60fcc1fa865723790f8603d82d2847b08f402882d907ea0fe418b83e912e625544b683e1243e0aec4b2894d09df1a4443c43e187c223a21f4c01b047a17ac12683e909e213ba279c0e905b213b2278c0e905b201cc2788909046e23c424a8e510b3a1652277c07311f10fa616c805107f20c5c11e83f509de487c15d82bd058e13cc4f889eb135a1ecc1f444f3803617ac12682bb07ea487c07484f104a608dc4e089bb081a4c7483a44ef80e2006c11e85eb049a178c1f983f50cae13bc129931d0ef513c607483f307ea432c21a90c889df52e46c5844121bd13b63d985da85a703a41f983f51e1e0b4c78844b581d20fcc1fa9147088e454a22dcf1108663c6a20ec435089a45621f4c1fd09f50b4e2178f12847b014416c801b0026029c22d83e9047a279c514807a847b0144053931b0036004c169841d00a2029c98d86990e164c640a2845b0bea009496f92ef047a1d2c173423d9a12014407483f307ea0fe411e84b5119a1cf48de44b581d20b64276441d80a2029c98d8d092632051422d83f501d20b6401283f30026057425a813b047a0c842b2841d09db290449d8a070736526a20ec41d01d20b6428b8e50896b01440ae841d02b6029c98d86991a121c2c98c814508b608d41fa83d301d217d4012801b07e6004ca8888d105ce12d42b284ed0a36378c6d344ed81d20b64520899729e6276225ac0510e7a11d43a5445b892a4c6a1f4c3e907ea0fe41f580e905b2178c1f985eb08b612d432b9156896b03a402883f307ea0fe40ae8a592af623348aa914b0e7a10cc8b2445b80a24c642fa802507ee0fe41508a1105ce116c1ca839b26d2250a22dc0e905b20fd41fb942f28721f342ce8b5e87d30514028931907ea0fe41f580e905b217d401283f714b21074abd82a105ce54441f494f51285107607483f307ea0fe48aa914b086a3c521f4c14500a208f4a889554879b1c0c1f440e9883a4c741e6805105b2116c1ca80e91292265c1b2835f12fe260c37b870b066a53b409b8987262a246a22dc3cd03fa0b64a9184cd09b236643428a3081d34c741e683d700a20e541d383a3073203a41af8bc308b6245a074d31d096a1d541fc83f70542107498e805109da272c49180a701d24e9a276c7bb0dee1ddc19a813729a912d602889cf1256116e37b950e883b0f3402885e30bd6195c20e894906ca0d7c4bf84cb1305107622d85e3079a0b642f887b3083a0e9c1cc8689096a1f34a8b88a3115e13b49668a1124e22562276c91724e2250a265c70b0511116e49783cc883b0f3416c83f507ee07f4a91947b0f9910562d692a8879b178c1e685eb0cae0b1c028801b07e6004c1fb8049083a01ec20a8c8b0eea12b220ec5e3079a17ac32b83f307ea36aa1e6c2c7092a006c00982bd00f64c6c20e88e9263a0f3220ec01300a20b1c15e801b00f6125498d83f9062e029c98e83cd12da25541f0c8891b3225921e6c6bd04b50ec643e94d685131ed46a1426d9082498a0e5c83b1009067e3c9877683371ef43dd82c482df1f8c42a41238762315a078c6e306ce0f82074c2a72635030610387c2817f0ecc1f340518182014409182d90bc617c41fa83f707f202fc078816f13fe09b449982a109da1b2c2dc88a909de214c1f589e909e21a2415e82c7074e03a20b7c0bf01e212d409182d90f5605bc49b8a4125f6228c45781230d0a1f34a058a4a82df1334342923902de0b641f983f5297905be0b782050f860fd41fc856f07d61a1491c82c702460fcc1fa845b237905be25a80511256280c0fb805102461a1425b8a1081e302fc07884b510ed03c605f82010182014409182d9004217c44ff826d07a24e9c0bb819f09da28c4a8480f11142) (ReplayFast.packedGroup 6 0x483c1c584f28b8718ec10d8219215205c414d82171312251c15f82c10b5242f440e82371092260494681511b6a170c90f89908c77086c10c90a90c7619044fc85a9043205c410d90a90536255c3c182c08c83086c10c90a902e2085400f82170022190405e88fb082e1a747c38f6b141e1af47c689568c83086c10c90a9057a255c3638171042e086485e82370ef518ee32083a10c7605c414d82190d560b043c1895b103a4d24424896f251a36d44b1935b2a72257c0528f868f07086410a9057042e42f412a86bd221d1aae32083a10c760af4355877b8432085482b8217217a17942f6875d0ef309548878655809219523aec32512a51aae10c83a1043643f410b90bd02e208dc166920f129d190610d8219215219041cc838b241e24b2320c4f3122918ee10d8219215205c400f8011017a18ec320892d11c61a744a086ab0d8f483c1c546ab84323e1c34280a312611a7634787af2542207c434464182e20a6c10c83a11f0e027c05289010d0a0b0a31dc011003e02f410d8219215205c414d83d70b523e1c1628685221618ec04f80a5120118ee49884df11c517d605389a48be305c42f5c29b057d178e10a821721ae420412a86bd2309170e00c85ed0855166e0b8829b058115f611b8946821b086c10b810c89e7085410b8219217a415c12890fe83af075c1f344f184d2255a24ac171042a085c4e689e3043e08dc82244179252027c47d438b8716105c4c283a91251105e1ce839f12310e2e4bd89cd07422482192c21b042e4bfa105c147064905c624a817104160e2c2be84d511cd0e2e27882bb12c6134c4b8420b82e2125420b84f311ce0aec06b82cf128e256c4b8868b0f2607f410589570732364a105c0130716082c4b78395122a168c9d244f3856e239a20bc171092a105c2cd84f112c6256c15c894709e625c22cdc41702e2125427882150432258c4ad80cd0572251c4b887af0d1a166c1df910b21020a349c4459b928e30e448a4417882e12540b8859b0d4e0f5c07282c88b3715f406689710f66251c1cc93af0d0a257a20bc49502e2105c10d82170432166c34c8957056a0784ac0459b82e225c22bec4f112c5105e0fd84f1043615f49d284171402004c52285a3184e24d22bec3950716255a279d389078f085410c828f0522416218ac5ad132905c60b8831506f71af416c4315892a05c415d84f1062a2414263868512010d5e1e08c1286a356041e14315892a13c40b884df09aa1a1451741718be605c42be42d98532085410b90cd042a085c8b64299842a085c31c90cd04b2097c8254171853205c4100c20725b105c60b882d904020c5414c4201892a13c42738200862b12542788215042e3b84038831511d6264406687af03f603bc3f288bf23f50c5610d8215077e0ef43b88315043e419c85382f320ed0c5624a84f1124223cc4ea809f27110b6624a829902e213c410d8217121e29244cf84d505b24bfc4fa83bd076627742798a0e85b3267c1c58a0f062a0e7416c4315933e0854840821f05b3483c4ee429982e20b22100c4d3120905c60b88013092a035c16787930f160adc2788215035216cc10085c307861ddc37082991436289c4c489d1043e134c8404299892a0adc2e180d7059e1e6410d821705320b641b2835f06a2272216cc495056e170c06b82cf0d16192416c4299842a267c4a089dd103a087c1b2884d10964214419881b062a065414c42018b66125406b82cf0f3e0f5410042d98d5623046c74201817208040bc88a7020105c624a80d7059e1e4c3cf868b056e13c41ea82d901720804080820b02e227e450d8a271312288c3d784d30d5e22dc41f81a90b6e27441ce91f5114e0d5c4f24171892a035c1678793056e0b6410580b9003e13c42f2801102e2167490d861c8417086c10c92b282e3125406b82cf0d16178c2cd87b1078e11f4278820b03fa17ac40e94d111c229145008851109218ec32081710e9a211c41f88ab270e498c1bd86c7010a19a49df459b892a13c41ca838b0b3617ae0fe8c5c8bc7125415b85e3072a0e2c1c645e3892a13c452484cd27490b6624a80d7059e1a2c2e185e30bb617ac0fa82d914c2207442887f7035227749ce8a5685b307d424a80d7059e1a2ca68864726da21443fb868b03ea534431c933d092a13c497984d30ab6291452682d90dee28fca7189d48bd7125427889351282134c9d245e3892a13c450d8a27125a288c26985a303ee554a2edc5db127e167c49c45db8b4616b452945c3872a0e2c2d48989125a0e844fc45a98b5224641cd89848b530e641d389288b4b07e4a9943578436085c10c81df03c20d5a2cdc991073228021c6c99f144e0e64507438b843608641c5838d03c21e4c16745958022179490d457d8bca1a22288c5e50be61a2227ac5e50be6306a278c0e30d460b3a24ac4f1058214444da84f509e226c424a93a50b5626f224ac0090a2226d44bc84f1136217dc2f285f30bda1ecc26f84c711de26e418c854d27b2247400980a50929144634285108acb085c2b28f7f04aa3e822b2c21704320a3485e8255221d144627882c08a1b07f46c944ff89be3e7227dd55f1f3913d64bc84f113620e641d189af096a269a278c21b042e13c497f89aa89e313ec27884f5135d0eee10d8215026e0eec19544f3859a13ca27dd20f134d13d616689791296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3ce8717028e22cc0b181a3253116162f285ed0cb2067416c457d821a15f435e85648afb04342f285ed0cae15963b88746880b08542f282170bda101412d4523821a0edc4f1451382e20a6c08686bd2af90ca610a82170432144a135c1710436085410b8219046e410c829903f2082411c824904d06b609ac13485ff0c3e0ca2289d03f04b24172280c33b1ade09646a644ff842a085c6a78ca704b2049a27ac217043213d412f8500833b085410b80fb043213fc82784370886113c0ce850184a23e0c14690be833b08542f285ed213a42549ef819d289d13fe10a84f520fa113c83c44f5842e0864279828d2176095488344f39efa09547cc42d183c60b4220ac1f7082900962918024831f14540c744ef8bd21402263c1fd24dd12563009478862b0c5476e44938ac213ba23bc7b32a2d0dfe08d837e878f180c2c2438d8c0256621c5c1432b1d0dee3de95b481bf002414d817101bd001e0188006867f4ad4732431584ba42aa14fc1f529c50a563d694c4833b126c18c4151821a0e540b883bf033a0a542a6831504d226244c881fd103a1ecc34880d110a20a7c4528237130205442e584c709fd054610d821702a226642fb85e50be617b42b185f4862b0a542a6821b184e04341df839502e2085c4fc8a0103fa1a44068829f046e278c0a88a09062a548c2b180a714250c5610d8c270a9a1a141e34295821a0efc2f8419d821a0efc0b8829b057e04341df839502e215340ce89890fe226420cec10d077e15341e0819d043e153408683bf072a05c418a8a1b1b6a0a544104315821a0e549b3419d821a0e540b889d10fe22752086c171062a043419f838b04d21e0c1bd838d02e204341c5826904320c54885895f098e239c19f819d0a9a258a1c6c171021a0e2c1348219062a442c26f837b12bd0e2e4a3833f033a0e2c2a688eb06f6263426f83150bc50e2e0ce85f306f6007c23b8c71021a05c44c6899110de266a1bdc685067f166c0868315033a05c410d821704321ee419f837b04d242f487e8237059a0e2a1bdc33f021a0c540b8821b042e251c11b90c3059a483c4bd433f864a043418a8171042a179410b85ed043226044a98269217a1de482b410d867e043422f433f84360864854819d067e255c3db8985062a4d941928494867f17c4086c10d0d0a0cfa086c19d067e02e410d821921520c542f285ed12ae166c086865513090cfe288821b043242a44fe8315033a007c2f9854d057a11dc1e389f918e2282c2d093a4862b06741018315067e086c10c90a90d0a13841c6431586f608640ce833f062a086c85485110a9a0af49738399078f280426389fc86f70dec4c6833f0d0a53921bdc19d067e0c5426e84c7133e15344c8433f833a0c541bd85b7111e02e41e3833f02f2266c3d781710d1e1abc45f88470436086485489850e9a06742db801122b6265422c859f270d0f1e18a819d06f602e41e3437b89ea0cfe18a819d04360864854801f0be60dec05c84f30a22153415e849308ee31c419f81fd13f1124e279819d062a0dec05c809d043608648548171003e17cc2a682bd08ee31c419f8a0113fa282c0688493140913ce0ce831506f602e410d8219215205c400f85f3130a267c4c6854d08ee264463884f2867f05c41cc8a1714360cfc511437b86f6251c1e3c21504320f1c9ab8f8889e70cfc4cd437b86f6086c10c90a909e613fc10a821704321af4ab444f382e208644cf8a0f04d20f1c7c4437b8bca17cc23e837b0d110dde06c9222862b05c42f5819d08be1edc1bb8315128e0e741c5d365129d0c560ce845f0f6e0ddc0b88215042e0864024838b046e0c540b882370bee086c10a85e5042e4d944bd82cd20820c3c37d90c48717170c1ce9365064a27221bbc45f043608648548171042a085c192898512ae278c11b83158faa1a147f9429f903a4a3c152419d853e067410d821921520e2c2d4920f1311067614f891904360864854898509e605c400f82170aca15f486183770c820af4104899f0d1e0c5486d819d104a0a9406485131df2266c19d85f70046085c4ca850921b213ac45989988a2717942f985b30d11067642387f7114a1ebc0fb821b043242a44c2816d042e4bdc86d819d0b8e26342d989951336144c5e04641923205c410b8011131220744288849108e4a346f9899101b2166c18c845921ae18ec4cd92092a7226347bf85af091a436c44190d48c77168c93d4565853e117c2b2857d82e20c942be89808acb004400f80bd11d6246410b8f7f014213fe342898c88bf56840b8429f89e6086c10c90a902e2007c10b801104d224a431d845f051a159405e88fb1efe032c14f84ff141e1ebc2738c3889ff086c10c90a90d0a13fc4fe456584360864854864112ae1a1435e95390ac9190610d8219215224a410d8219215217942f686410d3a27e44ab86558caa159234ec17105360f5c160464182e2086c10c90a9141e1a3c07d864113f2138499e46418436086485482150bca085c2f689570caa3b7a22fc63b04360864854817104d2007c008845f013a02f49a7881d13f20af4086445f8436085410c90a912523dc405289fd0d0a043610d82192152283c10b8215208a05c44ab823713c6043422f8a128c77086c10c90a902e209a449483a70716483c4fc45c3864a2602279c63b128e170c10d82192152) (ReplayFast.packedGroup 6 0x4023fcc3230ff11fde01487f706ae1674014881f093633ca1a2c52d1c490b2e39e802884db09b40e085bb0b3e0f045de834505960efc5f043458b7a16ec60042cb84da15742cf81c1072a0d5c2dd85bf17ea0b2ca1784d30d0a301a165c5bb06ca2d02136c5bb17f607041ca83bf17be16f45fc83c117761ecc1dc8bd50e9a07f41a28bcb03d61e6c1a982cb04d90f762df83c4838316740ee81e5038235941ab81c3013a223c2df84a30d0a12a47fd83dc900316ec2df8d71190d0f762dd85bf1c8a388472c85730a2a321c64a938915650d163818359059a0d141ee47f9a78a183c93947f78ae633ea242cd5f0ae6359a1abc59d03ca1fdc1ab85bb090a205c3fb859d0ff2206c6fa88211a762002410c5bd0b7635946ec94711909206e3fb859d10351fe63fc859f17da087c5c447f98ff22fa240fc1dd03ca06fc69881210051206e0ee81e51ba6368c0df4817987a167c61d48018b76359c6ab8ca91abd1fe610f8b86893b12746a08d0f05fa346224ec49d1bb60bec6ba47f7890a16ec3eac7d50b5a320a3eacb190b3e2c523d3c5ef0bc21a22242cd3b0f4e12042428e211a761e9c24484811ba633da3d3c7a71c36122c72247a79c8a123c6e98cf28f3f002c44d47818d861b147128dd91b8d1d7e2b492fa8ebb1c2c05387490c564dfc940816523fe47e22f8c5090da21d3c3bb45019a8a140229fc7d5217a3dfc146904483af1c0c29f41d583aa53ac1a9878703ad13c635f95a688bf16ec0d487b50ea61e94151c67f0d0e16a2150c26f014e489a0cec30b19b1048e0c1875f1a520e3c0c8925b054100660098018803f0a8c3c093ac803300640ce894e8033117c00f80130f6e1e7c3ae835d12ea1af400c85e50bda00449b0921b276e10ac6d5401f803e004c22f879f02e21edc2f88123128e13c43d3401f803e004405e80130f3e086c10a88e7128e245404f87f19ede3e6c17e8f8e8fa30c4c7f847cd8e121d123d3c21b042a086487d905505fa44223cfc77102191e0e0098966852f004c4a340d181a20a5a3bdc1e303b654ea3bcc06b1e751d5e050927c8d8f060c3af94070a0e0e3a355c5e3037d1a760ff92f103791a6e11a92e10c5611d2349c0e1004d1a461d393a48cab07fc0ef81bd0c9f02bc05a82788c83316425f865089fb042427e463b8026256a30fc5ed0c5618a40378026852b1eb414a83610e0251322fcc08b29e117de3cc878b0e8517d6180822287f304c41fc45f3816204022cbc62d2a25002600485968aa300242a84111801204422f5c0090ead05f6004817c8477002411d45e380124f6a2e3c0091b49170e00492768b530024abf45a1801253f22cdc00927291636004958a8b0b0024327457d8012551a291c0092a91026e004809a82670024099451380121a6a285c009119513fe004903889eb0024a014173801205ca25ac0092809127e004938488db0024933441780124b12202c00926490f660048692877700248744329801222f216cc0092535071e00481c6818f002406341498012052213cc0092421052e004814a804f0024013426b801217e20a8c49f1a6d004e0a88013033b04340b8829b2b5505460098279004605441af8f23131105460a8920f00250546011819d002612d44c28279067604341ca81710536179410b85ed058226240a889190f6e06a40fa83d9109a21444248837108e4a349fd8df3133226442de831904d64d6c3a9898d0f4a1c244d186590c961364877426b88b2266c3a6863a802709e4011810d072a05c414d897b06b60b64160898902a20f0c48c801303ea266c1ec826b10a10b6613c802312f60d6c0ce810d0436085c86082cd0766261214fcf331db10a6680582551f9509e601185c284d71fdc14f8994833b008c0b882370b85008e135802302e20a6c10a82170bda09e411b82d920860d8c1af851304b6414c14c920f058228ac0ce84390ada360482442d984d6008c10a821705b203ec289825a85b3008c28984f484f3086c10b92ff0046085410c827905b24154289832885b30b640b842798436085c97f802302e209e416cc2690a4509e60118217043209e485d825f0a2642fa13cc023043209541288513220d09ae01181710536043410a801f0432004415f83af07760c9405e826b046e23dc4f1892504d2027c7b582511f0909ae00f8011004605c414d82bf077602f408683af042a085c10c851309ea40fc7b48269082d008e0b8829b00460b0c35e80110032085c10a807b04b5008e0b8829b0bca17b4102840501f603dc13c815d02ae09ac1608657079e13d427f82d9004607c2135c4050bda09e4135856d1b0203ec086821b042a054415e86bd243e0f0c27a82d925ea004c3b887750bb634e2135c40504f2055c0ae80f701f6081410d821725fe04342fb82150bca17b432c84f50a0213fc16c81f10046054415e86b707861d2c34287750e2e513c2a28549212609ac4f6402382e20a6c0868023042a179400f85f300220b0434483bf07661dd40c2915b093611b42c69093147d09e620280f701f608140b8829b021a17dc10d8023042a17942f982170bda15f432c877109ea161416086890eea166c28084ff07ca0efc3b387a50d4a16840b181df028e09e46c0850b097a126c2ed826b216a43e4857906b11623f622d0c0112531166e08685f70436085c97f85ed0022)) (q (ReplayFast.packedGroup 6 0x12746ba83051aa606e41df811305d60f7224ec50d09650f760f581dd09390efe1df83dd1bb510663b984188a1b07043b7805488f7070402a847b08321dcc282c5051aea0c2c6874505860e0c246a0447b838201543cd81eb046a0d5423d84b31aea0c143ba8d528967070402a83090602384a24ec13b007e059a242c1c10eea015223dc1c100aa489c3b98e891a960bb46a9446190ca220465f441b820e074a20cc4190836346c1808d1e88370c1c1868dde8833353c68783031aa50f761848d4a877f0bcc1778d74871f0d14661843b1cb90de63158656868b10fc21b8cbc8597175c65182a1886a355a119c2331c4210d465e421388a610e41098cc2846710bc21d8cb283a732ec91f41c183a6070423a812704660b2c6f181c1024e39cc0e081270596378c44b8c96846709641504213912e38ea0e0c1c1054106de0db86072742525a0e0c21303a607ac0ee8cb50b7608cc0e0878d03ba074c3b883e72ada0d1411a879b03d60d541098357195a094c97792971a9d0d5e1b5946e842716fca088345046a1e6c0f58355059608cc0e981c10f1a07742dd877107ce55b41ab836506d60d7c10986f718c10d5e6f18deb085e37921a2c1d3046616ec0e085db06ae1e8c3ca878d03ba0d1437b82130ee219fc1f380092ada1a6c1b28d7e868b56bc1ab433d903e058a150c233038216ec15042cb84da074a150cac30b462e5a136d4330c2e07ac0ee833d243508ce0e98d7306ae07bc0ee85bf0c221a14119826d1c4a12a472c8407068909b60e987711ae608cc7038611038216743ca878d03ba079429785211a6639b41f3826d054230a41c78f5f04de0b2c67d42a18b76167c2d68b0d15b60e64581426d83a61dc46b982330a5e34cc1ab92971ace381c33f81c10f2a07942dd801d02260e3c1438db10b3e16b41458ada8467146428a823306ae1a140e082a103a609b42548379005201f49d88d2f1a5612c4693437983de07742df8cf728660d160808ffa84db14541ab868503820a842dd8e2109a62cb2119c1d30ee207043ca81e50b7e395c1e2863d072236a47018d2319d6375c14781992a9e371a0e9c5bd0b7616fc0e9847b0c7a0074282823304da39dc28a8e3284db145c1a2423386ae074c2df83c51cae116434281ef03ba16ec1bc8bfb190e200464a8daf19ee08cc146826d15650de60e083570d0a074c22c8e570b7e0f142d181ef03ba16fc58f8b2915ae134c1198daf19ee29cc146826d8302358a0e9c1c103a609b426682a18542169c2dd85bf0b5a2c82150c5bb0b7e167c590426d84da39646b28e690a62206a136c5171cd1074e0e083570b3a1e543c685bb0b7e1ddc342839504da074c58f8b27165215dc2bc84d30d1a1434ab683b316020f242df8b1f0d1a134c3d785bd164a07ac3cd86af0cba22dc381883f15f230641bc41d38f2a1e342ce81c10eee0e541ab86850b7a16ec2df85a303ee32446438801192a1ebc3468d932ada0ecc63683c902da0a842598c55114a074c29c85ca854316ec2df8c87054222fc43e8c9b20da2acc15b8c24854316ec2df8c870d1a1ebc357426d86ae1a1413685a310023912136c3570d0a07042df8b29163e134c72242338d1a134c3d7935d250621a2109c1c10b7631342d18aee83830d5c2ce81dd03ca16fc15081bf0172205c11981c10ff20f741098c41153613547224213846607041ee8e5504260c2c6f341c18ee20702119c26d0466205c1ab859d03ca077415081bf017202ec2de85bb0b7e106428183bf0bc2310454d92171c8d1066136823308b20d5c2ce81e503ba0a840df80b90b7616fc20c8485190e391c5594419902e16740f281dd054237b21dfc5bd0b76140c9b788208467084c2ce81e503ba0a840df81c10a321fe46b982331acd09b620d881706ae16740f281dd054206fc05c826d0b76167c1df8a9d043e2a0a1dfc59f102e09b42dd85bf077e311410f8b90877f16740f281dd054206fc04e81c1072a033426a84190b3e205c13681c10b76118410f8b7f077e0702230c3bf186d106e1ab859d03ca077415081bf017202740e0841b0426205c1ab859d03ca077415081bf0172027413681c10b7e11841df8c35043e2df2230c3950f6611846208dbb153511861ca830705f64cec42888490fca20fc931846127ce0ee45534461877231aa20dc3950b7616fc6438ab3019a13541df8c7508331ecca0942138542084c699841b06ae16740f281dd037e02e42dd85bf07ba34ac2b98c871566135469743dd854216740f281dd07ba06fa109c41b102e0d5c2ce81e503ba0a840df80bb0b7a16ec2df8dd928e2140c6838d191a821b042f785e11a4e084c741921707da34ac24e8d0f1896313462086050832118492f441b86ae16740f281dd054206fc05d85bd0b76106c69994711035106e20d85170a2a3504a428d22903f1cf498047f98b3a07940ee82a1037e0d5c40d85310a5e1fe240dcd410a2e14b46998c7d1a45205e1e081c08ff312a471947f78d821b0c36292e31b9d0a8609b81c10ff235940da8121102e00a4150881f0fee184c40d481f8b3a207a40dc5bb0b7e321c0f781dd080e33dc08084d515650a866b28121005233ec66b81270b76167c28b85151a1633ac23a8617046a095467282a116b60bbc6704817838206d41df87710d7a196c35e81ef0f1a07743cd82c9287e) (ReplayFast.packedGroup 6 0x5240a847878f221e1c3a1484fa93a213c76684532129213e22284471db1212e2fd8fd290830424ac1483b83fe22ca419d14506263ff23f3c7e7230d20c62d481ea904f1da420c482182ae057c0a8481f861642220e0c7bb0eaa1a042d4818103821dfe34a85c28a7b34543a386110b5114ee089802681fb03f407a8150839b228444e888d112214ec29e877f039a160240dc2792491205ea228bb3176e0d84076480d951a2a2c1b08a94900300c495887db278d17ee183830b214d08862fd82208ff3181401b8d488fef19c4a5943ab80660eaa3f7c56b01d91fa685091dd05fa44c23f3c31320251f2615082e48f4b13342708c468d731ae4a6e47a38b1e0b422f5c5eb0b311e6e3a9818480a30f44028818088c304240ca803108c21fa409647958dce0c4c17d91388f1b3e041288f948f0305fc0bd80268a9f153c4ef4779812e11e221ec43d297915460bc8550837f07fc03b817302a2034c079849f037d1d7627184ec8ea30e64a92474b896a0402381c1d927311b561e9814502a11b3e69495148d77081406b81508d5f56b49d541d585b60ebc0ea406981be0ad2032c06900ca05420e9c10705fe074a350cc5f0a0d1a6e1c7868d83420542335c7090ada1d1232ec65d0cd640cc296901a8cd7145428b90228cbb40bc81d463d8eaa0ecc3bb46198d2e488c25f94be8c2f02540a845db8e161d0a2ebc0cd0d1a2d922dfc60505f600dca1593a9119220346c345bd8f3218c41bb84288b772db45a680ed06c22d42014c0290ef1165e014859689e300a427843e180520f822d3c0292b0d036e01480da8b4300a4335458b8052162a085c029021515e60148bb48aef00a45d34539805248b2286c029169114160148894896700a4350449d80524b6a242c0292b0911ee0148cc088eb00a46fe446d8052168221fc02929f5106e01486d4883300a436743dd8052547a1dfc02925d10e460149588871f00a494c4159805205621a2c0291a790cf60148e0e85b300a492942cb80521d2a150c029279109fe01493e484db00a4236411980520462119c0290ea107c601492e083df00a446d41eb80520b620eec0292469070601486ba831300a4930410f8052043a0c0c0290f49054601481f0824f00a436a9420820b12fc4f0407d80521de42144055820a0624096404f8c52509a01cc671050606449af40298b7e01f401c804f005250440c081dd024e07bc2df807d0072013c014941103ba060421784431c75013e0278054824f10bc6934055807207740c0807d038216fc42c9411085e33ba027c1dd00fa070402a85bf095603ec5544039830200e40ee807d009e16f42dd85bf085e111422181511a5a38ec093881f1c8614cc91f841b10ba37243f78d59290638e20a8c5bf0b7a01f469681dd030210bc0e080550b7611fc0a88e3483bb077413f818083bb06041198d2f03ba01f440f8e690a66180c01c8deb009e07ac3cd93010e32336472c8dd91b9a0d4c3fb87c926860ce46c6423383ba07be0ae807c83bb39740ee83dd024e11240c041dd8862060603e81c100aa559c03e88971c2e070402a81ef03ba16fc710826d1c3612c411982a1095610e47fd8127030218246ab8de30cae18ac6c2825109c22e4a150c2331c4216fcabc42338382015411986bd10b204843428d12846708cc28681c100aa12ac1c7807d1aa203eca21833484db070466580548467388403e88971c2e09b4206850d1c66378c11993331aae013c2df84e109c6311c54c807716aa09446c282bb26f909b602785bd0b7e310c2668e208467013c3c6879b28b2049a109c5e90bc2195a0f2c561192501f615085bd00fa084c2b7826d0e7a09fc659407d83d607740b3878d0f3601f40f28c7d27ba1d0c9d892ee80fb0a84640807d046632da150c2130a1a0e44150825d005e013c3c685bd0f3615bc38c874325de01f46b293b1059618141138809115a0cf43758419086a4ab219ec7810d8610d471c42a183d607741df833d1946343c1a2812700fa4ec41508d5a868b0cf4651863903820154090802919ae1f9c1a244198466385a1c7c1c100aa16ec6c84345889a355a109c345071e049c1098e5c871f01f41c78e3a868b10641a28127089e32f21a2c07d068a32da20cc455087e114409383dd80fa38da1c8c1eb03ba0e441dfc12102c10e466568d1b072201f49d88de5086a378a1c8c1c100aa049c0148ce50fce11346f1433d83d607740b0804b24e509fe717812683cb16f42df92370bba3812027c04f05d607946ff84851bbe0c3c1888d4f1a364cd441841e5809e0e446df81c100aa07ac3cd81e508ea08d41aa92270832013c1c88dbf0da60bac3cd81eb03ca11d411a835505ca003ca0d41e583ca07ac0ee833c83cb182c02783911b7e1b4c10d82eb038201543d1879503d61e340f2879b0ee6489c6eb827f06a90e46027839105f214346ff4391890a013c6ef42cb999e38cc21a8e42809f0b2c02782eb2461013e16582eb024e20c4185839108ea013c11884331c650e4616588310616049c1758391046238cc925844d199d0e46165883105e20c0c1758235038201541c887731b850e4630c879b03d60d54369943505c909fe137869b04d60e4439e827f0eb90b2e17581c100aa11ec2868505077e044c24e8d75060a354c0dc83dd02ba04ec02682ca87bb143428281c100aa))) (q (q (ReplayFast.packedGroup 6 0x1d84207815d021e17c495d440f82c60cd42ad85430b4e41bc076840f1056192c11b94d91855122e07b80fb01fe1afc35b86bd00460af40868151259620840ac81410902141419587ef20de2db43b0887486671a0435f86b7021a031c20281810dae0cca0c5c40301f61afc35b86bd0576008c086867d0d0216a43a182cb0ec24ecc0c080530072062c04344819f3e12047c5828b1ee91206147829120b510f60be877884ff03dc07d80ff0d7e1adc35e8023021a01dc03c83f502e608ec36a81c302ba05643b780010a0209fca1643c5803a230a13fd3d720de0f443e4827e868f043403b807902e608ec0e1815d02a647dc3a44023857a1a140114341817245dca884127883e487a068c48f0902122c7d24039921e11146d6828d1ac1008e01c87bb0d7a1dc433e86810ece233409393d101f621cc04e8011043605c431d80232a7210b4ac0854d03fa255c0688962824f1dd43b386810cfa00e41028127020205a49458d0d068213c42cc85a91236008c3768962824f1a0433e877100721eec35e87430e161c2440885a9243e05c448d802312a625ac4b184d90ac20d1a01cc685057a049c01c41bb905e1f5201cd37b087a027435e8767007236ac0dd83190d2e1534ac994e92a72021c47841bb8d7a00e43ba87670f6e0aec4848dab087a0f14a2481bb29d216f444d8ff505a2014c2cc89250df20ff43c7443d8d7a1edc3b3867d040a00e435b928b0202060406a83410b7a36aa21bd28100160194216d45d1a19103e5a98b4f16aa2d1c4378b5a864b17e468640398072049e19288e280731a1401c40ab887a049c0559191087246ba093d573086e103a01cc2bd007218ec011891b12a625d404dc36109b24cfa01cc2bb080600e40c8807701ee03ec07f86bf0d6e0af435e87750ece026c478921f118634dc00e8097264622cc475409b8806014c216800102ba021c43a86f90922123472f403981f601e435e82bb057a1adc35f80ff01ee0c6401c809b00ee091c3ba8767024e156c0ae8557098a15ba2abc3d100a6021c28087ed170a133448544c58d0219f447884850c6e09aa093c76701f601e435e82bb0d6e1afc07f80f7063200e403b8127084e0cfc496843d12220a34ab984372221049e04d81271166014c000842d8886112473141278d0219f435f86b703c610b4242855704d500e6a23867111fe23dc2f78923120a056433894b30ee21dd41db8039024e0b1c21e84a1098918de3888636926b43248398255229d24ce12c825f208d13ce2798f6e885b1afc35b81e305a2165c202870d0859238e1e986bf0d6e19f44714875a37a21d44798ce3051a3532496c33f087a02ac488828d222924ae1e8815084ef2db413b406b808e085419181610a4601ac0478318925301141c74927958e2aec1b08abe80d701ac0a3842c924b3c5c4928453088e453a483c2152606241c6a349259e1e111478d4923850a02544594921a91e4dfa48fc4531d9d247621c843b1db115f61428095104106fe0df857c833b00b40ce491b8046257a48bd48919e1244e13c8027021e058a488ccdf086e110c7d146798cf20602487cd6f051a36e2486c249048e17746c4458f83be15642c7850892172dc43a88b7884ef16ec076836b04ed17be14185e70cf20604141850d0bde051c38b490984b614044844905870624141e88597120a0e0403e490983e20922483c20502664c0a482c2830502179ca73484b8cfa1a0406388e08bf7212c2fd83092055240e44b83529203225c9c648ff812a512a47ec095050d1ea608585588ef7182434441bf808a05920ddc0af037606d405a877b0a4609e40df472f8f521cba47dc0b70162148a47cc529207504ce09c8132912718243b6876708e917e602285f88eb31e643c5874483130f440c081890eb103e607980f9007a05cc057889290f721ec28648f782ae20841c0850c91eb452439091a28e8316a43a048f380c623c63db88ed030123be337809a88ff11fc7db424fa64e1d0c385824e870719e41c147c9822e1f2219fc33f295252b484e48ed8b2e10ac3868404905703b460887ab10550e0e1c1828291d7106c96b447188e2488a44dc767113520ae606882b15c123a62a784b902a1239e04f8af08bb71ef42ed4029805210aa472c065048d238e340876711c3225c0c048df83520f0a46dd07f20be0bfc7e548d98052109a468c7b50721233634c829b02e20f543dd85a90301232e0f8824c919306040f8889704992306297865c917b19742998bd88eb31d641354795998e1c4413546e78dce1e5483490b28943384411f8445094122de02393f0916300242fb48ab82324b5a453c5330a6246b2294c5290a5614948da489b8b2e10a244bc7130e1e09aa44ac29b02e20f5413e8381112709e40a8488f8ec60602445c5492641221e14385ef05d1221694888848cef19dc0c0488589be2ac2441c67104d522061c083c290f70e040a848798ece1db40c0454f80d6153a43bcb0f0742319a38fc71f10ee4634391918890ef1c84392918a837b07fc0de47c78f8e45f48c2843322f504b6610812c90eb44048838445220521ce2d4874290db05540ad815090d352c47ca48639f8e3a847d4485fa44621763288daa8e3f45148a1871f22810fa604683e90501216604b88c2817b022c05e4855846a0cec150834b0b4209aa0a4c24d0bc6) (ReplayFast.packedGroup 6 0x8c00082bd02fa2f9421b864b23b6049e15e802309b203fa000c6bd0001039616d917e800305f40118297057610dc00083db024e07d49348e51243e213462c86810cfa20dc0728189912e2372072c681045a0aec90f8c5900d6008c12d818901f603940cc84f2824f05f400083db086e008c2a681f4800305f4000856f098a06a421b87b700d6008c14b82bd04e20f4c42590b9024e2c1c1b581f484e31a140be80010ade131421b82bd004610b421081f51ca2078c90f859d0376150c9194001886e000426281a9040a01ac0118297057a0aec342937b0d0219f4210814505be4d8c480889725a609c4a7692dd064215dc07b850b221a06ec67e442183521a0434284c5086e05f40358023052e0af415d842d090607d490f8421024e031c47844c5886e05f4102806b072a008c14b82bd0a9a04dc1fa9225085a07d2241c395085a49a4728884d0b3a06ec41b86c701ca16b4886443782fa008c1efc5670c6d0f6e1b2836b01d905f635e8023052e05f21a3c753030106263db806b00460a5c15e8697024e1014340874f0e1a06246638b070c9637e20fac4c909d905f63dd86d7086e1d0c900850081ff1a145ed40e595b22b24a708acc81b310e479e40878ebe2cf2035c087004618ec0358023057a021c59b881d0f66549442884d9099a229459c8b3b01b231ec9048ab7193e2d02035c6bd0046021c07b80fb01fe0af459b806b052e0aec1a38b450ad61eb4072836706c22cc459983f507a6051455b850b03ea2d041ef8851114a1b2a072c07900ee03946ee913f1f26450c8a083db10421114321815d02ae0c64428816b02e605f489e8ffd166a14344238ab7168243cc0ca90ff0e9a160c8388483259d0d1e07b80fb01fe008c15e8087166e01ac3dd8347156e13142ad93111679021e35e8205010e13d40358023057a15f4284842d1cea4892284c06b010e15f48798f0d2286113489e40878d7a01e427a806b00460af415d8695085a051404387c721e62484284469580d60aec89f9143088a44f4879850926fe177420344f58d7a13d22fcc73d066913d62fc806b09ea15f22fcc023052e3544280c501031515f62be85f9210e097479345f984be098c765457da28641c41308f0c8a131424838904504b2421a284c57d04be094486e44f5a1e63c7a1edc7ad07b5132634294b686470464284417b82f613d214ad18122f610c48b9406b852a008c1918b450ad601ac59882970992238c59944c980460af459b83670f5a0f6c42688cf09921b8c59e4323804601ac14a8b31057a2cdc40e8849251a0c8c0538b330bf21af4262463b8ace2cf22fccb3706b2207442688370ab615b488b8b3d167e16b461f8ab707722cd2262c2971a2a10de3ce818a8647008c15d84c5165d0a5635e806b052a1a142fc825b0a020814011829705760c8c21b8145244a17742f385e90d2a1c4c48182cb10ad17e6102822b10d645dc9da42958c761a14035924b01f617e415e82bb0046205ca0a84f3219a0a542018934852b12342218baf17b62fc45e384450529026e19d809b04ae094465045f98d7a01ac9a5850100460a5c0c545578ec21e1a262c23518b237cc90f8b3a887b1b5404b84f4885b3ba45f2835f179d0c661e8855680d71af4035409b867632ac1298d4c80d718ec035408798b225f2035c685013601acab290f30ab60af415d8023121a096c18c406b8d0a021c04d855b057a0aec0118319040a0c8c0358daa8647096c280824711ca002c216406b840a0c8c981917724d6177403543199672445c2d783c1156d021e342809b02ba0aeca0a855b0dda0af4011878106321be4043815700f201dc07b80ff00460a5c15e81510aae05cc46f87b70ece131218cc2bb01ee156c15e80230bf252dc18c921f0a921e3c03c807700460a5c0f1823308791e3e4108053088a37e23c0c09b0dda15ba043cd5100a614040438491222d026e342878121e61bb415e82bb0046100c486825b166e2d1459c809b16651e0637687b703521d9c3b88781040a4b4c95b928503d217c4055478180460a5c6a8878111e602aa3c0c501194a2d12376c6bd0dd91de60b0864f22ed1bb601182970daf170c38382888c77008c14b88e2852b08dc14a41f1867607c231bc56b17fd17e62768bc517ca2cdc0e48bac8be3165c01445ef98ca0e8458545bda33e4afc7d5402380463544996917725aa003400589068b7720c498340238d0a008a2ccc4411da515f686382552285155e3c088208a7f04340e181c5007e178a230c51908c1122e8a0907905223e5a1fcc3f927d1103e1d08aea80730e641d38afe80474dec01c86bd0576008c20793d10665103e102867d00721af4011810126560cce78f884f05163bb2192c32510d909fe1cc83a715d1062e340867d0d7e1af42d488730ec213c201cc6bf0d6e1af415d8023021a03fc07b84030cfa1a0401c83d30daa225c48082cb09e2237467f876118b20cd40ae80aa8073100c07d86bd0046062ca2380530072339c66e828b19a9062e33e840300ee03dc07f86bd0576062c372857d1246109c055418b857650540c5840301f61af401182bd0a7e09fc8de833f04a202ac2dd815d0d6e1af419986370add09fe011810d00f219f403b827f0806062c245843d063205f40ef82bb282a03ec29f80f701fe1afc35b86bd0b7a23cc69682cb0aee)) (q (ReplayFast.packedGroup 6 0x826a34864f29860e2c9f6820503b605940c5826d0d7a0c5418e82088c9f1af4a3483db83b60f6c1644345836a043432741db83b607a40b34257968a2ccc1ae8b308317076499b409b84ae1d7c0b2834501361d1c2e992bd252e096c0c582c907161ed431b418b8026062a04dc2570ebe059402586090d7a026c32b86f30ced0d1612b875f02ca4adc10392650f7a1be43a392bd252e0d1412d46f98ebe095c1edc049063b1af48b386f8862b1d6430594dc84af059423483db057e095c15780130ebe0c540a2824525a60b2435f884a862b51a41ed8257241602aa12bd46902ca095c12d83151a8e0c7497f87410ace0d5a1edc75f256e081c932816707b6239483282af0c6613d643c92d887b751a40b2825b241e351a043c3db010e2eda0dfc4f5037d20ce35e82c8905f0da41ad8bce90571ed4411c6370ddd046608c8150902f0b64135435598be109490c863106a9161e64e94c905690a0e05280a314d1095e2c3825705063b92140c6a30501204e55491ca873754041cd8f59088a3cb21cdc453088e46ba12bc25904ae3d62141c26304ae43d2140c0e3056907561538813057e0754141839b0501204e1538c508e2f06042cb871680cb00540c280648fdb0ebc15b943684131bbc3de820907ce340c16146ef857e0b2406b82b48dd31a84a2945d18dde174437447e7a3f64a0c64d47d5822652aa130d1611e26098483b47c984060b223d4c2ef061244e23cac08d0f1f0aaca7c45a7a2c60bf483b42cd8b4e08dc16690c08f031384646475f879e0b0204dc09b01cb182c39c873329ba03923a0c74108aa112c83e90f3229d1d067648f1b21e6112478747138d1e549a373c7bd0dcd1be630486570ddb189c43c46e78f760b22372c83320e11b2e3df8c568d8f045c173420984121ef41f346bb89021b9455490a11f760a448c043d589ce2a1a160c3d5057f0b0415f469599ea34120d9c70b03651016202842083d74b1c25f41b3882e07aa0bbc1771d0102a605481b28cbb0654400426591a6204c1324489a24a0bec80940a99fce02a432e430f861e547211fc7e7210106ce7ea908e81a3034411f81b3091119767f18fe684ab477c8768255214502a605495768bf33f9481482551fa507ae34a81ea8583000416043bb822e0eea16fc7fb097d06ce2489562835706cc0d58150822f045c16f43b1960a21dcaa641e583ca197429883b08247048c37345298a5217e2359d00b20fa0bec8904695848a0b4a08cc7a3023119de3da82d88237046c08b892b05c519ce076864b2969195632a84788cc71ed43a145f3a3e64f8a290d46b0be614821a3c7b9068d195633986768c8713845cc44899f4e12248ca463da5222ab426a8c7e8c77137c26e8a8489a7427c27384d315310be617c830f20cd18de1c888ca8bf707ac43c810c8a53192c2948c788bf314a45c045f3a8d637bc29791f08bbf1ed4439457d8afa1dea2dec7b50eed166e1e988e08b07460c7de8193204d074e29981d28afb179c2ef86568a2b14548f340fd8f6a03f22a6ca810cc6139c54045138a26130229acb8b09ce29fa294c6490c8a2e0a290d1b70a6246ca28fcb1b0c8e2c72284c6110ed2168434443ed835221e2028c7bb00a1067628f819c81e3157c078405787da015a11dc10d047511b60ff846c84ff534c1d1827e8a0314ac45340558062015227ac0d30be5074626781d0899b0514a8844c98f7218f2262c7ab0ebd12d6340867d0002006413541f1846a07c2241c51f19b111fe1cf86b2886f0c34187900c880b14842024421884214a429a4421a35a46c4298901c86af0d5c62d836318ed101629388f882df138c0b743f98bf6503a1fad18722e614cc809437f86620dfc19a41bd821a127c0de434f9206085c1a7423f81a247347de8487233d0346068823e8763146446091aa8737179c00a9280872f53342cd434397362da45be432180121d1216fc11b02a10b6e08684b4857b1eec3a142bb96220d8c57a427196de2d841b08b7681ff03fc95d41e597b222f4985865c8297159c2b581e480df052c2a1806e82330464085423f8b7a4afc23f422d9e9a467c22691de83eb1a043db8405018e331a0bec7950301049e139820500ca1aec94041239c2a10c411f40ff8f221e5207ec5a90e8203963b08180810f0da41ed8be480d717e40b1402380ca4a02000c02305760af4035839500022cdc04380fd156e0e6c1d28b35166219f407240fd87a60e5414b822d01fa2cc40bb94de810f0004011806b057a2cdc599829701fe2adc1cd8b3507a2062c5a283610f6649a442888a5010d03fe000802300d60af459b8b3305762cbc1ca854d167603fc598839706b22cd493492cd0246214459c83b1168103fe14b813707ea195496f400184e2008c15e8001086e05f45f28127176e0da407f8ad10c9607d45ef40ff87a60aec01182bd175a01ac1ca82970a9a03f45ee817902ee2f845e8886f01fd09c601182bb057a01ac000843702fa2f943d58127176e0da45d68395178a08dc1388823114237cc5ee854d15a20e7c64f8bd102462f82138c701106e233c1a182f90e5507d63d586e325fa1d7a07ec205028a1b5419e80fd01ee0fe2093c6bd0046000415e81a90f6e05f45f282bb175a07d409381c9178a0f4c0a2856f0e2a491462f818105ba31643a987a8845b05141fa951083eb) (q (ReplayFast.packedGroup 6 0x10dc83f83111f950c3e3c4830e8b0f5464a8d87230e4a47822b2c39b07f1158e18383010612405a2aac8f523410b8608b82e083db07b43d092228a8f488c25e869f0855143e030812e8063143c01880371ee5143e7e980331ec9006e287801a8233151c2a28118891713842718a9e88e3009c24584708a6b1b1417e82228a3718b46c04223a8be088a277ccb911b10be617c84ef088a111c7ae4515a03240a42268eba81cf039c967450f832e06647b244898ec21da423a42f589120c3417a8ff68a071eac39544f98a86141a225d42f18690e6e442863c835f0e6c0d7844b08921154795444b835e46842258f4e89df3cc422991b6899b0bdc7e944b58c120de224bc63b0a69120624081808917037434942f9a3c2468c2268f50847f08fc42b82f8833f1e2c0cf4485822e141222ec78908b9113eaa58d36878b140c96b83c529490be617c9504888718248f941af88a2110c2278f2e834b06bc0d28150890307c4352442d8c4e15da20ec41d088a111c7a2441da39e113479f441ba342475c28d91e08497482c125859a870f0b6496842c182a20e1c363402588364b72010c0250042107429682c0883b008428a91b087bb051c2aa838b8f120e2a012ccfd004a46d428791e887b7191c35643af9a6a2dea1c5c7910f3205f21b1d5151a5248ea08ec11d2ac10d5e4388496818b444c8949195018a466a01ac0351ee50be617c9506861f1e443cc879d02f9046e08d82e485a74f8c90582808583145c8d242498d9e514a11fc23f061e429c1888fd2810f021c1c54247893e4b7a0f4c24903e21d540f4423d8bba179c2f48857120107a611a833b0492091c47281f1002a005c3cd40538002006402987bb0d7a08f42e186810cfa0b4c43987710396012416041c1a15a46a4818851b2041062633e81c082cf0ebc024405380a6000400c820302ce1a0433e818904ee12d20b3c7b700a6000400c83c12a22133409b92ed0d3a07a40a080b30ede1d9419781672a6e1adc28242bb8a9636aa141c2bb124d019e1ab834280a7014c3ba86850d021d9c00080190cfa06243db86bd1b561adc3af817d0e2e23c41ee841b002a019cad995b92a7e48ca029c28300020064340867d031210b420e86bd1e3e1adc029856f02960e6a029cdab124a19f434286810f6e000400c836300a61d4c3aa80c70916107c69b80d086c736ac3428001003252bc2408aa9083e07d2141c6b70d7a3c7c492876500020064340867d03121a1421687b7083a0a0c029856f0135014e00c817d07a2014c1ed848b07fa028c1b142838eca19f434087b700020064141848102fa15ba240c69500a510b620e86bd00020c549078485096a120412b842d0d0a053c27194ae896b1af449243db960e20341ed8361074e29b2245c4f9007300e46318b08890b4bfc46e870f0faa08e2240d20f2696096a22dc4e314fd0aee15d836b06be2bea216ca8714fa0d7453d441d80024fca1edcaa5074229ba1ddc14709090e2e59b8b4506ce2cc21b1cbcb17fe0d845ef40918122185a12bc257017720bc0768363176502ce05d80b304f10d560aa843f18590d3e39085fd03390a0e43182831d4a112474b4283889611547d641db83b6107422d426f8a8a162a11ec00100321dfa0b3c8b702ce4fc20a7c2831582027c53f40e1829e0384a85420998d219e461941dba29e08f478741cb904e1d842cb84b4837f3c741898eb083170cb4a39833482cf011419a4139885a5542093c649181103fe1b781cb044d03f607e80a5014629ca07ecb15013e2aaa011c1f1004503c632883548137082404d856501e20e2c000820901361d1c30892bd0ba6193c0ed810d01fa1ed4338882281e3082404d87470c22174c32781db003203f433e82c88137193c104809b01fe2cdc5a280f100024b4c5a18145028e2ccc59f83610ac619148b440f1813603fc53c8127013603fc5a2864f166e076c0c58165256e20ec09b8b3f167a03c4598412781fe026c5a2864f166e059409092b7156e2cf42b485ad098a524444f88a916621fcc429930d166a49a41b094a7166503fe093864f057e076c07f92d30ece1db404d8147173e08141048165256e0a6c0b881bf1b460f6a093c64f057e026c07f92d3028e2e7c0a08145040a0e2c32781db031605940b381270bc21854921827702720cb498f83ba824f03fc00081db03164adc13785870d12179c093426f821a06fe102818b020208140df4167813603fc9698147173e081410481db256e1da43b085f11e6d03fe32782c901fe1db43b3820903b6026c0b2867d0d021a146d180190d6e05f427740ff8032193c0ed818b0136059495b80ff23fe07fc41d8135026e059c5cf92d504f209dc16486b727ee457c245959b155103fe32782c90b72051400c81db0136059433e86810d0a225c1a780c311ba29d413780ff173e120415386ba8b73193c1648677003208240ed809b02ca1a146d180ff09df2e7c1cd40ff8d0a1edc340867d01fe1e4c34b83d90eee13bc2dc40ff82fa03fc3a7875325d519de327820903b6026c0b282c90c221d843b480190cfa1a146d186b7083205f45cf87172245169e2d3911c8c9f080c10082090aca05941009287040e08240ed818b01364adc3dc8767241e2e7c1c7804d07b717c4891431d912a0f0a18ac2070f7e0f9a104c2090d7a51a40c5925507b5) (ReplayFast.packedGroup 6 0x4b62047c0010cb608140478643193202dc2f485e10e1a1e9c0638f2325b21dd417084ad023a1b7a05bc37f023638442708c4e811f0fe4907865b0ce6095a033c0650ebe03dc32a815d02ae01e403b855b00020afc14d81710632142c0a1816102661b84033808f18e64c4c591408f8ade196c04790cd0bf2557413b852f220a0952047c65b0ab602dc8de8543011d02de5b5828304e24c4c1e48b6316fe2dec5c187010e9a1002047d003229214748ae40678cb6019c04780b7191e31cc5918c9916cd04ce03282bf00f201dc07b829b02e20c640b0875f104215bc0ae8001026617a438693df27ba1b74198817b0d6505860f582d2826703dc1028001026502de86680b68287019403c807701ee0afc14d817106321d7c410815d040a0004a19921b0bc204ce1bf817b02361aca07ac2050a160c8a070c37f19b6112a05bcb7d0ea22dca058c8072489023e5c78b9b15862e640fb84b680df072459e406586a2019463480f5040a023c0aa826d125201bc0ea8f4a80df0d44032806f056e4f42037c20506a2019463480f5011e21b4087808d008a0e7c0588c5f070a15b40c2826d01c2150c0b58929064a02742ad800100de02dc4928f1f02664a5c0a182830272019c1d385290835050e6478c7316460d841d38bc9099e2f32099c92504b60a0c09c834316d654bc2d68aa109c20eba05bd0f3116a0cb2058c35101ea08140328c69011e043c0468045073e24a443683250ade029c1c280b10fda0122058c08d0f1e02c46348133265a0cb2058cc690e6a1cec05883e0811f0d44032808d0f1e31a410c80f5040a023c0b088fb016e36ac0c287370e7e14e43aa8208816f051c0a1808d1a4a48642a780b7020a0b7c963925d0f6a15ba05bc08d1d1627842f3842881630e24104408f8a920d42032c35101ea081400080650c12023c02281550ebe043c21f861f0cad023e0328351000215f41028001016202dc47d8c0f0bda195a032c351265a1d7c1a880f506760c942558065011e1c3c3c385bc811f01941a8833b008a55646e980f50002080415f84bf011e096c157885e811f0ccc37c40658ebe0d4407a833b040a055421f8045021e0c940478327046a17dc907875f00020afc37782cf00ca009a11ac08f06761d7c1a880f5064a15bc11a81a88677023c1a8820502c254f40a3870f08be0cd2047c75f06a2374c07a820512520584a9e81470676023c024433b87420afa11ac2350676085c1f6867f0d0e0e2a1d0c4ef1b550e7e10b806d004d0e761d0839d073e2ada22fc549011e117a2a4d3a31c4e179447d445f81ea0afc14d84ef02e223ec9fc4065842e0edc22f806486a30d44102810101ae05a494580010c1213d415f92d129961bb496c44f58c121cdc39f85a109ea189415f8879009113d635285fa86a345dc981820508d213d41a88daa89eb45dc9818469040a040406b82bf01aa05a49458dab1fea152427a440f881e2eec5659311176d0616000865a8267025410c83811102117c0c2406f812a08641c08881030a04cc2d9806f0b251cae30a8c9c8e531854344470f8c221d7c39d87350ee21d842d0810d0092002415f45918b2211e2240c76d0ece21e4157848083932ec45e581c917fd1be659e8b3b156e2d0c093958c8cab317c053856e86cb0d941ad8bc48353000490781a90ddd18b63af920f10550e1604a8117070a221a15dc2bb1e12111477e42bb88a6111c895408fa606050c0b2870307ca023c47d85ed0575023e6d583cf0a9e48642a585470c5a023c1a386548d67196c13b86f90d66446c13f81268df3196c339840f22851b9634787808d9f03dc41045538a8e02641694127824e1b3a1e1c25121cd049e398812684af45848528fbf22320a3412b417b87860afc0bd829b02e113be69282b5050253fa1a8cd0d251613ba13fc27f081d0c6e3a38351173e30143f7821f07f23844647872506350d463a383510ce61e948ed43518e8e1fa4647911f0f52154a17ac2f521a10c7615f831d06a1164ea0392c7050e1d6c2c946d78d12327447746cf8e622d12266cbeb17e22fbc0e88be685eb42d412890f682ff0bd483384cd210105ee0bf817a86af0d5c44f46a99142228c46788af0d521ca235dc09f152d113e7288bc4878b0f14227469b9ee63f041898f648d2b1d7c0be4693977602a4598439d87520e7455e4393a04e477c85190ed072644ca004c0090b5212ca33cc15d06690af62d482bc8ceb0964852426184c219d47a7825f1da519d6131825d214914f635e853c8127024c28944058ab6101229dc0010d110d1e1e78346856719d4159421b843614ea33bc2191105199e00c800112e116ee8b385ba8c9f1e244764149842e0522037c00b00dd0c960ae83248b1f1e442c7443d840a10f231ec21b10a918ee022869a8c2f043436b43d18f3a23a20c4c3d1031117f610082c888972bbc61a83a7089517c626493b28ba72a3c333439987322c02110c03304410e7e1cf8b3484ff0ea413f839d15f9160e3c781808037006c2c145b9a41e0b2201cc03917a5131e5688add098e29aa2c5c0a11521158e338917f276513ee0508b3885bf0b7c14043a195722cc41d08b4e886f10dc2b184fa881f09fc617840f176d0ace15994be8ac70a441458f88886f3dcc82c828f21010c461888563086e207c7e64437860a0c0c7ee43118dca))))) (q (q (q (ReplayFast.packedGroup 6 0x1302070c4770fc603aa06dc13f079607ec07787e10fbe053444687cf1146075c0b585c509d216742ba923316b50366019822481af086413c8287050a037c2bc40d58ce21862069c6650af613f4433846a81771a8412440b985fe4f2a05bc5b7038902d6007801700f502be15d8f03226a113489440a989c22c6a04ac4e115b901e603c845301b101e68e3843b1eb901de7a891e1088246fa033c4411f5d00a6310824280271d7c009820500ee02d40148137016d00a60098077015e02d40148079021a03e42914029802601dc05780b500520004033881a80f301dc00981a700f203cc4104079802601dc01480af016a0004033852280ef004c03c80290002019c0b98077012a02a40ac95408153004c10281e701a6127c0b1409580260004014806700f205cc3674079800200a40338013040a45dc0808d0d067a034c1234029805203ec014807900ee004c102809502a604c4054853f034603dc0ac4095805201e403b8013040a08ec1e0802900ee081400980790002025420390f32866100c2f085e502e61aac24c80f710421b54459854702360c6a04ac02900ee081400980790476025405c87730d5502e60b8829b0163080c15f4095805203dc03b8205002601e411d80950406058c0a28147057e0a6c0b889130aa648640554095805201e403b801302ae20840d581730aa207943c140298026025409b951100520d049fc9176812b004c10280b1005204d40988095017100a600992df02ca00a42f6854a817305a4a24874a8163004c05880b927f102de09880948163004c102810122ee034c06a8703048e04d42f2921b1b5502a60dc82db034902561a2863b24a20b6a014c013040a1de2009c75f040a000401480a901ae02dc03c865b01620e3c37b80a901ae081405b807900ee004c14d81710162244c0ac838f012a00a4000865b0eb21bcc31640b1815200a405b801301ae0a6c0b880010cb6084c05895c1040a22ac99493e100f201dc9b1934312260adc072816303be00749b193e30eb20b1c15a827d05d20cc418e920302461e9414a40a98052081400080b700f24e0432d80a902a60afc02480f710f606a41c740a9805202dc009820502c6051c000807903ce4e0432d80a726520afc024920f2b82084c455865b27c2046c0548759058e1abc0918c4b185630542498c40805302dc03c8e41002602dc07a81530052035c102807700f20a6c0b8891301b612fc05d80aa805300a490782be805302dc03c820501c202dc925807900ee004c102800102c6077c0f38147028a00a407ac013040a058c0a38141016e01e403b8001015603ec2158d2d0a3617742f684710dad00a62018407286617742f085e50052046c48992950635038607b838e81774f7c2ee8d2d27be51242f385e901ea0f7205bc013013502c60a380f507e102a632d87330c161ce4a6e888e812f165c2154065812e1644168401380ca354403280f7002501ae283833080cf17b42f286568027004c033856d00ca01e403b80010ebe0a5c410831901521cf439b95c100d60adc27a91670d5d01ae03280130ebe01ac1f6817a81530814032875f00ce15b40ab8013052e142c24e807900ee0c640ae80a901620adc38787bd00ee08142fb85db049e047424284a10d2502c6032807900ee004c14b83190ebe2084033815d01621c3c035c15d0ab619e4188840e8027019407b80651aa21d7c033855b0002004c0358049016e1cdc10984ff10f102de033806b040a01943af8157056e1ef42b6855b0026142c24e80bb00f201dc18c815d0002390438781c10bee176c3a18485023a1bf47088c15189e2bbc6188c4d0f5e1a3ca81406b840a01943af80670ada055c2ad801300f201dc18c882102ba000415f80b727c21cf439b95c127c6045c109806b062209fc36387a526320fd4070411791be21e205bc55b00ca004c03c8077063202da009c1710026199c48a84e103ee1c4a05dc0650ebe2084033856d02ae01e403b82050632142c24e8117017504762fb84850661045e032807900ce0adc720815d0e1e3c8c3de80490c7201dc00085f70cc6093c67f88112b5a1dd40f282a3037655e41c940bb80ca01e403b83190c7202de05480650ebe2084033815d016254c413f870f0cc620443e340b18f6a1d7c102817b11be1bdc19884cb090902a60998064811f46f4128833e80df3fa4878851d21cd019e032800102ae15bc05880670caa057403c80770ab6081407d80f70ebe023c18c8117056e143403781a9249501be000806502ae15bc0588067024e156c0ae865501f601e403b808f01ee0c6408b82b700de0474102865b026602dc90780a90176150c8de411d956e2d0c59785ad0dc901be03784e117f9045e093865b057e04e40b091611f32402c6398b23191e06340ca81932376113a058c0f7282e085c03b850b0162093490585e90c6603d42ac40b1a82e085c10292450162045c21e864080cf01940478d5100cd023e0b880130cce2454347897503ee4b02033c06501f6019c07b875f104219540ae815700f201dc1028319011e02dc10280010cb601e40a18e41015203d408e827b0f4d050e0008205056e143432d8133241e0e740a1956f0eea14820a1c65b05c21284339413380f23902047c0650ebe055c10280fb056e01e403b80f706321434410856f02ba390404780b78ee2) (ReplayFast.packedGroup 6 0x22b40d34003832a000a13cc6d1283d09de308853d07b20f8213ac543290d09ce14c8fde84e33e9c0c9917284df108428084050a5e47ba070c5151de6145422980e08427084c809426d8026030a12dc75f0c75079e3b881e6837307840dc41418ebe0502093c0e3024d072e3cb81ca84af183448b42558ce24caa127c1ad0ebe1a320d9c3d30365093630485ba84971e743274247842e092a121c26f11d508fe175823e847b181429a41cb8db60b020a7c7b70395024e0a7809509f629e203cc479012611ca03bc07900ed08ee14f823b123a247a11dc599213108e600993f6846b145c75e41edaab64b1c0f68e8081b71a1c23a82d901b5089629c92588447556cab541ed801a456a0f3d447104e1b4c0dec2ab0ac5038676084451d6903762ee8407037a1a7c91180dd097618c41bb81ed0bce17740f380e08427403c222901481c34e0c070868883cf079c34f84bb0c5207b42f685e70bba1afc0e582bc84130f0c84a41bd8d3e12ec2118377244603740f0863103da12fc16184f10d0a49343b381bc840b081485285ff2119081630086072341079e34f922303ce07640f084bb083e0ddc0f683bf007e15bc0b141eb807a03ecad141e986622ee4a2941e3877a1db43b383c1076e0b2446f8539070d04be09781e32045077e15387f6825f07a40ef8703205607a40978205265e07ac00580130c1a3fecad4856d0936151a102c1e903be3b0c8158451206d07aea2b81e983d2559476141e983d240f2097c6bd207a04bc76181e988a640aa097c12f00c64094ab281e8825f00040f1812f2045078e0f1902a83d3408c0ef84332079078e22384451d86077c81e40bd80c23344139820702a2178c05e41df83be004c30486bd0be60b0a0efd3e1204640aca08842f2049075e177814480cf3a740338fbe83a31824867842d0ca50736922863d18bd0726692828128fa13ba099c7890f221e6409941238392315c365878b0245072616482bf0d320ad207bc61101ee1222037c25104be01ba0e0c4bb056612f20c4c01300320ee40248189059106ee49989348373077c0f1887a82d719bc0b541b1862203b20d5cb5716a6004c53d84db285a07ec0d585c5113e21c426d8b31014621fa0d5c5ab16ad06a62ae84eb0b3e073498b41a78d864a4a0c2c7ad06d64dda0bec0cb0f5615ac0398e66815b123c14880330962020405687d70fb6219440584670b9e08a20bdc60b28fd05ce2928197000505a6302802f061209741134145a26e051489d816908a63c2a0b7c5f1058905a60a2913b226e11140b4416b8c26126c3444169aaca44b20a2c14502b31af42214145a25e0514896912f226e4f8421d8f0a828b10bc89b414182b605020a1c70b0cc505060098354827f004c161407b802601ea09cc03d28ca49040d883be812f05f404b413383020f8457981c6825b138c555412789de305a091c0690585047607883ea81b300cc6bc80d882371814184945f044d045e2c58be88203434482882f481f34b5c01040f78f6e182c3b0867d0d6a209c40b404180824e4a07ad25b280e4d3204ac09515ad03ce35380ef80260b2204ac01314d603e42b3811715ba004c53581fb012a24643db8ab701ea03dc5688207241e03041f382b91592032c0798adf04ea228c0a680ef00e208e46a391f9047a4a0477040f38f6e0e443b180f281ef03d455b847709da22741b5889102022b7a07acab7159a03d49078ad106be13b207acacd156e045c56e8acb06b613b4568811b15be03d407b411b840e0f3c55b8acd15960d6c3db809500920ae41d98ac903d20b345674117822e2b7c0098a6b03f6528445188af07b62ada08bc01314d607eca50889d11221a9c0808acd022e2b44a2884c6822f004c53581fb2942227441f889102022b344508837012a01241ca920f07662b2c56791f515b60d1c3848ad9187e0d6c55b4101a632025446887550ea62b5c5678adb2a2a167c982831715b103ce46885c70bb503ae3628107025902560798adf0ad6025456e869715aa000453580f315be1eac08d8e70812b02540798adf0d161e6435888bf114a21f40098a6b0202074464d8ad9081631242ad8dbc812b03ac56a8697012903ce079811681d7134426780ea823701cc55b4117822e2b743d087930f3213c208bc01314d607ec3c5868b0f32246456b8567292a18e43a487430ada163456c82d515a9040656a869715ba1a2c0fd92c081e703cc04a40f989ce2b74079c0f301ef1a1456940f581ea16ac56b40f5956e483c56583690f5603cc0098a6b03f6172407a8add0c8e1aa43718ad681eb1eac07981fb0b92228c0a682b9156e2b24065937481e7137426f80eb95ba000453540e5a0c6160a070c5770959036e3da82a30cfe0c82064c605044502de29981b680eb29ec27181fb169a01c403a8b47019605bc07780db16a205345ac88a304ea528407683f716b901d653d84e300e202dc15c807501c22d4205bca7b09c607ec0388b5d0f5e52847388b5527c62284446886114f6138c5a680710816115c9c786390ce62d64408856d05921ef43a44075813a29ec271807101920ae49c98b51166200fc3d9952500ea028c1ca8ab9016e2d4a064c00114f6138c0fd8b4d01ca03b43d5856b1ce24ff45aa88a30d2e053406480ee81cb000453d84e304162d642b0888916aa1a5c06d80c98192)) (q (ReplayFast.packedGroup 6 0x2c2499f875d0152000453840cd80a200e40be831080a3004c538403980a200e40774051963a012410387bd1582004c53881fb00722c6c3d795210bae2b9458993e301ca1c242b6811080732c740008a7103f600e4560805100920ae41418ae515ee032c11b83f709c62c5c90685610fbe053494688a3054a1df42e54051800201cc538403981d203345898697161200045388b1d1262138c3ae9525007209dc0288ac10e160d7c57b4277961203a40008a7109c654941ca8b1d012a0e8c30b8aec83f3170c33e86810bd209dc2ef40e996122c742b081f9162d03360008a7116122b0406684d50f6601cc73880e90ac208cc58b43178b520ad2188c30f1636191438c801314e22c6c272865b22c10c3e5608369241e2bb20bec4e303f60ae4560817d15c908ce0098a7107ae07e458e836106ce2bdc57684e30ad61c54a7680392a4907e600980190e1215b418b81f90f761d1468a86d10466161217fc36b158107e658d82ff1152214c2b6801314e2082c205830f162624c438487b107ae22e401c87b50eaa07e43e642ff802629c427382fe861f1ec43f342ff88ee0bae2b38b1485c34ca404d416383f61ff2080c6870cfe0402072c4bf0392026407292c707020f420a3c5170fb904460098019028e4a1495d816300c6490408842b1aa4a2f8a121c2eb0add070e19883b50555063e01b818e8367090c170810b0bd615143d1418f862617320bfc307036505d604080d91afa173ca454153811a4e0a0a5c05303e24a02059c7610ed201e40c082bd0c2253243b8810d0ede0bfc00981ff05f616d409f86a30296054c25982b11c3e12a4059822b0da21b4c12d93071ff605fc33990a5234244d48ef91d7031e473a0a5c7610ed201e40c082bd027e1a8c3b8801303fe16d43b786112992071445a81ff038605d430e4079829601e417dc0130b71052e366861105fe1bea03cc6cd0f321dc408686110cfa053c1878771021a19f434280010c221d843b782ff05f615bc188814b00f10c460868c710b6a0f140ec851280f3000403c947119da204a17fc6f50ec21dc408682fd0cfa16a415e42fd80261f2217dcdd31b4607120aac00100320f620a9c29b02e2105a06bc15302aa026a048c1ff0122035a0acc4e302b1021e04382fb014e0d9459b835916650bee5988bb7010e0d7c0538bb284df51dc30492d1018e0aca109c405084209bc109903485bf1e1c16f406f880601ba044c00100320224378867d04ef1d8413b40899ba61a1435e80010f3e1adc3dd87870e8e0b7c04480528533182c14c826a84e70c1c08485192845093e33795a3094614ea0eec77101ee043427f40f781ee1d840ee42358e7a03da0e5c6110ed219fc160826a80bf0a5432c405d80be017412741b5836a05020ddc79103960d4a037c06f037507e62c68180822f07e408b412d87ae44341d38398820322c416240f78ee2043407b40eb8c0a03aa06ec8db01ba04bc17d814481bb0bf43e8408fa55604bc11a8ebe80df004c037408b86224332037cd5100de43342228d5100de43340ae827324820fec04591bd011e150c573812c811f05746a880890412022c6968d8105fe179c06e810108f214bc0ca8bab162901be0ae83fb1aa2022c1888445085e023c0378d2d1b02146c2f3863101ba12e416a80650d7e3ca2037c44507f6150c096806f1fb50bfe6968d810bce03742c484b905a9023e04790ea811711f46a8840303760224104808b091a0c42104c2ff09e506ee49a81bb04110c46188825104be43ba188c67520950bfe17f825104be3e0a045d0cd091a13ca044d24d0112022c16a42ff9eee09647b442258ebe089206dc75f01b509de3af827682671d7c09941e38ebe078a07bc75f01ed07463af81d081231d7c04840978ebe025a072c75f01c90bd63af848082331d7c08c40258ebe00920d2c75f03490bb63af83dc84871d7c12142eb8ebe0eea0a7c75f029d0ba63af871685c31d7c47542df8ebe18da16dc75f0a1107d63af81f485b31d7c43c42d58ebe2082168c75f11250b3e3af88f0859b1d7c46542c78ebe209a162c75f106105263af814880fb1d7c03e42c18ebe165a15ec75f09e10aee3af85a082171d7c08542b58ebe15da159c75f0a710aae3af850485431d7c23d429f8ebe10fa14cc75f08310a5e3af83be852b1d7c16c42878ebe0a82119c75f046507763af81dc821f1d7c08741818ebe06020a8c75f02a10a163af88c8848f32bc123424d80c635ea109c52f042506ce184812e814f1c2c12686630dea4c6436980130032029c33d856d1a4a06cc1418049057d09363af80130032029c385862b050a08cc12642858506012407742838ebe1c2c3b8887922ce050a13fd57900022aa209cc75f027107069f181910381084e296812e8373186c3fa415989c22a4a05ec1591d66559405e821282b302f480a8453202502f6809875f0d7a182408681b91ec649b47e68159002607ac01e91f305860b2460b8ffd0a9a09447f0862b017905660ac827f201d06e60ac900f037209fe2238eb284fb0abc9be41b98d7a182499480131f9a47cc1618ffd27c615342e98251051a087c7f08fef03aa134a0acd3e11d660564808843b2025008e3af82a707060afc1f183e50372008a13dc30105da0c0c7e44185814216bc1ab85c4822f192c0c240fd81fa045c04a41a79012) (q (ReplayFast.packedGroup 6 0x3024048c7b50dee19aa01ac5a7006a519a043c0dd028a0c240a9407382d612fc09f406981ae04c409a81ff00e601a40d1815101be02c2039c0d7026204d4338809080d3043406b8131026a04dc0ff8013003239041008087057e0b2406f846d0d7a01a400a807300c2076a086c201057e04d472080d7026e351c09881ff0026006406f846d02a2096c0d2801502f2048c21b807327c6187413f40f3a8b620d2034c69900d1000e46392b1000503561d283a3012900263da800880530bcc01440d38a2e063a065c013003101d63c8824a80df1b24069406581f604e201ec075007a004c419403d9aa2019403a803d02aa00049fb806e807b01d415f815500021adc0af8065007a047408c815d021a03cc065403da48202d401e9383052e05dc03440cb8d7e000405a86b71aa24fdc00080cb01aa0fe40e281c30355047603286548233055403a82bf053605c43b2811903f215ba08cc155057a1adc03a82bf053605c438881f480cb05540008075057e0ab416a86b700c21afc08682df2482307c0af80b5023215bc08e84bf27c60b4cadf866f117607343418064823b194408e82430b1e0b3208cc1190add055603a80ee82a70bcc1858fc8814308240508b5680eb01d435e8013003207e403a86b704020f9400980190ade1a0433e87670d2901d610080e302ae057c0ae8013021a156c907807481c70b448b3873705b101d609c83e507660b0c92083d71aa23a040aa807502a60fe408793e301c61a8c0b088bb037606020a9cd51091603b4339803110d242940a99119051a1814114816b15122efc40585551752216c1e340758586176c3c3816103de3fec04583f900e9055605a816d0916055401891e122c6429c38c825f0c0203fa0b6c3f9028a043c35182a0828b04bc0a282f101b90556245867323c1054e14d84bf1ff63efc8529029223220b48e7410d8ee204340a6c0130bf904363428771002604342fe86b7058d04363b8810d029a1d843b486110bfa19f40aa86950add05363b8810d0e7a1cd40fc82da81e7000400c81f881ab000400f809310d2032e26c845a814b3604692805281431fc40b681ad1ef101460508a95014a29da00fcb4500a22b1c0a9801f174a01445638013150e0f5407981ce803f00045438051158e2d143428b8d09be16bc3488b8301aa00045438685171a137c5a28051158e16bc3488b830eae209442182b91696032c00f80c116ed03ce3488b8301ab0ea490780ec80a303545d28001150e014426f86851719035610180f280a3080c5c181fd0f662d140288013150e0b240d885cb0ea2228c5bb814d274e1a143fd80d5171a135c5ca41b18406004c1648a8700a22e8c5a28b830f66156c04d807103621a149098b8c8363167c5cd40518026080c15f8b8303fa2a1c164869900a20e5440e93a52a4a21440d8855b0fca2e3404d881900e2495c5ca41b18b562e6a0a9c5ad1735023600d81c5086e025202ec03d02a618fc02e808c835b0bcc7b640098dea002201ac16d0b4d00ce01a803b00663e9a01ac035211906863da82a30301043e0098ffa811b0434917808d034206b410d802707d20aa408741a7866a1c7c3a381b0830b069c3fc40299052203c19c825905ae0014014417b817a446c18382f120c1052631485432832109400b92d70bc21b643e995bb056504b6096910c81a3183c9a040a38026085c3dc82c3055e05ec03080d10cfe1a1c14280a3018d03460bd8061058605246a882ad055e51dc9728203030a030c1008771077a1dd416c83e3069a1c540a88859080601ec068803f09ee00e4266839b0aca1aec7df417b8f7207c40ee82bb0cfe19b416182af0136080c2ad8225111608043b883bd269636ac1fd8da3073615941308ab916a605ec53d41f181460b0a0eec1dd0ef61a24309885c83bb0b0c15782170f721a1c12382c504d61ee416182af0486026a051c62f0c660ad41a382b728ee028c9208e3f0a1e1872051c2b71ff6483c3178633022e1ee40f887550bce0bd42f48245014608fc15b82a703ba2d545988a7b16ba307421b41dd848a18cc2f382f50c5e045c3dc81f10eaa028c3158260814707749a540a18142028c04a41f78eea078e100823883bb39d496a832f001e0aaa0ebc76b0eca0a540dfc6bd2a69061638582db0285033e0ee86f1019d05fe251927480bf0acc02f417d9e8e12c479e417b83ee0612096c12d0bdd05b618481d681cf1af40f140e58ada4b5a066d00301ca3d840b680cc81cb03940b68fff08a6402c8798fcb0d7a1834228843b06f2401c8008fdf284a18a4129900902f6123c12b812f0c0a039c7f680130ffe05be25f816e81cb0394758416d81ca111c75840e581ca18249f086bd23e63ffc800842f2005052600993430d7a4e0492c8329055e1b9c1c841178ec21da40c040e98ede12b2072d003201655942228ffe819b374c7ff40a989c2528203cc07902fe06fa03ccec9249e3aa2039c63500da0522028c7b70ea6438c03c8180803f05b4134801e8073014401c82eb158202a458b86ff000229c408b8b09012a01cc32580cd162a483c57686e3043e0994396405181522c5c01c80e500721c64560851f163603340548b170dfe1cbc469885300a20c445844051819a169402840e58abe2c52066c0cd16120c3c01c40cd85fe00e2054c0cd161208cc01c856b019a) (ReplayFast.packedGroup 6 0x3d2475e8f151ea63b8c01180071eaa1c8431084e50c9901563388013094a126c30c816e801b4dec252849b08fa3d6c0978f47032a118404082211eae0a342a18efb1c82035412a800d02090016008937b095211a4015811d094a126c23e80051eb63d44097817d1e8e06540ba828d1df6004c0e0807700471af47fd400580224dec254846900560474252849b000a008c7a185311d71008e04780790c0a089c4018865105211f404080230a623ce47a681070962021423384651dee197c2b888c52a2a0dc405c8f068047020404780790c0a089c401886508fa3aec75b84b1010a11947568571038254541988b54800b4dec2548469005601e40088605044e200c432811d094a126c23e802300b602040028ebf1d7a3aec75b857301bd001604083ef0c0a089c40592b110062194407820d00aa001478c8cc51e723d347a984b1021248f40c2806f08ce1f0402b818d0e361c743308059255d0016302819508c214dc40081131e923cd40028291051a12c47928ef50fee0a6c153808880b73d0c75c80d31e81008e9bd84a908d200ac03c80110c0a089c405811d094a126c23e80231e863ae40ca8e4b10023c0414695151de24d7c33888c50dd1008e01580790c0a089c4018865101e0204011806b020e016c0668ebb1d5612c40568d010c46021405e829b06723ab43fb8eae820f21944078f191e9a3b9c258862308ca0ce42b895151e0d01ae79c8eb7032a08847258291051a3bfc7908eef06fa1ba2011c0810c0a01e40118f391d6e06541108e4b05220a3477f8f2103be3bba011c08109d200ac03c8605044e2024456880b2562200c43280231e32331475f8f4d00aa12c423384650bb2198433285810dd6211c38d871d0f09008e01580790c0a089c401886500b63aec25880ad010a02f40118eac80b7020401580790c0a089c4058899032a0884725805b2a2a15c42d8405b80f20cc47818119096207046204011a6f612a4234802b00f20474252849b0c263b447548edb1dae02040ca84610a623b540358ed9265e002c007801128323b3c02d862b260e1cfc13e81b280b73b441f78ec5041e016c6cd81071d8e54549af86e880d7129476b8ea90a6218e411d8e410a86003c0358b56823b184c99c8e4126f612a47538e8f0c0a3a54184802b044e2024456880310ca1294751811d1d1a14c424d8e9b1d3a11f4005800f024e3a94a0c8e990962021474881310e324c1c867862b097619540f48c4082630c2430285bf0dd63a4c2ec95150ae2118a093c6050612089c40488ad273e1b0496b84390a863a6208ac7470b0e00d407640f98092196a07bc60b0d7203da010c0f90042045410941238eb21bcc0d0411d9d1a3a7c75380d31d1d04667498eeb051a3b1a089c5371082041c7824111838e045a061c54301a902fe40780a3a34243842e08f2a8113020423384650baa15cc1208ee2802f005ca9a91670e0e0b642fe401781121ed416482c3002e19c433f82bb0cde030c38481270392028c20881d91e5208041bd877126961d1c045803d0126019a00bc01905920b0c05f85df0c2608041de8017015502fe3b080088113022469082c88113006404486b70221022600c86b7017e022403481c482231a0433e8316821b0a6439c935882031a149bd40df8962119206bc609299209ba060c0131e5102fe340867d0b520b62048c01301221f2456240919732004c54281f301222e7406b801f0abe03045ba85ad11ae227c3f98415017e2d72060c0d7003e2e6417d8b5d01222e742af85ad292203045c040d781222e745cc855d01ae04045ae816701be2e02080c0d7173202445ce855d0b5a365c08640d7973202445ce855d0b5a004c54281f316ea035c5ae92a908fe1fcc5d0889f0b8a125c915854c81af2dd45cc8091173a157405fd20f262a2e02048c013150a07cc5cc85ad01222d7408080d7003e235ca48889f17021fcc3dc8207255202fc5ba40d7820202445ae856d0e12044410380d682232e642d6810d97020e9497941018ace2e62048cb99020215a4048801e8203483c5c08b9901bf4c4c5a140dd8176466a055c0ab007a36aa035d48700d5029612f801e8143062c17140178f6a1d9c1608017077202840df9360814310ac00580151c823a0405281c90585005e3da876705820284215800b1c821ed43b382c1037e005a050c7b50cd5005e00c87b50ece0b043ba810126c21d0c0a180c31a4a10ac382800b002e47e417292d710d6079407e80a081ab109421385e92b3d02c60898069027501fe009815900260b2403f8203012901fe0098a9303e62ff406a8c030b5a15742e2889f0fe601fc103920f177e4aa43e18bd680ff0354601855d030e2f8c15880b100fd03565fe82fd012a16b406f810d17c603540888c090ad203741b39315179a2efca768bd68223029c2b683ff179a0d645df410d81be081c0868c090ada035a086d20f177e16b40098a9303f6131444f87f3255203045eb40df8b5a1bf438a8709179a302426285691142233c06e8be3241e2efc1ae86e30a0503761b080d481af044410540d59ca2159c5fe40b197c603545df83b1012a02c45f194a7179a0d7c5a140b197c61ecc009815903c2060c60385a3053a2354450889d111a22440588c0317fa159c0d4857f079a102c22c8bcd29da1e6420684c317ed02c685c8bcd06c2)))) (q (q (ReplayFast.packedGroup 6 0x1a044458caf05790086010809b000202d43f5806300321a043db867d059e1d4c08582ec804300bc000809b049a4e4c01f8413062a1facab28d510d7a36042f48631029e0ad41658021025a069a017c09b00c61adc000801900ea0b62015c77103c5009e2348005802604040028dd300560cc40138613003200bc9bd84a50cfe122c2ef803101da21a401b8645214a477c8f09135205214c40ca80ea806f2a7c473807e805f04043e44005805e00ac002937b0d0a004c1988027091650946e9803701c6023201bd425099207b49bd402f84724dea002c0130d7a00ac198802709160594038802b06620fec003800527c20452015c1010ee20cac9bd8013003250946e980270c2619fc2458111037a0232013c469010e009c3b8817a804f09ec066830d05ee417a012c3fb0029008e3228649003d005623480028023183432c400d809a02c2003c00321e6000c006804327c2001c045400d801a000a004c26101ee0022006cee104c2183435e83788013429c7a8825d22c5001e030807a8007008c8d0914900061c948ce803d0046000c2aa8007222619c40098009118a014c3b885fc801300348a48023000e444c00880251006203c004829b054e028a004c013279e0afc16180150f7e052a001c00900464684001908d014a4522012c0232342000c846914904be001c8898013040a361c1138a33203200cc02e8f2a8023001c8898003211a0c04177917306fa44a2006c00900464684001908d2292097c00687930f22045a004c023000e444c0088557001100463cc878f0d6e1e542fb82db013203a2004c023000e444c12a80130012066c9e781910302005491184a70155002600391130ce208640088009234500460039113054e0a6c8a482550ce2008c8d08003211a1b843a380112ab623f401984951006203c16a80a28023001c88982a72292000c84683090dc2438438c80232342097c00391130026081410c87b503420044894837d0eee062414980931f4d008e07b80072226004c33886bd0c121a240fb822309920b22003c00722e6008c35e95350c4e189416c4023a292000c84691a104be008c38c802723460c240129019071a202441e802f005645248d08003211a009480c825f00461c64102802723460c240c2919b006e496c89486c5023500be19b836c8057009c01280030662452484691a104be008c38c820523460c2480c81852336047c3a386dd01c900960118027000e45cc015876d004900ae8d08003211a452401391a300461d1c0158495101222b41848719040a001c8b9919b028e1dd48cf402b800e45cc00181b5006500962fb93610049009e003877122e5008e00391730ee24524001908d2342097c006c555003d001e8a48267000642341ca828b060200348d180072342155412f80c9047a1b0c894919b015602ec1b1824906960fcc14483df2339001e001908d001a468c8a4830105160e5413386bd0c12001c01180ed25f20cb4870825101921b0c06e4023801a0e540eb819f0d7a099c02485bd06521bba003c6bd0e32001c0e8919e800f000c846828b001a468c30291490c121af438c92f921c209442fa880b0fb6200c40a8e1d00fe001c8ca817f24ea3e9c019847d17e5001e95c821106ea1a3c003400d80064234145800d1f4e008c001908d22920c0407b91a104be1f2c40488450ede0eb40cc919e80470034001837106e644a46eb839504ce1dbc046400d8ec2000c846828b22920c0407b800d035e0e548d0825f0f963cac3b7919f10164ac430882670882463c0119019008a09e41278141018a32246eb40238006423401780f72342097c102830104e6065c0b9919b024a46740818274801b000c846828b01f6452418080f72342097c3e58803102a07ac8ca8dfb22524ae41b88dd7203202cc04a8293032e467a003c71b0e3a1c8491040038026000c0038d3f2031001e001800705c2039c9184007a292000c6d091a306160034161829b05920f5c8d085551aa23cac131801f08820dbc2ed918f1072482c05f4003800e000c7d3926d2342011c8a4800d042a04840118f2b249603ec095832f05921554024801f04b24384987806106920b740138207053d008e8a480031f4e49b48d0826300e20484023809b045e50a411585e123461554197834f003e466c08f80e48007003400180f901dd000e00180079cea4062001d1a1004615548d18d51013a45248b98007024209c40019113051e1a7404a4003801a1cac0fb919f0a62000c2e84023813a3544795861522e64a5c80c82710ec211048c780b30ed20254160828f2226079c33b40118d8a00a4595400da65a3e9c8a4800d01ee04ac6d09201252e4684795805322e60c7c80c826303aa064c894911306e60a3c59a8083012900368a486bd0d6e1afc96a8d51234215540058f2b00a6098c16f801e800f0c1418191a3252e4062002c613080e4dec252849b095211f408e846900f200ac0088005001a1814113880b000e0154778828d004501560158605044e202c3ed880310ca015402b828d1dee065429884611c963bd427c8eea80af03641d581951e9a3bdc268808480ab3afc75680850cd212bc61180c31d79008e7a18eb90a621972003c01326f612a4234802b00f2004408e8005001a181411388050f8a2024456880b0fb64ac4252847d00aa1944061808f2a8a) (ReplayFast.packedGroup 5 0x166a020c013248100fe06586948077032c0634033802629fa018c01314f500be0098aae805b004c00082c88057000409f4029815e03840e982f88037144406b4015a68e02a2008c001027e002e0088fbb000a002c2188fae8017004404d80111f76001400584491f7d002e7ca80111f760a6c0b8800b1ee6001431494110afa12fc351847d08de04347e08527061206dc3c6865b014e4d0a008c0110e3200a400d8e9d000a002c7b9860707f63e540158fc1061205a440494af115a052400a402b8e32006c00283fb046a52ba00dc00b1ee60014031815d00f63d940078f95060e006c017827502523ee200dc00b1ee60c1c002860707f600cc7e0801b09063efc0278fb880533ebc0028435007a3a72008c02900163dcc002865b1f7e0044031815d00f63d940078f9504be0c1c00f812910d209d47dc40118cb60042014c65b000a0fec055400b8026002c00283fb295e0104055400ba6523a7407b8fc100523ee4002860f045e0b8400594190fb100a67ca804b1eca0014301819d0e3203443ec401b800a3f04301803b06121254219880310123ebc456801507e6150c7c080290a0e3e4200acfc1000a0fec7dc813d0fb900460028e9d089a3efa002c0151eca00147dd80111f82001c00d8f730ff21a6c2958809115a3e5439185d0803743cc7d340119f4e43cc07b8f731f7e18047d380151eca00b40028fbb000e00040098f950e4a0c1c49780fe800b00547b28005046a3efc0088f730c023e9c0038f950ee20c1c01f8d95284a006a008cfa7000a00ac20440059f4e00148798f72800b3f040038fa7043a00147dc804327623d94018869b1bd21fe2002cfc1000a0042021cfc10023010c7df40059f4e3f049d894571eca0014a8a80110a6216cc7de4005843a4ec40024011802a3d947e08fa700863efc997800f000e1fe4016880b25620c4c3028809115a302c7dc80450a0e4b5c7c885e928561c640084045802a3d947e08fa700863efc997800f000e1fe4016880b25620c4c6058fb90b2a08742a29457000a509424d95150dba4d7c27f82e705b20cd2021c007002a3d943fc8fa7005a202c958831318163ee431c8043008a150cab28066808b141c6c18f90808700547b28fa70a6250947de403f821200fc7dc804500863eec11a854300cd010e74e845500850116a198fa6808703dc7df403f82060424a438fb8805f08d47df825f1f2900b60908031005a06e474e402180021dc40a6401980564dec00080cf0155000608080010d7a02aa000c00100321a0434287b70cfa4dec01786970042014c0368caf0509008601e8020805f0084342937b005e00f4029402f8042)) (q (ReplayFast.packedGroup 4 0x7a001c00b08fa004401092310462351c0148002804300840008011002a156c01a8ee1003d008600086512696009c25a80aa803f005c048401b8c220054000804705b5005e5aa81630061005604d801180020bec0008011006e1db4005803d0ece01243b8810f0b0e014c6a880ed07f2009400080370eda002c01e8767009235443b88011021e04540fb804100ca187407a80f10155004601580370ece1db4005867f0d0e4f8c35180630089002e005803d00020154005937b0002030400a801b1cea0004394866f0022000c00b801f05fa00e407081950459007e3ba869d007203840c98f1e802f121c20e401580020304008801500024dec0608003003e124400080c1002e196c13080910016156c011952c803f000406080170cb60984048801f00164dec001855b09ee00cc492884f01c21c9c18480b6802b000406080110016156c00b865b04c2024401084f700661ab40fd8014804300049bd80c1000601a41fe804a801700b4000813f004203040054021804200042be874701de080c01780c10b0d00be027803917e2027c017405585fa09b2016c26d040600b201bc0010299004e009803680a7032c09140178026005a028c0cb0341013e0098050809b032c0e5404b802603f2024c0cb01b5011e0658132808b032c04b40438196) (q (ReplayFast.packedGroup 3 0x1a1c33f81f700021324111813f27c6091c1404005800201ca001c00300020bea001c001021e0054001934b00121dc43b68767000a0fe4006801102b603cc16080f10a8201f2002c0030012002c33f800f0ece1db49a580150ab6000400280070f320bd400c801e800f19fc143803f00a2010c174805f0155001600580150ab600041fd84a9000e001417e80170025006601e8ee0801f1a1c005400980164d2c0048003000207dc343845d00321d3c01d875501420b9c007801d072e091409f4019801200043bb87b901dd002600186d30ec20064026801a8007004400186e1269600240108771224d008600a80010ab6) (ReplayFast.packedGroup 0 0x4077803700061dc4002800b0eda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32086 : (runProg 6 (evenMask 217) (s32086,get4 s32086 0) p32086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z7109 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5403 u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),Z6494,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R Z7241 u104 104),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4776 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1926,(R Z5796 u106 106),Z1926,Z1926⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6688,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R Z401 u104 104),Z4014,(R Z7424 u92 92),(R Z401 u104 104)⟩,⟨Z1299,(R Z5131 u106 106),Z1299,Z1299⟩,⟨Z2121,Z6086,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6810,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4262 u86 86),(R Z7713 u104 104),(R u79 Z659 79)⟩,⟨Z1481,(R Z5265 u84 84),Z1481,Z1481⟩,⟨(R Z2318 u47 47),Z6250,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6925 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z7134,(R u65 Z30 65)⟩,⟨Z885,Z4532,Z885,Z885⟩,⟨Z1809,(R Z5457 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6544 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z262,Z3760,(R Z7273 u104 104),Z262⟩,⟨(R Z1151 u24 24),Z4824,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u127 Z2850 127),Z6726,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z4134,(R Z7575 u92 92),Z459⟩,⟨Z1324,Z5167,Z1324,Z1324⟩,⟨Z2147,Z6130,Z2147,Z2147⟩,⟨Z3086,Z6830,Z3086,Z3086⟩⟩,⟨⟨Z702,(R Z4304 u86 86),(R Z7751 u104 104),Z702⟩,⟨Z1508,(R Z5304 u84 84),Z1508,Z1508⟩,⟨(R u48 Z2350 48),Z6292,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z6989,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7175,(R u65 Z64 65)⟩,⟨Z940,(R Z4624 u106 106),Z940,Z940⟩,⟨(R u36 Z1828 36),(R Z5559 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2660,Z6592,Z2660,Z2660⟩⟩,⟨⟨(R Z296 u86 86),Z3832,(R Z7320 u92 92),(R Z296 u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5064 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),Z6008,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6745,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4178,(R Z7638 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1356,(R (R Z5203 u84 84) u86 86),Z1356,Z1356⟩,⟨(R Z2214 u47 47),Z6168,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3118,Z6857,Z3118,Z3118⟩⟩,⟨⟨Z720,Z4348,Z7782,Z720⟩,⟨(R u126 Z1545 126),(R Z5338 u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u48 Z2465 48),Z6406,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3317,(R Z7021 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z7216,(R u65 Z117 65)⟩,⟨Z986,Z4698,Z986,Z986⟩,⟨Z1885,(R Z5636 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R Z6640 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3943,(R Z7355 u104 104),(R u79 Z344 79)⟩,⟨Z1282,Z5088,Z1282,Z1282⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6052,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2965,(R Z6772 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4220 u84 84),(R (R Z7670 u92 92) u104 104),(R (R u76 Z612 76) u92 92)⟩,⟨Z1401,(R Z5235 u84 84),Z1401,Z1401⟩,⟨(R u48 (R u36 Z2247 36) 48),(R Z6206 u104 104),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6889 u92 92),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4416,(R Z7831 u104 104),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R Z5368 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6454 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,Z7057,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z7114 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4490,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1763 u106 106),(R Z5415 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6514,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,Z7247,(R u65 Z221 65)⟩,⟨Z1075,(R Z4785 u86 86),Z1075,Z1075⟩,⟨Z1933,(R Z5821 u106 106),Z1933,Z1933⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6706,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4024 u106 106),(R Z7433 u92 92),(R u1 Z415 1)⟩,⟨Z1303,Z5139,Z1303,Z1303⟩,⟨(R Z2134 u106 106),Z6098,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z6815,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z676,(R Z4270 u86 86),Z7724,Z676⟩,⟨Z1493,(R Z5280 u84 84),Z1493,Z1493⟩,⟨Z2330,Z6262,Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z6939 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7155 u104 104),Z35⟩,⟨Z889,Z4544,Z889,Z889⟩,⟨(R Z1814 u100 100),Z5510,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),Z6554,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z269,Z3764,Z7279,Z269⟩,⟨(R u88 Z1158 88),Z4868,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1969 118),Z5978,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2880 u54 54),Z6731,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z482 u12 12),Z4142,(R Z7590 u104 104),(R Z482 u12 12)⟩,⟨Z1334,(R Z5175 u106 106),Z1334,Z1334⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨Z3093,Z6839,Z3093,Z3093⟩⟩,⟨⟨Z706,Z4316,Z7756,Z706⟩,⟨Z1517,(R Z5314 u86 86),Z1517,Z1517⟩,⟨Z2357,Z6312,Z2357,Z2357⟩,⟨(R u63 Z3269 63),Z6996,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7179,(R u65 Z68 65)⟩,⟨(R Z965 u84 84),Z4638,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1832 36),Z5564,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2666 36),Z6610,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z300,Z3849,(R Z7333 u92 92),Z300⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5073 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2033,Z6018,Z2033,Z2033⟩,⟨(R u49 Z2929 49),(R Z6752 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4192 u84 84) u86 86),(R (R Z7645 u92 92) u104 104),(R u79 Z550 79)⟩,⟨Z1381,(R Z5209 u84 84),Z1381,Z1381⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨(R Z3122 u92 92),(R Z6863 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z727 15),Z4370,(R Z7797 u104 104),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5344 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6416,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3324,Z7040,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,Z7222,(R u65 Z128 65)⟩,⟨Z1025,(R Z4751 u84 84),Z1025,Z1025⟩,⟨Z1896,Z5661,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z6652 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z375,(R Z3984 u84 84),Z7361,Z375⟩,⟨Z1287,Z5103,Z1287,Z1287⟩,⟨Z2083,Z6062,Z2083,Z2083⟩,⟨(R Z2988 u62 62),Z6776,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z4228 u84 84) u106 106),(R Z7679 u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1409,(R (R Z5240 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u48 Z2254 48),Z6214,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6901,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4436,Z7839,(R u79 Z752 79)⟩,⟨Z1659,(R (R Z5383 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2531 113),(R (R Z6466 u92 92) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7065,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7119,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4504,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),Z5422,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6530,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7252,(R u65 Z232 65)⟩,⟨Z1093,(R (R Z4792 u86 86) u106 106),Z1093,Z1093⟩,⟨Z1942,(R Z5838 u106 106),Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6716,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,Z7444,(R u65 Z437 65)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2139,Z6106,Z2139,Z2139⟩,⟨(R u127 Z3061 127),(R Z6820 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z685,(R Z4282 u86 86),Z7736,Z685⟩,⟨Z1497,(R Z5287 u84 84),Z1497,Z1497⟩,⟨Z2341,Z6272,Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z6964 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,Z7160,(R u1 Z40 1)⟩,⟨(R Z914 u84 84),Z4592,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1820 36),(R Z5525 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z277,Z3774,Z7284,Z277⟩,⟨(R u88 Z1165 88),Z4880,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R Z6736 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),Z4154,(R Z7613 u104 104),(R u76 Z486 76)⟩,⟨(R Z1338 u92 92),(R (R Z5194 u84 84) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2155,Z6146,Z2155,Z2155⟩,⟨Z3097,Z6847,Z3097,Z3097⟩⟩,⟨⟨Z711,Z4326,Z7762,Z711⟩,⟨Z1529,(R (R Z5320 u86 86) u106 106),Z1529,Z1529⟩,⟨(R Z2373 u62 62),Z6328,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3273 63),Z7004,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7184,Z88⟩,⟨Z972,(R Z4652 u106 106),Z972,Z972⟩,⟨(R u36 Z1836 36),(R Z5570 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2684,Z6620,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7339 u92 92),(R u15 Z320 15)⟩,⟨Z1248,(R Z5077 u86 86),Z1248,Z1248⟩,⟨(R u36 Z2037 36),Z6030,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6756,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4200 u84 84),(R Z7651 u92 92),(R u79 Z557 79)⟩,⟨(R Z1389 u92 92),(R Z5224 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6868 u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4378,(R Z7802 u104 104),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6430,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,Z7044,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7227 u92 92),Z141⟩,⟨Z1037,Z4759,Z1037,Z1037⟩,⟨Z1901,Z5723,Z1901,Z1901⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6662,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z3992,Z7385,(R Z379 u24 24)⟩,⟨Z1291,Z5112,Z1291,Z1291⟩,⟨Z2089,Z6070,Z2089,Z2089⟩,⟨(R u126 Z2992 126),Z6785,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4242 u84 84),Z7689,(R u15 Z634 15)⟩,⟨Z1447,(R Z5249 u84 84),Z1447,Z1447⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6906,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4448,Z7850,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5388 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6474 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7095 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R Z7130 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4520,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1782,Z5429,Z1782,Z1782⟩,⟨(R u113 Z2576 113),Z6538,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3747,(R Z7258 u104 104),(R u65 Z239 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4818,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1955,(R Z5850 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2841 127),Z6722,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4126 u86 86),(R Z7471 u104 104),(R u65 Z447 65)⟩,⟨Z1320,Z5160,Z1320,Z1320⟩,⟨Z2143,Z6120,Z2143,Z2143⟩,⟨Z3071,(R Z6825 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z691,(R Z4290 u86 86),Z7744,Z691⟩,⟨Z1502,(R (R Z5295 u84 84) u106 106),Z1502,Z1502⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z6979 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7167,(R u1 Z44 1)⟩,⟨Z925,Z4604,Z925,Z925⟩,⟨(R u36 Z1824 36),Z5540,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3828,Z7291,Z288⟩,⟨(R u88 Z1217 88),(R Z5059 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨(R u88 Z2892 88),Z6740,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4162 u106 106),Z7626,(R u76 Z499 76)⟩,⟨Z1343,(R (R Z5199 u84 84) u86 86),Z1343,Z1343⟩,⟨Z2198,Z6156,Z2198,Z2198⟩,⟨Z3108,Z6852,Z3108,Z3108⟩⟩,⟨⟨Z716,Z4338,Z7771,Z716⟩,⟨(R u126 Z1536 126),(R Z5331 u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6338,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7016 u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R Z7195 u104 104),(R u1 Z103 1)⟩,⟨Z979,(R Z4664 u106 106),Z979,Z979⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6632 u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,Z7347,(R u79 Z335 79)⟩,⟨Z1260,(R Z5082 u86 86),Z1260,Z1260⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6038,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u113 Z2955 113),Z6761,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4208 u84 84),(R Z7657 u92 92),(R u76 Z602 76)⟩,⟨Z1395,(R Z5229 u84 84),Z1395,Z1395⟩,⟨Z2241,Z6198,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6875,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4396 u106 106),(R Z7823 u104 104),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5361 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z6446,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7049,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3683,(R Z7233 u92 92),(R u76 Z178 76)⟩,⟨Z1046,(R (R Z4768 u84 84) u86 86),Z1046,Z1046⟩,⟨Z1922,Z5750,Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z6674,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,Z4000,Z7394,Z390⟩,⟨Z1295,(R Z5120 u106 106),Z1295,Z1295⟩,⟨Z2096,Z6078,Z2096,Z2096⟩,⟨(R u126 Z3009 126),Z6790,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4254 u86 86),Z7694,(R u79 Z648 79)⟩,⟨Z1470,(R Z5259 u84 84),Z1470,Z1470⟩,⟨Z2304,Z6242,Z2304,Z2304⟩,⟨(R u63 Z3232 63),Z6916,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4470,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5397 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6482 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7102,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7111 u92 92) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4484,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5405 u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2549 49),Z6496,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3701,Z7243,(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),(R Z4779 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1928,(R Z5797 u106 106),Z1928,Z1928⟩,⟨(R u118 Z2791 118),Z6692,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z406,Z4016,(R (R Z7427 u92 92) u104 104),Z406⟩,⟨Z1300,Z5133,Z1300,Z1300⟩,⟨(R Z2130 u106 106),Z6088,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6811 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4264 u86 86),(R Z7714 u104 104),(R u79 Z660 79)⟩,⟨Z1482,(R Z5266 u84 84),Z1482,Z1482⟩,⟨(R Z2319 u47 47),Z6254,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3241 63),Z6929,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7136,(R u65 Z31 65)⟩,⟨Z886,Z4534,Z886,Z886⟩,⟨Z1810,Z5462,Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z263,Z3761,(R Z7274 u104 104),Z263⟩,⟨(R Z1153 u24 24),(R Z4831 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1960 118),Z5964,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2852 127),Z6727,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z478,Z4136,(R Z7577 u92 92),Z478⟩,⟨Z1331,Z5169,Z1331,Z1331⟩,⟨Z2148,Z6132,Z2148,Z2148⟩,⟨Z3087,(R Z6832 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z703,(R Z4306 u86 86),(R Z7753 u104 104),Z703⟩,⟨Z1511,(R Z5305 u84 84),Z1511,Z1511⟩,⟨(R u48 Z2352 48),Z6298,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3262 127),Z6992,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7176 u92 92),(R u65 Z65 65)⟩,⟨Z941,Z4628,Z941,Z941⟩,⟨(R u36 Z1829 36),Z5560,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2661 36),Z6600,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z297 u86 86),Z3842,Z7321,(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2029,Z6012,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6747,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4180,(R Z7640 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R (R Z5205 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R Z3119 u92 92),Z6859,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z721,Z4352,Z7787,Z721⟩,⟨(R Z1547 u86 86),(R Z5340 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6408,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3318,Z7023,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z7217,(R u65 Z118 65)⟩,⟨Z990,Z4700,Z990,Z990⟩,⟨Z1892,Z5654,Z1892,Z1892⟩,⟨(R u49 Z2713 49),(R Z6642 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3978,Z7356,(R u79 Z346 79)⟩,⟨Z1283,Z5089,Z1283,Z1283⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z6054 u92 92),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2981,Z6773,Z2981,Z2981⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4222 u84 84),(R (R Z7672 u92 92) u104 104),(R (R u76 Z614 76) u92 92)⟩,⟨Z1403,(R Z5236 u84 84),Z1403,Z1403⟩,⟨(R u48 Z2248 48),(R Z6208 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 Z3210 126),Z6890,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z749 79),Z4422,Z7833,(R u79 Z749 79)⟩,⟨(R u88 Z1646 88),(R Z5370 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2528 113),(R Z6456 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,Z7058,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z7115 u92 92),(R u65 Z19 65)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z6518,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,Z7248,(R u65 Z225 65)⟩,⟨Z1081,(R Z4786 u86 86),Z1081,Z1081⟩,⟨Z1935,Z5823,Z1935,Z1935⟩,⟨Z2806,Z6708,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z423 1),Z4028,(R Z7437 u104 104),(R u1 Z423 1)⟩,⟨Z1304,(R Z5141 u106 106),Z1304,Z1304⟩,⟨Z2135,Z6100,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z677,(R Z4272 u86 86),Z7726,Z677⟩,⟨Z1494,(R Z5282 u84 84),Z1494,Z1494⟩,⟨Z2338,(R Z6266 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z6941,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7157 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4546,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1815 u100 100),(R Z5514 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),Z6556,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z270,Z3765,Z7280,Z270⟩,⟨(R u88 Z1159 88),(R Z4869 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1970 118),(R Z5982 u92 92),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6732,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z483 u12 12),Z4144,Z7594,(R Z483 u12 12)⟩,⟨(R Z1335 u92 92),(R Z5176 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2152,Z6140,Z2152,Z2152⟩,⟨Z3094,(R Z6841 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z707,Z4318,Z7758,Z707⟩,⟨(R Z1522 u62 62),(R Z5315 u86 86),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u48 Z2359 48),Z6316,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6997,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7181 u104 104),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4640,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1833 36),(R Z5566 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2667 36),Z6612,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7334 u92 92),(R u15 Z308 15)⟩,⟨Z1235,(R Z5074 u86 86),Z1235,Z1235⟩,⟨Z2034,Z6020,Z2034,Z2034⟩,⟨(R u49 Z2932 49),Z6753,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4194 u84 84),(R Z7646 u92 92),(R u79 Z551 79)⟩,⟨Z1382,(R Z5220 u84 84),Z1382,Z1382⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨(R Z3123 u92 92),(R Z6864 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z728 15),Z4372,(R Z7798 u104 104),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5345 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6422 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3325,(R Z7041 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7223,(R u65 Z129 65)⟩,⟨Z1027,(R Z4752 u86 86),Z1027,Z1027⟩,⟨Z1897,(R Z5680 u106 106),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6654,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z376 u24 24),(R Z3986 u86 86),Z7367,(R Z376 u24 24)⟩,⟨Z1288,Z5104,Z1288,Z1288⟩,⟨Z2084,Z6064,Z2084,Z2084⟩,⟨Z2989,Z6780,Z2989,Z2989⟩⟩,⟨⟨Z618,(R Z4230 u84 84),(R Z7681 u92 92),Z618⟩,⟨Z1412,(R Z5244 u84 84),Z1412,Z1412⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6218,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6902,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z753 79),Z4440,Z7841,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5384 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7067,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R Z7121 u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4506,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1773 36),Z5423,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6532,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7253,(R u65 Z233 65)⟩,⟨(R Z1097 u24 24),(R Z4796 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1946,(R Z5841 u106 106),Z1946,Z1946⟩,⟨(R u127 Z2834 127),Z6718,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R Z7446 u104 104),(R u65 Z440 65)⟩,⟨Z1308,Z5157,Z1308,Z1308⟩,⟨Z2140,Z6108,Z2140,Z2140⟩,⟨(R u127 Z3062 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,(R Z4284 u86 86),Z7738,Z688⟩,⟨Z1499,(R Z5289 u84 84),Z1499,Z1499⟩,⟨Z2342,Z6274,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z6971 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7162,(R u1 Z41 1)⟩,⟨(R Z915 u86 86),(R Z4593 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1821 36),Z5530,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z282,Z3794,Z7286,Z282⟩,⟨Z1171,(R Z4884 u106 106),Z1171,Z1171⟩,⟨Z1990,Z5992,Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u54 54),Z6737,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z488 76),Z4156,(R Z7614 u104 104),(R u76 Z488 76)⟩,⟨Z1339,(R (R Z5195 u84 84) u86 86),Z1339,Z1339⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z3099,(R Z6849 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z713,Z4328,Z7763,Z713⟩,⟨(R u126 Z1530 126),(R Z5327 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6330,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7009 u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7185,(R u1 Z91 1)⟩,⟨Z973,(R Z4654 u106 106),Z973,Z973⟩,⟨(R u36 Z1837 36),Z5579,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2694 u100 100),Z6626,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R Z7340 u92 92),(R u79 Z328 79)⟩,⟨Z1256,(R Z5079 u86 86),Z1256,Z1256⟩,⟨(R u48 Z2038 48),Z6032,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2947 113),(R Z6757 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4202 u84 84),(R (R Z7653 u92 92) u104 104),(R u76 Z593 76)⟩,⟨(R Z1390 u92 92),(R Z5226 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,Z6192,Z2237,Z2237⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6870,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4388,Z7808,(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5354 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2512 49),Z6434,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3357,(R Z7046 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3675,(R Z7228 u92 92),(R u36 Z160 36)⟩,⟨Z1038,(R Z4761 u106 106),Z1038,Z1038⟩,⟨Z1918,Z5729,Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z380,Z3994,Z7387,Z380⟩,⟨Z1292,Z5113,Z1292,Z1292⟩,⟨Z2090,Z6072,Z2090,Z2090⟩,⟨(R u126 Z2998 126),(R Z6786 u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),(R Z7690 u104 104),(R u79 Z645 79)⟩,⟨Z1452,(R (R Z5251 u84 84) u106 106),Z1452,Z1452⟩,⟨Z2300,Z6230,Z2300,Z2300⟩,⟨(R u126 Z3222 126),(R Z6910 u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z760 15),Z4452,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5390 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6476 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7131,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5436 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z6540,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z244,Z3756,Z7260,Z244⟩,⟨Z1129,(R Z4819 u106 106),Z1129,Z1129⟩,⟨(R u118 Z1956 118),Z5956,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2846 127),Z6723,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4128 u86 86),(R Z7567 u92 92),(R u65 Z449 65)⟩,⟨Z1321,Z5162,Z1321,Z1321⟩,⟨Z2144,(R Z6124 u92 92),Z2144,Z2144⟩,⟨Z3075,(R Z6826 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z693,(R Z4294 u86 86),(R Z7748 u104 104),Z693⟩,⟨Z1503,(R (R Z5296 u84 84) u106 106),Z1503,Z1503⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z6981 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z7169,(R u1 Z45 1)⟩,⟨Z926,Z4612,Z926,Z926⟩,⟨(R u36 Z1825 36),(R Z5552 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2654,Z6584,Z2654,Z2654⟩⟩,⟨⟨Z291,Z3829,(R Z7295 u92 92),Z291⟩,⟨(R u88 Z1218 88),(R Z5060 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),(R Z6002 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 Z2896 118),(R Z6741 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4164 u106 106),Z7631,(R Z510 u106 106)⟩,⟨Z1344,(R (R Z5200 u84 84) u86 86),Z1344,Z1344⟩,⟨(R Z2210 u47 47),Z6158,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3109,Z6853,Z3109,Z3109⟩⟩,⟨⟨Z717,Z4340,(R Z7777 u104 104),Z717⟩,⟨Z1538,(R (R Z5333 u86 86) u106 106),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7017 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7197,(R u1 Z104 1)⟩,⟨Z980,(R Z4668 u106 106),Z980,Z980⟩,⟨Z1873,(R Z5601 u106 106),Z1873,Z1873⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6634 u104 104),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7349,(R u79 Z340 79)⟩,⟨Z1262,(R Z5083 u86 86),Z1262,Z1262⟩,⟨(R u36 Z2043 36),Z6040,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2956 113),Z6763,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4210 u84 84),(R Z7659 u92 92),(R u76 Z604 76)⟩,⟨Z1396,(R Z5230 u84 84),Z1396,Z1396⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨(R u127 Z3164 127),Z6880,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4404,(R Z7824 u104 104),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z5364 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7050,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3684,(R Z7234 u92 92),(R (R Z190 u84 84) u100 100)⟩,⟨Z1048,(R Z4770 u84 84),Z1048,Z1048⟩,⟨Z1923,(R Z5789 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6676,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4002,(R Z7411 u92 92),(R u88 Z391 88)⟩,⟨Z1296,Z5125,Z1296,Z1296⟩,⟨Z2107,Z6080,Z2107,Z2107⟩,⟨(R Z3015 u106 106),Z6792,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4258 u86 86),(R Z7698 u104 104),(R u79 Z656 79)⟩,⟨Z1471,(R Z5260 u84 84),Z1471,Z1471⟩,⟨Z2312,Z6244,Z2312,Z2312⟩,⟨(R u63 Z3233 63),Z6917,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4472,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1712,(R (R Z5398 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2541,(R Z6484 u92 92),Z2541,Z2541⟩,⟨Z3460,Z7104,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7112 u92 92),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4486 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1761 u100 100),(R Z5406 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2550 49),Z6500,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,Z7244,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R Z4781 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,Z5814,Z1929,Z1929⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6698,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4018,(R Z7429 u92 92),(R u1 Z411 1)⟩,⟨Z1301,Z5135,Z1301,Z1301⟩,⟨(R Z2131 u106 106),Z6090,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z6812,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R Z4266 u86 86),(R Z7715 u104 104),Z669⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨Z2326,Z6256,Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6934 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z7144,(R u65 Z32 65)⟩,⟨Z887,Z4536,Z887,Z887⟩,⟨(R Z1812 u100 100),(R Z5489 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),Z6548,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z267,Z3762,(R Z7275 u104 104),Z267⟩,⟨(R Z1154 u24 24),Z4838,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1967 118),Z5966,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2855,Z6728,Z2855,Z2855⟩⟩,⟨⟨(R Z480 u12 12),Z4138,(R Z7581 u104 104),(R Z480 u12 12)⟩,⟨Z1332,(R Z5172 u106 106),Z1332,Z1332⟩,⟨Z2149,Z6134,Z2149,Z2149⟩,⟨Z3091,Z6833,Z3091,Z3091⟩⟩,⟨⟨Z704,(R Z4308 u86 86),Z7754,Z704⟩,⟨Z1512,(R Z5310 u84 84),Z1512,Z1512⟩,⟨Z2353,Z6306,Z2353,Z2353⟩,⟨(R u127 Z3263 127),Z6993,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,Z7177,(R u65 Z66 65)⟩,⟨Z961,Z4630,Z961,Z961⟩,⟨(R u36 Z1830 36),Z5561,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),(R Z6604 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z298 u86 86),Z3847,Z7331,(R Z298 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5070 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u36 Z2031 36),Z6013,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2921 49),Z6748,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4184,(R Z7642 u92 92),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,(R (R Z5206 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2218,Z6172,Z2218,Z2218⟩,⟨(R Z3120 u92 92),Z6860,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z722,Z4360,Z7788,Z722⟩,⟨Z1553,(R Z5341 u86 86),Z1553,Z1553⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6410,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3320,Z7027,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7218,(R u65 Z126 65)⟩,⟨(R Z996 u24 24),Z4704,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1893,(R Z5656 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2717 49),(R Z6644 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z353,Z3980,Z7357,Z353⟩,⟨Z1285,Z5093,Z1285,Z1285⟩,⟨(R u36 Z2049 36),(R Z6056 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2986 u62 62),Z6774,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4224 u84 84),(R Z7675 u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1405,(R Z5238 u84 84),Z1405,Z1405⟩,⟨(R u36 Z2250 36),Z6210,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z6894 u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4426,Z7834,(R u79 Z750 79)⟩,⟨(R u88 Z1647 88),(R Z5371 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2529 113),(R Z6460 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7061 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7117 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),Z5419,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2570 113),Z6520,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R Z7250 u104 104),(R u65 Z226 65)⟩,⟨Z1082,(R Z4788 u86 86),Z1082,Z1082⟩,⟨Z1937,Z5825,Z1937,Z1937⟩,⟨(R u63 Z2814 63),Z6713,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,Z7439,(R u1 Z426 1)⟩,⟨Z1305,Z5143,Z1305,Z1305⟩,⟨Z2137,Z6102,Z2137,Z2137⟩,⟨(R u127 Z3056 127),(R Z6818 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,(R Z4278 u86 86),Z7731,Z682⟩,⟨Z1495,(R Z5283 u84 84),Z1495,Z1495⟩,⟨Z2339,(R Z6268 u104 104),Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z6943,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7158,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4548,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1817,Z5519,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z272,Z3771,Z7282,Z272⟩,⟨(R u88 Z1161 88),Z4873,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),(R Z5984 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6733,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z484,Z4146,Z7596,Z484⟩,⟨(R Z1336 u92 92),Z5184,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2153,(R Z6142 u104 104),Z2153,Z2153⟩,⟨Z3095,Z6843,Z3095,Z3095⟩⟩,⟨⟨Z708,Z4320,Z7759,Z708⟩,⟨(R Z1525 u62 62),(R Z5316 u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u48 Z2361 48),(R Z6322 u104 104),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3271 63),Z6998,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7182,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4642,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1834 36),(R Z5567 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2669,Z6614,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R (R Z7336 u92 92) u104 104),(R u15 Z309 15)⟩,⟨Z1236,(R Z5075 u86 86),Z1236,Z1236⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6026,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u113 Z2940 113),Z6754,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4196 u84 84),(R Z7647 u92 92),(R u79 Z555 79)⟩,⟨Z1387,(R Z5222 u84 84),Z1387,Z1387⟩,⟨Z2230,(R Z6186 u92 92),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6865 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4374,(R Z7799 u104 104),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6424 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7224,(R u65 Z130 65)⟩,⟨Z1031,Z4755,Z1031,Z1031⟩,⟨Z1899,(R Z5688 u106 106),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6656,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3988 u86 86),(R Z7379 u104 104),(R Z377 u24 24)⟩,⟨Z1289,Z5106,Z1289,Z1289⟩,⟨Z2086,Z6066,Z2086,Z2086⟩,⟨(R Z2990 u62 62),Z6783,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4232 u84 84),(R Z7682 u92 92),(R u15 Z621 15)⟩,⟨(R Z1418 u12 12),(R Z5245 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u76 Z2278 76),Z6220,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6904,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4442 u106 106),Z7843,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5385 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6470 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7070 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7125,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4508,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5424 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6534,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,Z7254,(R u65 Z237 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4797 u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z1948 u54 54),(R Z5844 u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2837 127),(R Z6719 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4122 u84 84),Z7448,(R u65 Z441 65)⟩,⟨Z1314,(R Z5158 u106 106),Z1314,Z1314⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z6823 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,(R (R Z4286 u86 86) u106 106),(R Z7741 u104 104),Z689⟩,⟨Z1500,(R Z5290 u84 84),Z1500,Z1500⟩,⟨Z2343,Z6276,Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7163,(R u1 Z42 1)⟩,⟨Z917,(R Z4596 u106 106),Z917,Z917⟩,⟨(R u36 Z1822 36),(R Z5535 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3823,Z7287,Z284⟩,⟨Z1181,(R Z4887 u106 106),Z1181,Z1181⟩,⟨(R Z2001 u47 47),Z5994,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u118 Z2886 118),Z6738,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4158,(R Z7615 u104 104),(R u76 Z496 76)⟩,⟨(R Z1340 u92 92),(R (R Z5196 u84 84) u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨Z3100,Z6850,Z3100,Z3100⟩⟩,⟨⟨Z714,Z4334,Z7765,Z714⟩,⟨Z1532,(R Z5328 u86 86),Z1532,Z1532⟩,⟨(R u126 Z2384 126),Z6334,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7011,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7190 u92 92),(R u1 Z92 1)⟩,⟨Z974,(R Z4656 u106 106),Z974,Z974⟩,⟨(R u36 Z1838 36),Z5584,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2695 u84 84),Z6628,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,Z7343,(R u79 Z331 79)⟩,⟨Z1257,(R Z5080 u86 86),Z1257,Z1257⟩,⟨(R u48 Z2039 48),Z6034,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2952 113),Z6758,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4204 u84 84),(R Z7654 u92 92),(R u76 Z595 76)⟩,⟨(R Z1392 u92 92),(R Z5227 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6871,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4390,(R Z7818 u104 104),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5356 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6436,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3366,Z7047,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3680,(R Z7229 u92 92),(R Z162 u12 12)⟩,⟨Z1044,Z4763,Z1044,Z1044⟩,⟨Z1919,(R Z5733 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3996,Z7389,(R u88 Z382 88)⟩,⟨Z1293,Z5116,Z1293,Z1293⟩,⟨Z2093,(R Z6074 u104 104),Z2093,Z2093⟩,⟨(R u126 Z3002 126),Z6787,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4246 u84 84),Z7692,(R u79 Z646 79)⟩,⟨Z1456,(R Z5255 u84 84),Z1456,Z1456⟩,⟨Z2302,Z6232,Z2302,Z2302⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6912,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4458,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5392 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6478 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7098,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z7132,(R u65 Z28 65)⟩,⟨Z864,Z4524,Z864,Z864⟩,⟨Z1791,Z5438,Z1791,Z1791⟩,⟨Z2594,(R Z6541 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z247,Z3758,Z7262,Z247⟩,⟨Z1141,Z4821,Z1141,Z1141⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6724 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R (R Z7571 u92 92) u104 104),(R u65 Z450 65)⟩,⟨Z1322,Z5163,Z1322,Z1322⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨Z3084,(R Z6828 u92 92),Z3084,Z3084⟩⟩,⟨⟨Z694,(R Z4296 u86 86),(R Z7749 u104 104),Z694⟩,⟨Z1505,(R Z5300 u84 84),Z1505,Z1505⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z6985 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7171,(R u65 Z62 65)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨(R u36 Z1826 36),Z5554,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2655 36),Z6588,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,Z7296,(R Z294 u86 86)⟩,⟨(R u88 Z1228 88),(R Z5061 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2025 u104 104),(R Z6004 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6742,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z512,Z4168,(R Z7633 u92 92),Z512⟩,⟨Z1345,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1345,Z1345⟩,⟨(R Z2211 u47 47),Z6160,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3111,Z6855,Z3111,Z3111⟩⟩,⟨⟨Z718,(R Z4342 u106 106),(R Z7779 u104 104),Z718⟩,⟨(R u126 Z1539 126),(R Z5335 u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7018 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7199,(R u65 Z115 65)⟩,⟨Z984,Z4676,Z984,Z984⟩,⟨Z1879,Z5606,Z1879,Z1879⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6636 u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7350,(R u79 Z341 79)⟩,⟨Z1264,(R Z5085 u86 86),Z1264,Z1264⟩,⟨(R u48 Z2044 48),Z6042,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2958 113),(R Z6767 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4212 u84 84),(R (R Z7667 u92 92) u104 104),(R u76 Z606 76)⟩,⟨Z1398,(R Z5232 u84 84),Z1398,Z1398⟩,⟨(R u48 Z2243 48),Z6202,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3165 127),Z6882,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4410,(R Z7826 u104 104),(R u79 Z746 79)⟩,⟨Z1629,(R Z5365 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2525 113),(R Z6450 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7052,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3686,(R Z7235 u92 92),Z194⟩,⟨Z1063,(R Z4771 u84 84),Z1063,Z1063⟩,⟨Z1924,Z5790,Z1924,Z1924⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6678,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u88 Z393 88),Z4004,Z7412,(R u88 Z393 88)⟩,⟨Z1297,Z5127,Z1297,Z1297⟩,⟨Z2108,Z6082,Z2108,Z2108⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R Z4259 u86 86),Z7702,(R u79 Z657 79)⟩,⟨Z1478,(R (R Z5261 u84 84) u106 106),Z1478,Z1478⟩,⟨(R Z2316 u47 47),(R Z6246 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3234 63),(R Z6920 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4478,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1723 36),(R (R Z5400 u86 86) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2543 49),(R Z6490 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R Z7107 u92 92),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7113 u92 92),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4488 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5409 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2551 49),Z6512,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z218,Z3706,Z7245,Z218⟩,⟨(R Z1074 u86 86),(R Z4782 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,(R Z5818 u106 106),Z1931,Z1931⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6700,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4020,(R Z7431 u92 92),(R u1 Z414 1)⟩,⟨Z1302,Z5136,Z1302,Z1302⟩,⟨(R Z2133 u106 106),Z6092,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6814,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R Z4268 u86 86),(R Z7717 u104 104),Z671⟩,⟨Z1492,(R (R Z5278 u84 84) u106 106),Z1492,Z1492⟩,⟨Z2328,Z6260,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6935,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,(R Z7154 u104 104),(R u65 Z34 65)⟩,⟨Z888,Z4542,Z888,Z888⟩,⟨(R Z1813 u100 100),Z5509,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),Z6552,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z268,Z3763,(R Z7277 u104 104),Z268⟩,⟨(R u88 Z1156 88),(R Z4842 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1968,Z5968,Z1968,Z1968⟩,⟨Z2859,Z6730,Z2859,Z2859⟩⟩,⟨⟨(R Z481 u12 12),Z4140,Z7587,(R Z481 u12 12)⟩,⟨Z1333,(R Z5173 u106 106),Z1333,Z1333⟩,⟨Z2150,Z6136,Z2150,Z2150⟩,⟨Z3092,Z6836,Z3092,Z3092⟩⟩,⟨⟨Z705,Z4314,Z7755,Z705⟩,⟨Z1514,(R Z5313 u86 86),Z1514,Z1514⟩,⟨Z2355,Z6310,Z2355,Z2355⟩,⟨Z3264,(R Z6994 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7178,(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4632,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1831 36),Z5563,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2665,Z6608,Z2665,Z2665⟩⟩,⟨⟨(R Z299 u86 86),Z3848,(R Z7332 u92 92),(R Z299 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5071 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u48 Z2032 48),Z6016,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2927 49),Z6751,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4190 u84 84) u86 86),(R Z7643 u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,(R Z5208 u84 84),Z1366,Z1366⟩,⟨Z2219,Z6174,Z2219,Z2219⟩,⟨(R Z3121 u92 92),Z6862,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z723,Z4364,Z7795,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5343 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6412,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3321,Z7028,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7220 u104 104),(R u65 Z127 65)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1894,Z5660,Z1894,Z1894⟩,⟨(R u49 Z2718 49),(R Z6650 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z366,(R Z3982 u84 84),Z7359,Z366⟩,⟨Z1286,Z5102,Z1286,Z1286⟩,⟨(R u48 Z2050 48),Z6058,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2987 u62 62),Z6775,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4226 u84 84) u106 106),(R Z7677 u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1407,(R Z5239 u84 84),Z1407,Z1407⟩,⟨(R u48 (R u36 Z2253 36) 48),Z6212,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6900,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4428,Z7836,(R u79 Z751 79)⟩,⟨(R Z1655 u92 92),(R Z5382 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2530 113),(R Z6464 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,Z7062,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7118,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1771 36),Z5420,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2571 113),Z6524,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,Z7251,(R u65 Z227 65)⟩,⟨Z1084,(R Z4791 u86 86),Z1084,Z1084⟩,⟨Z1939,Z5835,Z1939,Z1939⟩,⟨(R u63 Z2815 63),Z6714,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,Z7441,(R u65 Z434 65)⟩,⟨Z1306,Z5145,Z1306,Z1306⟩,⟨Z2138,Z6104,Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R Z6819 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,(R Z4280 u86 86),(R Z7734 u104 104),Z683⟩,⟨Z1496,(R (R Z5285 u84 84) u106 106),Z1496,Z1496⟩,⟨Z2340,Z6270,Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R Z6959 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,Z7159,(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4590,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1819 36),Z5521,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2633 113),Z6560,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3773,Z7283,Z275⟩,⟨(R u88 Z1162 88),Z4874,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,Z5988,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u54 54),Z6735,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z485 u12 12),Z4148,Z7604,(R Z485 u12 12)⟩,⟨(R Z1337 u92 92),(R (R Z5193 u84 84) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2154,(R Z6144 u104 104),Z2154,Z2154⟩,⟨Z3096,Z6845,Z3096,Z3096⟩⟩,⟨⟨Z710,Z4322,Z7760,Z710⟩,⟨Z1527,(R Z5318 u86 86),Z1527,Z1527⟩,⟨(R u48 Z2363 48),(R Z6324 u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7002 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7183,(R u65 Z71 65)⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨(R u36 Z1835 36),(R Z5569 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2678,Z6616,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z7338 u92 92),(R u15 Z314 15)⟩,⟨Z1247,(R Z5076 u86 86),Z1247,Z1247⟩,⟨(R u36 Z2036 36),Z6028,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),Z6755,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4198 u84 84),(R Z7649 u92 92),(R u79 Z556 79)⟩,⟨(R Z1388 u92 92),(R Z5223 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2235,(R Z6188 u92 92),Z2235,Z2235⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6866 u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4376,(R Z7800 u104 104),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,Z7043,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7226,Z139⟩,⟨Z1032,Z4757,Z1032,Z1032⟩,⟨Z1900,(R Z5691 u106 106),Z1900,Z1900⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6660,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z3990,(R Z7380 u104 104),(R Z378 u24 24)⟩,⟨Z1290,(R Z5108 u106 106),Z1290,Z1290⟩,⟨Z2087,Z6068,Z2087,Z2087⟩,⟨(R Z2991 u62 62),Z6784,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4234 u84 84),Z7688,(R u15 Z622 15)⟩,⟨(R Z1420 u12 12),(R Z5247 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6222,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z6905 u92 92),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4444 u106 106),Z7845,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5387 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6472 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7071,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,Z7127,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4518,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1775 36),Z5426,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u113 Z2575 113),Z6536,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,Z7256,(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4817,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1950 u54 54),(R Z5845 u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4124 u84 84),Z7450,(R u65 Z446 65)⟩,⟨Z1319,Z5159,Z1319,Z1319⟩,⟨Z2142,Z6118,Z2142,Z2142⟩,⟨Z3068,(R Z6824 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z690,(R (R Z4288 u86 86) u106 106),Z7743,Z690⟩,⟨Z1501,(R (R Z5293 u84 84) u106 106),Z1501,Z1501⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R Z6977 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7166,(R u1 Z43 1)⟩,⟨Z922,Z4600,Z922,Z922⟩,⟨(R u36 Z1823 36),Z5537,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2645,(R Z6576 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z286,Z3826,Z7289,Z286⟩,⟨(R u88 Z1216 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2002 u47 47),Z5996,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6739,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u76 Z497 76),Z4160,(R Z7617 u104 104),(R u76 Z497 76)⟩,⟨Z1341,(R (R Z5197 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2191,Z6154,Z2191,Z2191⟩,⟨Z3105,Z6851,Z3105,Z3105⟩⟩,⟨⟨Z715,Z4336,Z7767,Z715⟩,⟨(R u126 Z1533 126),(R Z5329 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6336,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7012,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z7191,(R u1 Z101 1)⟩,⟨Z978,(R Z4662 u106 106),Z978,Z978⟩,⟨(R u36 Z1843 36),(R Z5591 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6630 u104 104),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R Z7346 u104 104),(R u79 Z334 79)⟩,⟨Z1259,(R (R Z5081 u86 86) u106 106),Z1259,Z1259⟩,⟨Z2040,Z6036,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6760,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4206 u84 84),(R Z7655 u92 92),(R u76 Z600 76)⟩,⟨Z1393,(R (R Z5228 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2240,Z6196,Z2240,Z2240⟩,⟨(R u127 Z3162 127),Z6873,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4392,(R Z7820 u104 104),(R u79 Z743 79)⟩,⟨Z1606,(R Z5360 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6440,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3682,(R (R Z7231 u92 92) u104 104),(R u76 Z172 76)⟩,⟨Z1045,Z4766,Z1045,Z1045⟩,⟨Z1920,(R Z5736 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z6672,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,Z7392,(R u88 Z385 88)⟩,⟨Z1294,Z5118,Z1294,Z1294⟩,⟨Z2095,(R Z6076 u104 104),Z2095,Z2095⟩,⟨(R u126 Z3004 126),Z6789,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4248 u84 84),Z7693,(R u79 Z647 79)⟩,⟨Z1465,(R Z5256 u84 84),Z1465,Z1465⟩,⟨Z2303,Z6234,Z2303,Z2303⟩,⟨(R u126 Z3226 126),Z6914,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4460,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5394 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6480 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,Z7133,(R u65 Z29 65)⟩,⟨Z875,(R Z4528 u106 106),Z875,Z875⟩,⟨Z1808,(R Z5447 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6542 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3759,Z7264,Z261⟩,⟨Z1142,Z4823,Z1142,Z1142⟩,⟨(R u118 Z1958 118),Z5960,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2849 127),Z6725,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R Z7573 u92 92),(R u65 Z452 65)⟩,⟨Z1323,(R Z5165 u106 106),Z1323,Z1323⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨Z3085,Z6829,Z3085,Z3085⟩⟩,⟨⟨Z695,(R Z4302 u86 86),(R Z7750 u104 104),Z695⟩,⟨Z1506,(R Z5301 u84 84),Z1506,Z1506⟩,⟨(R u48 Z2349 48),Z6290,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3260 127),Z6987,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7173,(R u65 Z63 65)⟩,⟨Z935,(R Z4622 u106 106),Z935,Z935⟩,⟨(R u36 Z1827 36),Z5557,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2657 36),Z6590,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z295,Z3831,Z7304,Z295⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5062 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z6006,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6744,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R (R Z7636 u92 92) u104 104),(R u15 Z531 15)⟩,⟨Z1355,(R (R Z5202 u84 84) u86 86),Z1355,Z1355⟩,⟨(R Z2212 u47 47),Z6166,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3114,(R Z6856 u104 104),Z3114,Z3114⟩⟩,⟨⟨Z719,(R Z4344 u106 106),(R Z7781 u104 104),Z719⟩,⟨(R u126 Z1542 126),(R Z5337 u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7019 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z7215 u92 92),(R u65 Z116 65)⟩,⟨Z985,Z4684,Z985,Z985⟩,⟨Z1881,Z5623,Z1881,Z1881⟩,⟨Z2700,(R Z6638 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7353,(R u79 Z343 79)⟩,⟨Z1265,(R Z5086 u86 86),Z1265,Z1265⟩,⟨(R u48 Z2045 48),Z6050,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2961,Z6768,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z609 76),(R Z4218 u84 84),(R (R Z7668 u92 92) u104 104),(R u76 Z609 76)⟩,⟨Z1399,(R Z5233 u84 84),Z1399,Z1399⟩,⟨Z2245,Z6204,Z2245,Z2245⟩,⟨(R u127 Z3166 127),Z6884,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4414,(R Z7827 u104 104),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z5366 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6452 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7056 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3688,(R Z7237 u92 92),(R u1 Z200 1)⟩,⟨Z1064,(R Z4775 u84 84),Z1064,Z1064⟩,⟨Z1925,Z5793,Z1925,Z1925⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6686,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4008,(R Z7423 u92 92),(R u88 Z396 88)⟩,⟨Z1298,Z5129,Z1298,Z1298⟩,⟨Z2109,Z6084,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6809,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4260 u86 86),Z7708,(R u79 Z658 79)⟩,⟨Z1479,(R Z5263 u84 84),Z1479,Z1479⟩,⟨(R Z2317 u47 47),(R Z6248 u92 92),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3237 63),Z6921,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4480,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1737,(R (R Z5401 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R Z6492 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7108 u92 92),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32086 ok32086)
