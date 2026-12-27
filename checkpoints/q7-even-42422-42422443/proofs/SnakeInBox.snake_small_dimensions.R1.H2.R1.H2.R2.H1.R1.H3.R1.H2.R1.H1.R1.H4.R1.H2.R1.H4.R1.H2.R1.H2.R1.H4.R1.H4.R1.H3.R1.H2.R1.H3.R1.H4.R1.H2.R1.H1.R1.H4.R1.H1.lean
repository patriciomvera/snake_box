import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s32510 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326245) (lf 9002956945263654748180) (lf 155653)) (node (lf 1368103) (lf 8855121781696298680336) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 1135009369000722484) (lf 581641) (lf 581641)) (node (lf 15906726091) (lf 882808887433527356) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3277145) (lf 8707709970787567370278) (lf 1138699)) (node (lf 1581231) (lf 9298167898639304491024) (lf 1581231) (lf 1581231)) (node (lf 102158438020456222074355730) (lf 981886979388637242) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 6567779555349635563528) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 89619861962768) (lf 8707773031077955321912) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1134990677303197720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1008926169741606996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 6936642381429482881036) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1135007172595253302) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 981897974504865820) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1098983321835044876) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 8117477196528920117260) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3326259) (lf 8117333094534983532580) (lf 1597587)) (node (lf 1908903) (lf 9150368766067990708240) (lf 1908903) (lf 1908903)) (node (lf 1053962173398212802) (lf 113255335444532) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389501005) (lf 1044942878508122180) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143932939) (lf 3539297) (lf 9002839863767970807850) (lf 42333143932939)) (node (lf 92487031301390908245950482) (lf 6862972505321892069400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 1080969471202066496) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 8560054936911655288840) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83417800140907063963435012) (lf 1080953530968047640) (lf 7453376421863937851452) (lf 83417800140907063963435012)) (node (lf 12953526455) (lf 9150566928849641881624) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 860264503768612872) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 8560027917512914272268) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 1008911880586788928) (lf 270351) (lf 270351)) (node (lf 1581247) (lf 1135039055815114780) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1044940126843371540) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 7305649324896429572116) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 8117396144929766834212) (lf 13221568645)) (node (lf 58827831894059) (lf 9150404794865009737744) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124496039062568972) (lf 1135043453861691444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194319) (lf 1044950569250971730) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3277173) (lf 8707691962986127622194) (lf 5301739535)) (node (lf 29140480991253) (lf 1008889885857579032) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1080977167783411788) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7231970428395444469768) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 123156241842204) (lf 8707773037675025088580) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 5100699676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 1044909887320743944) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 8560090967907697573900) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 8043645202929371578414) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1062939679261450276) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 9002893903664964468772) (lf 13355786375)) (node (lf 7315365925) (lf 1134986279256686608) (lf 7315365925) (lf 7315365925)) (node (lf 15101190289) (lf 1008906378532257846) (lf 15101190289) (lf 15101190289)) (node (lf 132507192107241) (lf 7453115184498247565320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 7231970454783723536440) (lf 1224996691971784716)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 712729) (lf 1117015860944044108) (lf 712729) (lf 712729)) (node (lf 8121131065) (lf 9002902895471056437256) (lf 8121131065) (lf 8121131065))) (node (node (lf 101715094462601) (lf 1116988376039227438) (lf 8707809069770579001418) (lf 101715094462601)) (node (lf 1548349) (lf 105558217064476) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 828739303625916428) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 8117414146134136815628) (lf 1056887) (lf 1056887))) (node (node (lf 15100813465) (lf 1008926176385433690) (lf 15100813465) (lf 15100813465)) (node (lf 125357547602052) (lf 9150593962542034059310) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 882810541734133802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 7305793440084505690132) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8707908119275567382548) (lf 1106053)) (node (lf 10847144907794593103878) (lf 819734300642738192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7046995977) (lf 963875879145439284) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 990896933999181884) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3440987) (lf 9003074048749571244070) (lf 5033517067)) (node (lf 1581201) (lf 83566373601304) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 105558754033728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 7305649318299359805448) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 8707854095871248138296) (lf 14161207443)) (node (lf 1515577) (lf 9150512885654113337368) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1117015860944044116) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266875) (lf 8559955859918876213260) (lf 8255266875) (lf 8255266875))) (node (node (lf 981886983751221386) (lf 1008908582051905594) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107741) (lf 131948912214044) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 747678908379611156) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 8560235083095773691916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 6789203550022498926628) (lf 1409359877)) (node (lf 1908901) (lf 864770297587728400) (lf 1908901) (lf 1908901)) (node (lf 51132458688581) (lf 123151745450036) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 1098986074036666436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932933) (lf 3309923) (lf 8707709972986590625834) (lf 42333143932933)) (node (lf 837769598262853778) (lf 783709903683698712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 9150548936441364922432) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582258228) (lf 7231925392399170682888) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371656237060) (lf 95668450738204) (lf 8707854098070271393852) (lf 83418980840616371656237060)) (node (lf 16711622839) (lf 9150666008041444212760) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 738665112055087112) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 6567806579146423091212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778267) (lf 1116998271643877440) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 95663149187118) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 9002749779680795328532) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 7231970443788607258660) (lf 11074183301)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322848423038629232654) (lf 864791189114060854) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 1062977068226936936) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3375481) (lf 8117414167024857743410) (lf 9731956871)) (node (lf 33538930286613) (lf 7084369463003828371480) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 123151745450060) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130791) (lf 8707709954294892953608) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 138549404860444) (lf 9002956971651933814852) (lf 12282159239)) (node (lf 103916399583387) (lf 136347495333916) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983244) (lf 1098953083654496264) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224522429) (lf 7231952416195958210572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214830105) (lf 123156241842260) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 95663149383726) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 860290894061338662) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8707664924895688933396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8560199067492894195748) (lf 13355901063)) (node (lf 1351139265865924620) (lf 9298086833846011674640) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15034073232) (lf 9150666024534118629430) (lf 15034073232) (lf 15034073232)) (node (lf 16175194345) (lf 9002641686692668473352) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3539327) (lf 8707709980683172020280) (lf 1187983)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256153) (lf 1135043453861691468) (lf 6510256153) (lf 6510256153)) (node (lf 136905775554793) (lf 8707809033486695284744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715631349897) (lf 105564055535668) (lf 9003074068540780544074) (lf 101715631349897)) (node (lf 68723839311931) (lf 1008911876090232860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 891817738975625228) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 7305793435686459179020) (lf 1007727) (lf 1007727))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 5302181895) (lf 837769590141796404) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803303) (lf 860290894866645042) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 8560172037099036901396) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 6567788577942053109796) (lf 1597573)) (node (lf 12282290311) (lf 1008885487810871312) (lf 12282290311) (lf 12282290311)) (node (lf 50033081278475) (lf 1116998268757737524) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 891820491177246788) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3244381) (lf 9002812842170206535722) (lf 13624254603)) (node (lf 1466419) (lf 83568521084952) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 1080969471202000960) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 8707601867903835865096) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 89620398637080) (lf 9003074058645175894072) (lf 1220629)) (node (lf 35737953558553) (lf 1080947480969510936) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 8855446079352376918102) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 6272631652368769122316) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 107215269232704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 1008923970718318620) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925315) (lf 882810540257738772) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 8707908114877520871436) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 7453286336677250744356) (lf 2483134469)) (node (lf 1515657) (lf 1008885487811067920) (lf 1515657) (lf 1515657)) (node (lf 51132458688525) (lf 1008923970718318644) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 1044943978019749958) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79174300680324) (lf 3285391) (lf 8707746001783609655338) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 9297942723055982067736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 9298167925027583557696) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 9002812823478508863496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83572884127876) (lf 105564055535644) (lf 7453376426261984362564) (lf 83572884127876)) (node (lf 136902151184537) (lf 864786790262095900) (lf 136902151184537) (lf 136902151184537)) (node (lf 51133398229021) (lf 882810539452432392) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 7305676342096147333132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614215221262) (lf 5637767203) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 6863008546213539004462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 860288694903832612) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 9002758786880050085908) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3293509) (lf 8707709969688055742500) (lf 1105927)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 8855301946572114755638) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 1099008059235991647) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3187075) (lf 8560172053591711318066) (lf 11745222791)) (node (lf 64325255864341) (lf 7896026202248525037592) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272597) (lf 981902372551442508) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 7748515291257270468616) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 864786796906020910) (lf 8707908145663846449220) (lf 1253401)) (node (lf 138001260109995) (lf 100061195714588) (lf 138001260109995) (lf 138001260109995)) (node (lf 15034196186) (lf 738667311078342668) (lf 15034196186) (lf 15034196186)) (node (lf 139104127525053) (lf 8117396131735627300876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797329) (lf 138549404860500) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 1135002771931103278) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 945860936248999974) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 7748461254658811691028) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1677795335) (lf 3490127) (lf 8560280132286187012132) (lf 1677795335)) (node (lf 61026049810471) (lf 1080943082922999824) (lf 61026049810471) (lf 61026049810471)) (node (lf 16107962512) (lf 8265006138411358617658) (lf 16107962512) (lf 16107962512)) (node (lf 17248952557) (lf 6936642379230459625480) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187981) (lf 131952334995523) (lf 7748515317645549535288) (lf 1187981)) (node (lf 101717107957927) (lf 9298023787849274884120) (lf 101717107957927) (lf 101717107957927)) (node (lf 991329) (lf 1080977167783460942) (lf 991329) (lf 991329)) (node (lf 141303956283577) (lf 9003001974662858768392) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828746454143238280) (lf 123156241842228) (lf 9003074072938827055186) (lf 828746454143238280)) (node (lf 4094124061) (lf 117653516156956) (lf 4094124061) (lf 4094124061)) (node (lf 15101304993) (lf 945860934504169484) (lf 15101304993) (lf 15101304993)) (node (lf 115457138689183988937637950) (lf 8560172032700990390284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1351843) (lf 684626310076760080) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442498) (lf 963870381587218484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712081641) (lf 1062954527366152242) (lf 16712081641) (lf 16712081641)) (node (lf 3408159) (lf 9002902902068126203924) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 6789167521225479897124) (lf 1204363)) (node (lf 11208532105) (lf 7084333429808762830864) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233316286277107722) (lf 123151745384500) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 945863686705791044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3408225) (lf 7748461266753439596586) (lf 13624369291)) (node (lf 63225878470707) (lf 1116976278524887064) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 9150512907644345892928) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 6789167505832317108232) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 107212584943640) (lf 8117450201319434911804) (lf 46731190542357)) (node (lf 66524816023605) (lf 8855401009271242670104) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 9150593986731289870426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 7231862344203410636812) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 107215269298240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1080987063388209180) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 909808494965243924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 6567779561946705330196) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 6936804524210208047140) (lf 4630814725)) (node (lf 1044936279761125512) (lf 7084369458605781860368) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551661581) (lf 1117015860944044084) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991))) (node (node (lf 9664831620) (lf 3482023) (lf 9003074050948594499626) (lf 9664831620)) (node (lf 64325255864371) (lf 83567984410648) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 113255335444556) (lf 1761367) (lf 1761367)) (node (lf 138555110105330) (lf 8117396129536604045320) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3691192343) (lf 10939432988) (lf 9002902928456405270596) (lf 3691192343)) (node (lf 33539064487979) (lf 1116988373152940060) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 909801897895477256) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 8707628891700623392780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564833) (lf 123156241842252) (lf 1564833) (lf 1564833)) (node (lf 12953559201) (lf 7084387489496965791790) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 891802892548751396) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 7748515306650433257508) (lf 4765048839)) (node (lf 4093992973) (lf 79170474967056) (lf 4093992973) (lf 4093992973)) (node (lf 16040714383) (lf 1116992771199696950) (lf 16040714383) (lf 16040714383)) (node (lf 1657386792662171752) (lf 6789032397843495747592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 3416479) (lf 8560280139982768406578) (lf 1187857)) (node (lf 64324987297813) (lf 9297978751853001097240) (lf 64324987297813) (lf 64324987297813)) (node (lf 794711) (lf 1135024762163740748) (lf 794711) (lf 794711)) (node (lf 9150697582724241866934) (lf 9002893888271801679880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825410057) (lf 963865988708352046) (lf 8707809067571555745862) (lf 3825410057)) (node (lf 9224227824150620029098) (lf 102260219002908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16913268957) (lf 765688908842614796) (lf 16913268957) (lf 16913268957)) (node (lf 9445872513899808129212) (lf 7231970430594467725324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509830161) (lf 1117010368419266646) (lf 6509830161) (lf 6509830161)) (node (lf 15302435010) (lf 1008901980485746734) (lf 15302435010) (lf 15302435010)) (node (lf 16040911015) (lf 1098983323579875366) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 7231970434992514236436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268778631) (lf 3227987) (lf 6936741474914936373286) (lf 10268778631)) (node (lf 11745452175) (lf 8265105194513416765456) (lf 11745452175) (lf 11745452175)) (node (lf 50033483997203) (lf 963872580610654266) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974505) (lf 8559955857719852957704) (lf 1974505) (lf 1974505))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 9002893914660080746552) (lf 3422724115)) (node (lf 100617327796375) (lf 981868287690899480) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449786155032) (lf 981902372551442516) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1153058410315284664) (lf 6051198665889813790732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 136347495530524) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 1044940126306500620) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 7748524300655548481548) (lf 2105535) (lf 2105535))) (node (node (lf 1351717) (lf 684626313297985552) (lf 1351717) (lf 1351717)) (node (lf 581701) (lf 1135007169977434164) (lf 581701) (lf 581701)) (node (lf 7315742763) (lf 909828286174543928) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 8707773011286746021908) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8560280123490093989908) (lf 155655)) (node (lf 30239724199943) (lf 9150269686876188377104) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047012361) (lf 105558217064500) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 909832140706365500) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3342681) (lf 7748515307749944885286) (lf 2885787659)) (node (lf 1433745) (lf 9150666003643397701648) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 1008908577555513402) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 6789140484234552836104) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 8117513249515194957880) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 927825091759816728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1080983764853276756) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7231790286609372577804) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 4094074909) (lf 117653516222492) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1098955282677751820) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 8560199054298754662412) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 8560054952304818077732) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 9297942718657935556624) (lf 15637733513) (lf 15637733513)) (node (lf 981897982089117834) (lf 1117005965339246644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946296333) (lf 3162467) (lf 7231970447087142141994) (lf 1946296333)) (node (lf 92487031319405306755432466) (lf 7084333434206809341976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 1116998268757901376) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 8707628889501600137224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237074) (lf 1116982327987077144) (lf 8560181066288524214332) (lf 83418980840616371656237074)) (node (lf 106115288719513) (lf 8855446045267516456984) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555817037) (lf 630578720997998600) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 8707601870102859120652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1008913531800387648) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 1135043453861691420) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 1044916484390510612) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 7748371182666264117268) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 102816082649227) (lf 7084387473004291375120) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285601153036) (lf 837769591886659638) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194287) (lf 1062964968028889170) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 3309941) (lf 9002839868166017318962) (lf 3154239499)) (node (lf 64324987412517) (lf 1080947480969248792) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 1117005965339246668) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147447) (lf 7305757404690416893960) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 123158389325852) (lf 9002920942854914785348) (lf 14429659287)) (node (lf 103916399648939) (lf 5637570588) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 1062954524547579912) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 8707664920497642422284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1098968476817285156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 7305712375291212873748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 7315169293) (lf 927820693713305616) (lf 7315169293) (lf 7315169293)) (node (lf 16174932113) (lf 1080963973643927606) (lf 16174932113) (lf 16174932113)) (node (lf 16175194349) (lf 8117197971152999383048) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 7305757431078695960632) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 864774696439644184) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 1135030259721961548) (lf 8120885273) (lf 8120885273)) (node (lf 70926621024313) (lf 8117477194329896861704) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88520954912905) (lf 1135002774548742190) (lf 9002956974950468698186) (lf 88520954912905)) (node (lf 35738222026805) (lf 105558753935388) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 860290892316508172) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 8560136003903971360780) (lf 1056879) (lf 1056879))) (node (node (lf 12953329809) (lf 1080983768276009050) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 882798991828877354) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 7453367392674450538516) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9003056024455457079316) (lf 1138821)) (node (lf 10847144912192639614982) (lf 864770297587531792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 860169) (lf 981890277923356724) (lf 860169) (lf 860169)) (node (lf 16846250155) (lf 1044940129527726140) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3490139) (lf 6789203553321033809962) (lf 9597722763)) (node (lf 1974465) (lf 819738698689249304) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 963875879145537600) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 7453223270889304653832) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 9003002001051137835064) (lf 12013756563)) (node (lf 35737953558581) (lf 963853888913047576) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 1117024657037197396) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 136347495596060) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 860280997248581652) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 9002956940865608237068) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 6936777502612443775012) (lf 2483101701)) (node (lf 12416491657) (lf 79169937899536) (lf 12416491657) (lf 12416491657)) (node (lf 59928551710789) (lf 131948912214068) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 1098986069003329604) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5167620109) (lf 3342691) (lf 9002857878166480322602) (lf 5167620109)) (node (lf 1089973376620322978) (lf 8264925054926368129048) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433477) (lf 9150566950839874437184) (lf 7852433477) (lf 7852433477)) (node (lf 112434528969722038816768052) (lf 7305712368694143107080) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83572884127876) (lf 10939170844) (lf 8707908141265799938108) (lf 83572884127876)) (node (lf 136901614297241) (lf 9298239960631389061144) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 860278797419986952) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 6789167508031340363788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 1135012670153392192) (lf 188431) (lf 188431)) (node (lf 11806208975238779568160) (lf 1008901980485484590) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 860278799299035172) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 6936723450620822208532) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 7305757420083579682852) (lf 13221666949)) (node (lf 1053944579064422562) (lf 864770298930003984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339945998) (lf 7600923349557583544374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 1062977062656868447) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3424633) (lf 9002857882564526833714) (lf 13892722831)) (node (lf 64325524332597) (lf 819738700165857304) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 131948912214092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130775) (lf 9002857859474782650376) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 95668450787374) (lf 8560280149878373056580) (lf 14429642887)) (node (lf 138001394393259) (lf 138546787024924) (lf 138001394393259) (lf 138001394393259)) (node (lf 105180088500219139439820828) (lf 860268902083624972) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 7305739392490930634764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830097) (lf 123158389325908) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 1008901980485681198) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 882810541465698342) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 8707773020082839044132) (lf 13356032135)) (node (lf 1351139265865875468) (lf 963849490866536464) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 16107815056) (lf 9298276005921082507318) (lf 16107815056) (lf 16107815056)) (node (lf 1974511) (lf 6051198663690790535176) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 89619861889040) (lf 9002857885863061717048) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991317) (lf 963883575726997582) (lf 991317) (lf 991317)) (node (lf 136905775554745) (lf 9002956938666584981512) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6789122479188201341064) (lf 10939367476) (lf 9003002015344788996178) (lf 6789122479188201341064)) (node (lf 4094124085) (lf 1116998268757737500) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 891789698409218060) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 7453367388276404027404) (lf 1007711) (lf 1007711))) (node (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 5839052807) (lf 864791188308672564) (lf 5839052807) (lf 5839052807)) (node (lf 16712016103) (lf 882810542271004722) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 8707745989688981749780) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 6936723459416915230756) (lf 1138823)) (node (lf 15503646887) (lf 1116971880478375952) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918146) (lf 1135012667535654964) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 891820484734795844) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 3277149) (lf 6936804527508742930474) (lf 11476787339)) (node (lf 32439284441139) (lf 963853888912588824) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933445) (lf 1116998268757835840) (lf 5704933445) (lf 5704933445)) (node (lf 16846315731) (lf 9002749773083725561864) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 864780748853870616) (lf 7305793462074738245692) (lf 15944596496403)) (node (lf 66524816023607) (lf 1116976278525345816) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855771) (lf 9150593984532266614870) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 6567779557548658819084) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 927847087293972544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551351550138) (lf 1008926169741606940) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 9003056020057410568204) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 8560090981101837107236) (lf 4630618117)) (node (lf 1908921) (lf 1080943082922737680) (lf 1908921) (lf 1908921)) (node (lf 59928551710733) (lf 1080981565829988404) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3375473) (lf 8560181056392919564330) (lf 79174300680324)) (node (lf 33538930286643) (lf 819738698689445912) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 9150666030031676768320) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 6936804508817045258248) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10000416900) (lf 107215269134364) (lf 8117459212916736180292) (lf 10000416900)) (node (lf 16711622809) (lf 95662612267036) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 882780300131205128) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 7453250294686092181516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 13086916684) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 7084369475098456277038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 860290893927120932) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 6567806583544469602324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9002857874867945439268) (lf 2617319431)) (node (lf 4093992997) (lf 9150449830861283524624) (lf 4093992997) (lf 4093992997)) (node (lf 13893197967) (lf 9150449851752004452406) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 5460866824533992112136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3219847) (lf 9002893911361545863218) (lf 13892706439)) (node (lf 33538661720085) (lf 8264961083723387158552) (lf 33538661720085) (lf 33538661720085)) (node (lf 712789) (lf 1008923970718318668) (lf 712789) (lf 712789)) (node (lf 16577781975) (lf 8117450172732132589576) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 878307492130979886) (lf 9003056050843736145988) (lf 31337759285257)) (node (lf 138001260109979) (lf 1116992771199516700) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553499295962) (lf 860278797688422412) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513900345131228) (lf 8560117989505461846028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346521) (lf 981902379597906006) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 927837186387722286) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 990896932522786854) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3539279) (lf 8707908128071660404772) (lf 1677860873)) (node (lf 11142328850567594852366) (lf 1116971880478834704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 7231790284410349322248) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187977) (lf 89619861569552) (lf 8117450199120411656248) (lf 1187977)) (node (lf 101717107957911) (lf 927825091357147160) (lf 101717107957911) (lf 101717107957911)) (node (lf 794649) (lf 1135020364117213262) (lf 794649) (lf 794649)) (node (lf 141303956185273) (lf 8707908112678497615880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302635278472) (lf 131952334995508) (lf 8707908158857985982556) (lf 828750302635278472)) (node (lf 8389107771) (lf 119852807847964) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 945832893937762316) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 8707745985290935238668) (lf 2105595) (lf 2105595))) (node (node (lf 1368227) (lf 684626311687372816) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 1008906378532012084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 860290895269298232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 7748542319452104507412) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 6936741473815424745508) (lf 1335435)) (node (lf 15637733541) (lf 783705505100316688) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 131948912148532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389533805) (lf 945863680263340100) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 3473761) (lf 8117396148228301717546) (lf 13624500363)) (node (lf 63225878437907) (lf 1134990677302804504) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045651) (lf 963875879145603136) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415221) (lf 6936741458422261956616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801155093) (lf 963859940656201752) (lf 8560172059089269456956) (lf 46732801155093)) (node (lf 66524279119897) (lf 9150548914451132366872) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 9150666047623862812768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 7305649320498383061004) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 963875884313002048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1117015860944044060) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 6789140490831622602772) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 7231952429390097743908) (lf 9463472261)) (node (lf 1400875) (lf 819734302119346192) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1135030259721961524) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1044946171204460618) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3506545) (lf 6936804531906789441586) (lf 1171471)) (node (lf 33538661834789) (lf 83568521281560) (lf 33538661834789) (lf 33538661834789)) (node (lf 5839151175) (lf 963883575726948428) (lf 5839151175) (lf 5839151175)) (node (lf 136355885498596) (lf 8560117987306438590472) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5838921751) (lf 13086916636) (lf 7748542345840383574084) (lf 5838921751)) (node (lf 32439015923739) (lf 100059182432284) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 945830694914506760) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180221) (lf 9002776796880513089548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269911) (lf 131952334995532) (lf 1269911) (lf 1269911)) (node (lf 17248559293) (lf 837765193840148526) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 909817291058266148) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 9002776801278559600660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 8117450188125295378468) (lf 9597689991)) (node (lf 7315365931) (lf 963849490866470928) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 9150512902146787754038) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 6936606350433440595976) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 8707908135768241799218) (lf 10035172900632860393480)) (node (lf 93091568025198314593337380) (lf 837753098675372056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967255) (lf 1008926169741606988) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 7748524298456525225992) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 981880387217866798) (lf 8560280150977884684358) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 1008908577555300380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 860285394758287372) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 7305757406889440149516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092321) (lf 1135024766928781398) (lf 6510092321) (lf 6510092321)) (node (lf 13222035588) (lf 1080959575597416494) (lf 13222035588) (lf 13222035588)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 8560136008302017871892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10268778629) (lf 3277139) (lf 6936804525309719674918) (lf 10268778629)) (node (lf 16040452267) (lf 9150548910053085855760) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 1008908577555447866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105585) (lf 8707529810309797806088) (lf 2105585) (lf 2105585))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 8560181064089500958776) (lf 5570207763)) (node (lf 135801968418983) (lf 1008889885857775640) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1008923970718318676) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 6272559594774731063308) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107144219) (lf 100066497495094) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 138546787221532) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 1044912086343999500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 8560181039900245147660) (lf 2056439) (lf 2056439))) (node (node (lf 10773348927598900822020) (lf 684626313834856464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047012421) (lf 864793387331960884) (lf 7047012421) (lf 7047012421)) (node (lf 7181262891) (lf 1044940129259290680) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 8117513229723985657876) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 8707854076080038838292) (lf 155659)) (node (lf 56628540203047) (lf 9297843639466133225488) (lf 56628540203047) (lf 56628540203047)) (node (lf 860229) (lf 927847081589604404) (lf 860229) (lf 860229)) (node (lf 16040943819) (lf 909830485197799484) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3359067) (lf 9002893904764476096550) (lf 5033271307)) (node (lf 1974447) (lf 9298275985030361579536) (lf 1974447) (lf 1974447)) (node (lf 120410953375891) (lf 1080966172667183162) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 6936714436824497684488) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 89619862028304) (lf 9002956965054864048184) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8265069170114444247064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 1117012562409111636) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 7453151215494289850380) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 878307492936286266) (lf 14698111115) (lf 14698111115)) (node (lf 8389107765) (lf 119852807913500) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 738671709124853780) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 8707773006888699510796) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8707628904894762926116) (lf 1089541)) (node (lf 1515685) (lf 819734300642934800) (lf 1515685) (lf 1515685)) (node (lf 1053955576127045770) (lf 117653516222516) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 1062957277017636932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 3195235) (lf 8117414162626811232298) (lf 42333143965709)) (node (lf 102816619585683) (lf 783709903146827800) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820741) (lf 1135012667535818816) (lf 6241820741) (lf 6241820741)) (node (lf 112434676557187077582389332) (lf 6789203534629336137736) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840614172431630340) (lf 1116999920173121560) (lf 7748542341442337062972) (lf 83418980840614172431630340)) (node (lf 136902151184567) (lf 9150593950447406153752) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 666607518017028104) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 9002749775282748817420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 819750793317351470) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1062954525352886292) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 8560027921910960783380) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 8707691955289546227748) (lf 11074117765)) (node (lf 129205167055019) (lf 837748701165731856) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285601103884) (lf 8043618185729653817398) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3342709) (lf 7231970451485188653106) (lf 5301985295)) (node (lf 64324987412501) (lf 1116976278525083672) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 117653516222540) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7453331357280361742344) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 131952334995484) (lf 8117513256112264724548) (lf 12282159251)) (node (lf 103916399648923) (lf 123151745187868) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 1062924286098661384) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 9002812825677532119052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564823) (lf 117660831105108) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 9150449847353957941294) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7748434233061047418900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 8707755005684329529380) (lf 13355835527)) (node (lf 7315365901) (lf 8043708236831480463376) (lf 7315365901) (lf 7315365901)) (node (lf 16175079569) (lf 1116992771199762486) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 8559919828922833928200) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 8117414170323392626744) (lf 1224996691971768328)) (node (lf 31339772796951) (lf 7600923333064909127704) (lf 31339772796951) (lf 31339772796951)) (node (lf 794709) (lf 1117024657037197388) (lf 794709) (lf 794709)) (node (lf 8121032761) (lf 8560199052099731406856) (lf 8121032761) (lf 8121032761))) (node (node (lf 101715631349909) (lf 100066497314868) (lf 8707854105766852788298) (lf 101715631349909)) (node (lf 4362575931) (lf 963875879145439260) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8707709956493916209164) (lf 1056863) (lf 1056863))) (node (node (lf 15100813457) (lf 1135026963804553306) (lf 15100813457) (lf 15100813457)) (node (lf 5839118407) (lf 9150666020136072118318) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 1044940128319766570) (lf 8121098345) (lf 8121098345)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9003074038853966594068) (lf 1204357)) (node (lf 12282355879) (lf 79169937702928) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 1008911876090232884) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1062954528037240892) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3539291) (lf 6936777505910978658346) (lf 10403029131)) (node (lf 1974417) (lf 864774695634042904) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 981890277923455040) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 8117306057544056471560) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 8707908139066776682552) (lf 14161240211)) (node (lf 31339772813337) (lf 981868287690965016) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139035) (lf 1135039055815114836) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 51129237020685) (lf 51129237020685)) (node (lf 12886450362) (lf 138546787287068) (lf 12886450362) (lf 12886450362)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 8560280119092047478796) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 7231925407792333471780) (lf 4630585349)) (node (lf 15637880997) (lf 79170474770448) (lf 15637880997) (lf 15637880997)) (node (lf 42336231399437) (lf 136347495596084) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 945864779774967878) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 7305793452179133595690) (lf 81000833945388945089052676)) (node (lf 1089971177395601554) (lf 8855220865286147522584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704818709) (lf 8855446067257749012544) (lf 5704818709) (lf 5704818709)) (node (lf 112434676543674628493180980) (lf 8117369107938839773192) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83572884127876) (lf 100066497314844) (lf 9003056046445689634876) (lf 83572884127876)) (node (lf 12953526425) (lf 9298275989428408090648) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 860280996443275272) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 6936741460621285212172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778263) (lf 1135014321366990912) (lf 778263) (lf 778263)) (node (lf 11806492703664705601592) (lf 1116988373152989230) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 765702102982148132) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 7231871355800711905300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 8117414159328276348964) (lf 13221798021)) (node (lf 1053937981793255562) (lf 7896071233846752313360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339913230) (lf 864791189650931766) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1099005865245966440) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3449251) (lf 7305793456577180106802) (lf 11745222795)) (node (lf 31339638464533) (lf 7600878297068635340824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 136347495596108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 8707854102468317904964) (lf 14429905047)) (node (lf 138001394393243) (lf 864791188308672540) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726917660) (lf 666609717040283660) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664527037) (lf 7453313345080875483148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346525) (lf 131952334995540) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 1080959575597350958) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 882796792805621798) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 6936804515414115024916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 8560235096289913225252) (lf 7305658333200028598407)) (node (lf 1433647) (lf 981863889644453904) (lf 1433647) (lf 1433647)) (node (lf 131956429406352) (lf 864793388137316410) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 6567707497755597504520) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 10939293724) (lf 7305793459875714990136) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8855301930079440338968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696345) (lf 981897974504915022) (lf 696345) (lf 696345)) (node (lf 136905775456441) (lf 8560280116893024223240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720660063086346376) (lf 5637570595) (lf 8707908153360427843666) (lf 720660063086346376)) (node (lf 33539064504349) (lf 1135012667535654940) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 909832137485139980) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 7748515293456293724172) (lf 974959) (lf 974959))) (node (node (lf 319523) (lf 1135039058432458864) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 100060658843700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 882803389875388466) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 8707610890496253411364) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1134986279256293392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 5637767220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389501035) (lf 909834889686761540) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624270987) (lf 3318163) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 32439150206995) (lf 1008889885857382424) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852433491) (lf 1135012667535753280) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465171) (lf 89620398833688) (lf 7453367414664683094076) (lf 29139004465171)) (node (lf 66524279136281) (lf 1134990677303263256) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 6789140486433576091660) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 927848738507571264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16912982202) (lf 1080983764853276700) (lf 16912982202) (lf 16912982202)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 9003074034455920082956) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 8707664933691781955620) (lf 2483200005)) (node (lf 1908873) (lf 1116971880478572560) (lf 1908873) (lf 1908873)) (node (lf 59929625468997) (lf 1117012562409111604) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1062958370959122502) (lf 7584211051) (lf 7584211051))) (node (node (lf 9664831626) (lf 3408241) (lf 8707755008982864412714) (lf 9664831626)) (node (lf 31339638579237) (lf 837753097467363352) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 9298239982621621616704) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 7231952413996934955016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10201768068) (lf 10939367452) (lf 8560181070686570725444) (lf 10201768068)) (node (lf 1116998273120780440) (lf 95663149137948) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555767885) (lf 891817738707189768) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245789) (lf 8117333081340843999244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 117660831105100) (lf 1319063) (lf 1319063)) (node (lf 12953559225) (lf 819750795330633774) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 882810541331480612) (lf 15638241477) (lf 15638241477)) (node (lf 9482761497348356702400) (lf 6789167512429386874900) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 7305793448880598712356) (lf 2617368583)) (node (lf 2885984269) (lf 9298023783451228373008) (lf 2885984269) (lf 2885984269)) (node (lf 16040714439) (lf 9298023804341949300790) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 6051162634893771505672) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3375485) (lf 9002902918560800620594) (lf 13892968591)) (node (lf 64325524299813) (lf 8855256894083166552088) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120885333) (lf 1080981565829988428) (lf 8120885333) (lf 8120885333)) (node (lf 16577781943) (lf 8560172030501967134728) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 95668450983982) (lf 9003074065242245660740) (lf 1677893641)) (node (lf 138001260044443) (lf 864793387331960860) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553499295962) (lf 747674510333100044) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513900345131196) (lf 8707691942095406694412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830169) (lf 1008923977362178134) (lf 6509830169) (lf 6509830169)) (node (lf 5704884293) (lf 963865983540953134) (lf 5704884293) (lf 5704884293)) (node (lf 15638257863) (lf 1044940128051331110) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3162451) (lf 9003056033251550101540) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 1134986279256752144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 9298023806540972556346) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974509) (lf 7305577260705321746440) (lf 1974509) (lf 1974509))) (node (node (lf 1319057) (lf 783715955024183312) (lf 8560172056890246201400) (lf 1319057)) (node (lf 135802102669491) (lf 83568521478168) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967193) (lf 9298122896727891165262) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284712) (lf 9003056017858387312648) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635262088) (lf 138549404860468) (lf 9003056064037875679324) (lf 828750302635262088)) (node (lf 68723570860061) (lf 123151745384476) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 990896930777956364) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 9002893890470824935436) (lf 2105591) (lf 2105591))) (node (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1080963973643681844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 882810542673657912) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 8117477200926966628372) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 7231889378995314442276) (lf 1597579)) (node (lf 1515687) (lf 783705505637187600) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 136347495530548) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 990899682979577924) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 8560118005998136262698) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 783709901536215064) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995624981) (lf 981890277923520576) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 7231889363602151653384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465157) (lf 963877532842246168) (lf 8707746011679214305340) (lf 29139004465157)) (node (lf 66524816023577) (lf 8265123213309972791320) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 9298240000213807661152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 7453223273088327909388) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 981890282822516800) (lf 270363) (lf 270363)) (node (lf 516151) (lf 1135030259721961500) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 990896931314827284) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 6936714443421567451156) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7305739405685070168100) (lf 10000343173)) (node (lf 3959808043) (lf 819734302656217104) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 1117024657037197364) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194347) (lf 1062960575552520266) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3539313) (lf 7231952437086679138354) (lf 1140973579)) (node (lf 33538661834773) (lf 963853888912785432) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 981897974504865868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138554908754148) (lf 8707691939896383438856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10268893331) (lf 117660831105052) (lf 8117477227315245695044) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 102258474123292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555702301) (lf 990866691188293640) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067049149) (lf 6789203536828359393292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269903) (lf 136350381572172) (lf 1269903) (lf 1269903)) (node (lf 12953526433) (lf 864786791067549742) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 990882084351082532) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 6789203541226405904404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 7315218445) (lf 1008885487811264528) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 963870381587464246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 7231754255613330292744) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 9003056040948131495986) (lf 10035172900632860393480)) (node (lf 93091568025198314593337364) (lf 837753099212242968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 1117012562409111628) (lf 6510272537) (lf 6510272537)) (node (lf 8121131113) (lf 8560181037701221892104) (lf 8121131113) (lf 8121131113))) (node (node (lf 84122774184073) (lf 1008901984982138926) (lf 8707854103567829532742) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 1116994970222805020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 828739301478432780) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 7453331359479384997900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10805780625) (lf 1008926169741606947) (lf 10805780625) (lf 10805780625)) (node (lf 125357547602052) (lf 1116988373153251374) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 8707709960891962720276) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268844169) (lf 3342675) (lf 7231970444888118886438) (lf 10268844169)) (node (lf 96218744414351) (lf 8265123208911926280208) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1116994970222952506) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 9002677715489687502856) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 8707755016679445807160) (lf 5570453523)) (node (lf 135801968320663) (lf 1080947480969445400) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 1080981565829988436) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 6567707499954620760076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107389979) (lf 1008906383028650038) (lf 6107389979) (lf 6107389979)) (node (lf 4362575901) (lf 113255335444508) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 1062954524816015372) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 8707754992490189996044) (lf 2056431) (lf 2056431))) (node (node (lf 15369281669) (lf 7895891089861657165840) (lf 15369281669) (lf 15369281669)) (node (lf 4765294601) (lf 102260219002932) (lf 4765294601) (lf 4765294601)) (node (lf 16040960235) (lf 1098983324787834936) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 8560235087493820203028) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 9003001981259928535060) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 79168327090192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565257) (lf 105558753935412) (lf 565257) (lf 565257)) (node (lf 16040943787) (lf 945860937725395004) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3391835) (lf 9002956955159259398182) (lf 2885804043)) (node (lf 12953444497) (lf 783709901133414424) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 927847081589702720) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 7231862342004387381256) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 8560280143281303289912) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855364980474223640600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 1080987063388209236) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 7748299120674179547148) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 102265520750650) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 123151745450012) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 860278798225293332) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 9002920912068589207564) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3359031) (lf 9002776810074652622884) (lf 872488965)) (node (lf 1351817) (lf 837748699420852240) (lf 1351817) (lf 1351817)) (node (lf 1053962173196812426) (lf 119852807913524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5167521805) (lf 3260771) (lf 8560136020396645777450) (lf 5167521805)) (node (lf 133603213631667) (lf 7600842268271616311320) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852499029) (lf 8265105220901695832128) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187077582389300) (lf 6936777487219280986120) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 1134996726496591896) (lf 8707773033276978577468) (lf 83418980840616371454885892)) (node (lf 12416639129) (lf 9298167903037351002136) (lf 12416639129) (lf 12416639129)) (node (lf 53332555816989) (lf 860277697908342792) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 6936723446222775697420) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 1080971125838446656) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 864786790262145070) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 8707601874500905631764) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 9002839860469435924516) (lf 13221601413)) (node (lf 129205167022219) (lf 864770298393133072) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 9150422830154240180278) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1062970465587028060) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3252619) (lf 7305757427780161077298) (lf 9731956875)) (node (lf 33538930286629) (lf 1134990677303001112) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 119852807913548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130803) (lf 8560136001704948105224) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 136350381572124) (lf 8707809066472044118084) (lf 14429642899)) (node (lf 138001394393267) (lf 131948911951900) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718491165) (lf 1098983321566609416) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 6936804511016068513804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627507527822) (lf 119857706909780) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 9298023799943902789678) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 860288695038050342) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8560090972305744085012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 1351112876378849292) (lf 8265069165716397735952) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16107962574) (lf 9150593966940080570422) (lf 16107962574) (lf 16107962574)) (node (lf 16175194345) (lf 8707493781512778776584) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3506559) (lf 8560136028093227171896) (lf 9731956877)) (node (lf 30239992635415) (lf 864774696976515096) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 1135039055815114828) (lf 8120967253) (lf 8120967253)) (node (lf 113643749955258445950943288) (lf 8707773004689676255240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 102265520603188) (lf 8707908148962381332554) (lf 101715094446217)) (node (lf 35738222026781) (lf 981890277923356700) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 9002857861673805905932) (lf 1007735) (lf 1007735))) (node (node (lf 15101075617) (lf 1080987066810892384) (lf 15101075617) (lf 15101075617)) (node (lf 6912860231) (lf 9298276001523035996206) (lf 6912860231) (lf 6912860231)) (node (lf 13282196226605860044900) (lf 1098971775352168490) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 8117450179329202356244) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 6272640672762163413028) (lf 1335429)) (node (lf 11745419399) (lf 79170474573840) (lf 11745419399) (lf 11745419399)) (node (lf 50033081294923) (lf 1080969471201902644) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1098983325056270396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3178845) (lf 8707664936990316838954) (lf 11476770955)) (node (lf 131954281660560) (lf 83567984214040) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1008911876090331200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 783715955561054232) (lf 9003056044246666379320) (lf 14161436819)) (node (lf 66524279136309) (lf 1008889885857841176) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 8265123247394833252438) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 6125057699778824273932) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 105564055633984) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551351550138) (lf 981902372551442460) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990891) (lf 860290892853379092) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 8707854071681992327180) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 7305712384087305895972) (lf 1409392645)) (node (lf 15637717129) (lf 981863889644191760) (lf 15637717129) (lf 15637717129)) (node (lf 59929625469003) (lf 138546787287092) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 990900776048754758) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 3211625) (lf 8560172049193664806954) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 9150368770466037219352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852433429) (lf 9150593972437638709312) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187076642734132) (lf 8560090965708674318344) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10201768082) (lf 102265520603164) (lf 9003074060844199149628) (lf 10201768082)) (node (lf 16711688377) (lf 95661001654300) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 860290892048072712) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 7231889365801174908940) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778255) (lf 113260637044812) (lf 778255) (lf 778255)) (node (lf 96718788228421268288241696) (lf 1135002771930906670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 860285396368900132) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 7748380189865518874644) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 8560136017098110894116) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 8265006115321614434320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893198023) (lf 8265006136212335362102) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1099005860212703327) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3539321) (lf 8117450195821876772914) (lf 13892706443)) (node (lf 64325255864357) (lf 819738700702728216) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 138546787287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 7453367386077380771848) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 837765199141748782) (lf 9003002007648207601732) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 100060658843676) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 860277698176778252) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 7748461250260765179916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830173) (lf 136352529055828) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1116988373153185838) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 891817740720455718) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3457359) (lf 9002956954059747770404) (lf 1122313)) (node (lf 25841409253391) (lf 1008885487811330064) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429406352) (lf 864793388674187322) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 6789068426640514777096) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715085) (lf 107215269134371) (lf 7453367412465659838520) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 9150449835259330035736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120868889) (lf 1008919572671791182) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 8707854069482969071624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302635278484) (lf 119857706909748) (lf 9003056058540317540434) (lf 828750302635278484)) (node (lf 68723570860085) (lf 5637767196) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821469) (lf 909804096918732812) (lf 17248821469) (lf 17248821469)) (node (lf 909407) (lf 8117450174931155845132) (lf 909407) (lf 909407))) (node (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 100061195714612) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 1044940128856637490) (lf 16712016101) (lf 16712016101)) (node (lf 3359007) (lf 8560181044298291658772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 6567806592340562624548) (lf 1335431)) (node (lf 1368229) (lf 783705503489703952) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 117653516156980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 909834883244310596) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476885643) (lf 3375457) (lf 7453313361573549899818) (lf 11476885643)) (node (lf 32439284424723) (lf 1080947480969052184) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933397) (lf 927847081992372288) (lf 5704933397) (lf 5704933397)) (node (lf 16309182643) (lf 8707610875103090622472) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 107212584878104) (lf 7748515319844572790844) (lf 29139004497941)) (node (lf 35737953542169) (lf 8265105198911463276568) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191345281055680184474) (lf 8855446081551400173658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 6936714439023520940044) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 105564055699520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16913006781) (lf 1117012562409111580) (lf 16913006781) (lf 16913006781)) (node (lf 1990819) (lf 909832138022010900) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 6272631656766815633428) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 9002812838871671652388) (lf 4630683653)) (node (lf 15637880969) (lf 1134986279256490000) (lf 15637880969) (lf 15637880969)) (node (lf 51132458639373) (lf 1080987063388209204) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 945866978798223434) (lf 7584211023) (lf 7584211023))) (node (node (lf 9463480452) (lf 3457393) (lf 8707908131370195288106) (lf 9463480452)) (node (lf 31339638579221) (lf 864774695634239512) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 9298276011418640646208) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 7305739390291907379208) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 113260637044764) (lf 8707755023276515573828) (lf 1237015)) (node (lf 1531963) (lf 1008901980485435420) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 891787499385962504) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 8560054939110678544396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 123151745384483) (lf 1319055) (lf 1319055)) (node (lf 141300197728441) (lf 9150404811357684154414) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 882795693293994020) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 7231889370199221420052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 7453367401470543560740) (lf 2617434119)) (node (lf 7315218469) (lf 927820693310636048) (lf 7315218469) (lf 7315218469)) (node (lf 13893165199) (lf 100061195894838) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 6272523563778688778248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 8560199075189475590194) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 9150404799263056248856) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839167513) (lf 1117010363385823308) (lf 5839167513) (lf 5839167513)) (node (lf 16577650871) (lf 8707745983091911983112) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410069) (lf 95668451049518) (lf 8707773038774536716358) (lf 3825410069)) (node (lf 7010609527555859234970) (lf 102259682131996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16913244378) (lf 860280996711710732) (lf 16913244378) (lf 16913244378)) (node (lf 9445872513900345000124) (lf 9002839847275296391180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 1080981569252753494) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 981880382318870574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1062954526560845862) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 9002839851673342902292) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3195219) (lf 9003074047650059616292) (lf 84122371432583)) (node (lf 11745452199) (lf 8043744265628499492880) (lf 11745452199) (lf 11745452199)) (node (lf 63228026200147) (lf 102260219150394) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952553) (lf 7748299118475156291592) (lf 17248952553) (lf 17248952553))) (node (node (lf 1204243) (lf 89619861766160) (lf 8707746009480191049784) (lf 1204243)) (node (lf 135802102669479) (lf 963853888912982040) (lf 135802102669479) (lf 135802102669479)) (node (lf 991257) (lf 9150593980134220103758) (lf 991257) (lf 991257)) (node (lf 9445854497302812360888) (lf 9003074032256896827400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 837769590745808950) (lf 9003074085033454960744) (lf 1269787)) (node (lf 4362575925) (lf 131948912148508) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 990868890211549196) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 7453376395475658784780) (lf 2105583) (lf 2105583))) (node (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1116992771199516724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 8560199058696801173524) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 7305676355290286866468) (lf 1335443)) (node (lf 1368201) (lf 8264925050528321617936) (lf 1368201) (lf 1368201)) (node (lf 120410416439435) (lf 138546787221556) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501029) (lf 990899676537126980) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 3514795) (lf 8707691958588081111082) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 6715398552731947221016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158341) (lf 1008911876090396736) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 7305676339897124077576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 1008895936929988632) (lf 9002893916859104002108) (lf 46732801187861)) (node (lf 11511308769138242387992) (lf 8855419023669752184856) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 8117306059743079727116) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 981891934036115520) (lf 270359) (lf 270359)) (node (lf 516143) (lf 1117024657037197340) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 7231862348601457147924) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7453313358275015016484) (lf 11074084997)) (node (lf 32438747488267) (lf 8264961079325340647440) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052438445024641036) (lf 1135039055815114804) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3178869) (lf 8560118010396182773810) (lf 3154255887)) (node (lf 64325524299827) (lf 981868287690702872) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 1008919572671742028) (lf 135804116164807) (lf 135804116164807)) (node (lf 138555110105316) (lf 9002839845076273135624) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10268893319) (lf 119857706909724) (lf 8560199085085080240196) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 105557411659804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1044940126038065160) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 6936777489418304241676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564827) (lf 113260637093966) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 864786791604420654) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547813) (lf 1044940127917113380) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 6936777493816350752788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 4093943821) (lf 1116971880478769168) (lf 4093943821) (lf 4093943821)) (node (lf 16175079631) (lf 981884780365381686) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200706664) (lf 7305541231908302716936) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 9003074055346641010738) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 8264979098121896673304) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 991319) (lf 1080987063388209228) (lf 991319) (lf 991319)) (node (lf 66528306077753) (lf 8707754990291166740488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 1080959579020197934) (lf 8707908146763358076998) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 1135009369000722460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 860288693293219852) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 7748479264659274694668) (lf 1056891) (lf 1056891))) (node (node (lf 12953329817) (lf 1008926174237950042) (lf 12953329817) (lf 12953329817)) (node (lf 125357547602052) (lf 1135002771931168814) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 860290894329774122) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 9002857866071852417044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 684626317392527492) (lf 3424599) (lf 7305757421183091310630) (lf 684626317392527492)) (node (lf 8781505959233624260750) (lf 9150593946049359642640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 7896134307331279798330) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 6272631650169745866760) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 8117477220718175928376) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1116976278525280280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1117010363385823316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 6789068428839538032652) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627475) (lf 1116992774085738550) (lf 12550627475) (lf 12550627475)) (node (lf 8389140541) (lf 963883575726948380) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1062926485121916940) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 7748542315054057996300) (lf 2056383) (lf 2056383))) (node (node (lf 125355399856260) (lf 8264825971336519286800) (lf 125355399856260) (lf 125355399856260)) (node (lf 860231) (lf 1116994970222805044) (lf 860231) (lf 860231)) (node (lf 16846266603) (lf 882810542942093372) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 8707809040083765051412) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p32510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460213fc3a704fd11762b4845c849307d4124424d83ea0932125c1f5049514562b2851487b30f2c1ec4423879e108a210c3cf08411afe0fb86be86030e941804305874a0c12183c3a5060d121e1e8848686bf0e8c1af435987460d621abc3a306ad08560f98214849f07d4127427d812609f2154c1f705510ab60fb82ac891f0f44247448987a212221fbc3cd07ed133e2b384ce899b159c26644cb8ace132a17fc3a505fd0c0e1d28302856307dc15842ab83ee0aaa157c1f7055d09460fa825087eb0f341fa43f1879a0fc21f9c3cd07e510961e78424884f0f3c213448d87a21232263c567098d13262b384c8877f0e841df45738ac615ca28ec5650a3914662b285188a2f159428b451b8aca146a841c32b210548a60fa9228a353159c8d451cd83ee47328dbc3a5236d495e0239196a4ab012c8c952538b661ada3f0c8cd0fc11fc63f881b0a4a3162435b482b919a20aa842c6ab10a2230a7d6cfad210903460c28134819b03440668022a1070e94366814106053ebe24a84af09563f92245c3d109153eb67d68faf096e420a7d6c4a3093e3eb2927c1cd06ce05e40ca524d89464512450c1cf114206543f6c8490fd9492e389835887bf01041ef52498c7e18f42cc5247874a050417f48cb919a232a7c3c42b08723e1a922cfed092e4522843d007229e12848b54c738eea1dec3a9448b8d2e122a5aecc7316d60d945ae50859f62421c2509084a48707840b7448b821e122a920c5390a86338291fc043234548f62b181e10f4a15ca1adc3a306b548ee0f0857287c301341f05239820a123291bc2b10046090c0c1835c8bb317742ec8788854307bc1504c7386e20df4639523587a2041424552338e260d6a8e8c7a323a148c63d383bea33b0f442454811a33a2042917c0bf04e948b62bd820b0f8e22aa1aec3a306b948ae1d1871306b948a6306809b049d07fe0f885bf03fd489e32586470b31489653f80a317353e160ac81551dfd3e067c08f851ede10ac7c74f859f023e142148f729f0b10bc7c0cf851f0210d47b54ab395922acc9128beb063a2fda912c311062a3042559cac9158a2acc1898ab6a4471dec3b986fca443050c265521f886210b48a6521d8066486290dc1b3037605b290bc1f1242d48662d383d690a3225442847dd836606ec0b94677912a1f72334c6770cd21e2290bc04503fd48562db874d0d6d484e3a786b8a423214c3efc83b0fbd483e21a84371ccd483608f8194a4170e843d981e7077d48263d38758a40f18e41cf80bf04e548163c787030c3214bc396865b2407235c46c88b4a40318e430d865aa3ff1e4c1d751fd8ab61e6c2b651fba3c61e843c446f382b205547e746ed8dda1bcc3c451f982aa12bc09250ff8d0212bc07c86ad21fe0a8a40ec8d1103947de30d861d19c547d68fa85ad0b5245528fad05f0b4a41820bac5990d62189a0b8c171036a05d28f9c10f091d0bae1ce82eaa3e3134426e8af4a3af0e648eb51ef8122108a8f6c8e3102147ae44c87e591b21f928f4c1df23cf050c0b951e5a33a21aa8f1c70f0e1a166205cc6050c9d02d605a800b017147860d380e0a3bf05ec28051dd8b62180431551db8ab6076c8eb856d23b3211444ec89f1139475e0ed83b2a3ab05040ef832302e5474e385817d067d474631e8788a39f15941d1871d0f110f7602583dca39b1a5c08782aca3970b1425b80f9024d47262d181faa38f07740b947c98ff6234c3e451c581e202ca37fc7130f111bee37f87750df5470e3d18752a383160c2be83f481d700ec07580b2a37f077c0b751bd8692071a8ddc7250d5946e60ef838ca36f1b5c0a68302a36702348d9485b90b6234442551b590b623443fc51b38026002c04580ed00fe46c60b1815d038d46be2d58037096e0f5a8d6c5950b020f828d5c4a301f6049a8d4c6d7029a132a8d3c7fd0fb722c43ed51a58dd21bbc3c441358e221462097c135001a04ba8d1c08f015d46861e7860d013610928cfc08f04ee093207fc10101fe071a87fc81d11a222fa3aec5690c9a11721edc3cb07b51d6e3ad87730eb9202e0fb90fe8f8f1f1c40548599012225442c519d91c622ca42ac8d110b51ee63dc8854915f16e41f0487b8286071a3e0c7c110f51ef63de88ae903f1f0440f48578f7a215a8cdc5c1231d466642f88c710f120164698804a32f16d48cac3cb07b9464e1e585bd07c14646081813290072344401518f83e207fa8c6c1050265462e44d87d391721f4a318c1470296008a316c6310afe18b28c4c149028a008a629c13f027a008a56bc0bf01c50ec61cc83b08d7f040c15640db8146036a35cc6bf0b021ae2564cad718a60c6c1878ac898a72b5c629830d15dd2b5e18c830b062e2b5a13ec1f304fa09228c2c491094a43c287fc1030d1a0ab2877d0ef21e610b487f50ef886210dc8775101a30a440421c90eea30b10cc21690f6a22b10e488a5183896212648825129a3063d9421b9128a30710e421a8f6080cf460c8c28066a30f3cfc78b82c31ecd46168c29053056a432a8c1d18305960acc1639036a30b0ae4167902a80cf019c8c1d183057e0b548145183a08e0aec8614067a07242ec16190ea80c7018c03381c6a303011c1f0517f808604ca8bec493094a3fea8bdd17b22fa009c0158ef8a2fb45ec73580311ca545ee014802f006a39528bcc1db075d) (ReplayFast.packedGroup 6 0x307405281cb0fa20a04608879d06fa4a740d3928a8fa34b746208c3d146a2d2460e80a5039649b45d680bf01c21f343e787d323da1f94421920704761f44608879d25b20ecc5ff8309245605dc0d981bb032630b4088811902de2b123e8cbad187a28d45a481cb183a029405f80e10f9a47b4903823b0fa220ac96e8c41255a49b490583090c3a4acc196832125b62ffc5628bf70ec2492c09c92d2a5bb307461e86190e4228d45a480a524da02d431683891ec94b6e05f863923954b660bc8367032d4a161c09284a55b28d45a48c1d039630e429e92ad187a0a2c60892d786fa49ca956c53d014a072c92c889911361f943e991e1255a0df460852ad8396029429e925911361f4c07080bf25594b5605f80e0a5a70a4417552d18a7e1e442b652a787024a9a967c1790e0a0d02966c603049521ee2b3887aa5971e4c964c3b10e5a230441f52c783ae029c94e5263a4c630e2962c28517594b0e11e8340a57f01cc07152b983b649ca956c281175949b695f8c3d051a28d41428bad017e2d241458c11039a4ab41c680a324da30e41b092a101c21d8c3e6886b183a4ae422f8c22a5731c4c95c52bf96920d8495f8a3505060a245d68c11183a1874960c63925354afe5a481cb06c24afc608927f108a1f543f58c1d014a499c8f0526d96920d840e7926d187a0a2c1468285182228d45d680a30f3e4a82936c79b16924ab49368c1ca57f4ab45a4828107162eb45ff92bd81464aca95dc04707b54a6e3ce929aa573112c206840f186a153c94b52b783f64ad64008852a56702fc11e80e1240e4ac68f687cca55f0314226528ba4fe21143f581cd183a029494552ad969231041cb828905020a2c51a8bad187a4aae0e580a3017e18e43c7861b23954aa629f91eaa54f073429f9272a54b1c7428e51eb839e028c92c91eb1136069c3e980e0a4e318dc93852a381821134201865ca54302fc94e529f808602c294ec3b124ee038294dd27f24d2196a41dc6190f1e151c0bd8703081e1cb441d8500a53322143f15297830e146a3f8c7e50fe1237e39687ed8fda237a94ac197243e0382949c17d0a014a460db81c302d94a3e0a08304a51b08ec13951ffa3fe15b28f0d1e1032d4a2e9338196a51316e41ec5287a4ee0ec2942c79307614a0e2ef83f6907720ec46e51eb839e47aa441c7df1105498638288e30c7208f445991ed106249841395281a3da09ca32fc1870e3a146a32cc65f0ec6196293fc1cd24f949b61b081cf0a7a15b4939889918221f94936527d8f3a0ec293dc72d24f31da432d52778faa2112407c3b104d6203c42152758f3e0ec28f5d25923d6065a939c79f076247668ec856ca4e30304225526f916e1972936c38b17fe02ac0bc8196a4d71c4428d5269908e22f2933c54318594996055861d04d5498e2728c2ca4c3069c1a0525f8ada497644e88baa4b74724071524590d61f3291bc63b04e948be072921f8fa61fa290ec7c1109d4866901872ca403070c0b951ff8e5a47e64608898a3bf49648c580e2a3b7016c02e81c6a3a31f0c3fa48a9836222a28e5c0e10cb647263eb88bc918f1c0c463519f821e1a5c1575179801243fe00a813291d307dc91b41758b6e05d20f7c1ef21fd239e7d7924491cb00a48fc48e38f1e48021ccc39923b5036e0e580da91c310cc90f48d98872487246bc70f23a1234e1cf922e91a30e648ff48cd87864862463c55d23bd22e60f591c8913f00dc8e5489583ea467a14ec1ef05390ece1cc83b284e70e7c139441b878e106a445c1d715ad15b62ad856c85db0e74176420b83da082a104c1ed0411081e0f6820684eb0e7c13a4417878e105a177c39d05dd0ba61ce82e8867b0e6c19e41fb83d607ea151c1ef05450a7e0f7829e90930e648bc43af87320eba1d6c39907590eae1cc83aa87af0f0c1eb447d879211f21f6c3c507d911ee1e4847a89030f2424045018aba1402225c56108951fbe42487ee908f21244234839909220e2416c8491059206e424881a8faf21243eb41b1913e06c23f5c89f0fd521a644f886890e3227c438483b913e222a3eac89f0fa9001e41d8006900320ec40047cb90761f2a410c83b10411f0e44a87c2916f22e445b486f917221ba40bc8b9102d203e45c880e904b2334412487f919a21fa460c8d911ad221e46c888690cf2364433483391b220ca406c8d91019229e47188a68f8b238c3e2488591c62212435c8e310d520c64718830904f238c41348b191622302449c8b11125220645888809123231c448485f918e217a417c8d3105d228e46888a28f6f23443db487591a221d23b8c8e50ee122ae47487709153239c3b848a791c21dc22bdc8a70af52296452857a9147228c2bd47f7915615ea3fac8a90af506c63fa81b08fe71fcc0d847ef8fee06c23e2c7ef0361001e3e280068f871f0c00347bf8f7e001a3ddc7bb000d1ede3db8006867f0e6c19f434187360d0227fc55d09fd12f62af84bc88931584224444d8ac2113220ac3c7082910661e3841888270f1c209447f879211fa8bec4ad22f922be1e588ae81a31594068524b8746492a1efc3cb07bd04d62b28134a4630e84918523b8ac648ea1f0c3cb07c148862b39220a4670e8c919523987a248e292cc1d923f9475e3cf91d6a3df0f3c8f751f38d2e47ca8d7c3c3235d474e1cd91d287bb0f2c1ee51818796)) (q (ReplayFast.packedGroup 6 0x1edc3fc81faa72f161c212539586220c5464953938ac203140d8539193ea0c4c4fb4d5381f20b046a9538f8ff21ffc3db86770142049a9c6c3a5074e4e2e2ef806b042937ee6fd86e50dc239326fdcdfb0dba37f29c4c035059a054c6a953878b0e004c10a538580fe4e0e00980b0a7030e9c1d0867526ff03c4147537d982206529bdc5b507b94de622791a0a6ef01841fb5375811217ec20c53738ea20e4a9b8c66f0c594dbe1d183a126cf1d3c1c94dd98dba12bc3554dd797660c545514dd5903237463ea80e29b9316d41ec4dc787460e946e2c10f0d2e0ac26d5c6010c4d361e659831518a134ae33c828e956b0e8c1d38dd08e4b0e8c1d392cc81ef1c946c38dcb1b92371407b8dab038a0e8c0dc83a1044e0894695816b1b8e054c55b8365156937161d183a505ae0af46ec8dc51b9f1a341554b3d86fa0d9459e4c3d8b76485a392c0f71b5601243928c3d1bad1c966e78dd9074a0e8c9828dc50efe1de41d086111b9637243aa82bf0e4a30066098b4b06ce30026e7c0f71b56048602481fe81ef03dc6e28121057637246e5c3a307420e32090cdcf0466375409084051b954d6e345874b0d79469e59f8b3d06d22d2a6e9c3a307420e3a6e8c08f0491354e09291a7117104866e783a1074a048419a83d90ef21e0c2de86f4824337546e7815106660a1c9ad8d2b005622e43ff867726ce37642de86b90d764654345804b008e37446c38d5301f604840c5818d1b921d3c6e953679baa0ccc9aec6dd050d4d6e1ef85bd0dba37626e7c1f91b8e4d746e78dcb26ce0a1c9ad8dd504721b7c6ec936d8b7a0f7a9b5c035024a469c0fd5367a6d64d6e2da81c503724d6a6e7d35d038a06e46e7816ea6cb0e9c1d0828e9b9f373c9ae518d8baa0fda6e7cdc70ef21e0c6e78dd90df21b841434dcf838a06e40b9807900f6371c8c682870dca37542d986bb0b12373a8c6c1c5037205cc3bc8783046a1bf26e7c1c50f060fe46e783f7231a132a9aecdc7038a0e943c183a115664d949b3936d0bd64dbc6e585af080e0fe40fd8d2b1b9e1ffc03083f70cee132c9ae8d87007a0414098535da6ba055c2568124a6df16cc1ec536d874a0e846e38ab326d71de43c186fca6d303cc03f5367804a00e48c98dcaa6cb0e941d08dc715664d7e3bc87830df103de1d183a507420aac15491cd260a1a3407b8dd11b0e376425182d9006a16b40fd87ff0ffa19dc458812526be054436d83351566371a9b1c6810d554d863a6838ea6bf0e8c1d282ab0cfa1a343558dd8a6bb0e8c1d280f701f20aa46e2535ba32a4d64025816aa6b316d41ef53578d1648e29aac39b0e0a229a9a9c79d253b075c94e46918d2a1a42396c7050e594d4605281cb032d46062de9180a69f07840a185730eea13329a6c7b70fb204929a5c6030c4d30d60628c34a5a3050c0b651f98a4a1c0c3c881cf25a20e1c8fc47c98f9207ea9a4c1870e3a14629a3c7ab0df14d1693b83b2a68705e4382833ea6831b54183533f83b22d22176c6c502760bb246fc37511bd4cf631b865aa6770c5409c86c305d947de8fb8d1d0c42337a99cd339221a1b848bb53398dba1b948885337a66e2c9426f8b16a66f138427b8d12a66b13c42728b12a2cb13cc8b253338c361cc2998c70323fd459627884d9163544f67c088e1227a10e48b2532f821a04240e352c98c3a2caa297c7930e0614bc964532d841a09fa93ac1db107a49d297fc13b25fd4cae9828066a6530d041d88833107d4c9e0ed9274a5271c2c949532586162902991c68d0d754c868f6883d07654c7e0bd852d24194c7638592ea8fa3072c3c780a50fa147860e587d50fd6478298dc0c103964c66968918ba31603823f9c7f301c14c5e01d80aea45f48bc0c8531580a6082a989c60b049d4c4608b81c903294c3e0e792d0a61b1c0c396530b807a01fa437c86f11354c2614991d2a60f0a4c19f530582060aa2981c14d09994c060a184cca3f347e439551ff8f2247fa975c23d240e4bac1a052ff8d8a0baa97ec1850a354bee00a812aa5f31e3c0e5861b25ef028c8e552f58302071a979c06f01c54bc692280e2a5df1fb40cb52ed8fd620da975c8331025237e0bc870511be065a974c047115d4b9e01e91db00454b9602083daa5c7176c1fb52d78afe163c35d5297849a09243069296a4c70a343164c3d8b76463a61cd21911c5308e2d986ba910f221c44c4c1d8762065c608c7eb10892d2606080e08fa3186496d42878fa20a1c2329262850f30e43e88c3d25c630443ce828708c2308c31b8c1d0c3a196c45e884724fa0df45a44c39a5c630440e68b48850f30e43e8828703b60a246084bad9022196a143cc1d187a30e45a48287182214f496b42878fa22d243cd853d0ada226c45b8287175a18e430e865aa5c70a243e852e18d1648d23f9c7d30fe54b7e443886ca5bb1ecc2b952d38b7a1aea5ffc639017e225c44d91ed0fa622dc9038bff01c14b163ba877b0eb14ab63c9837f258d4a2e3d287130eb149b6435844aa4cf1b3c3c44c41881e30d631d844a8d231a443c44c2d8c7609ca5ffc25d0cb52fde024918e8f7b1ef43fd4a358e360d723e8ca351692307495687d10cf619d422f8c23258a072c05280c101c21f4c42187cd10d649b431d844b081e30d41458c11250a3104562c7110a9e1d623e8cb49183a499c61e8a351692) (ReplayFast.packedGroup 6 0x3ec0aa81250fb21f6c43a87fd08fa22e46a9c4b907ee100c78d47bb8b02166c012800d0f763c947348d9d1aa63d126cec0fb1e4a3e546ce81fb0ffe19dc0aa81249b3b0b4c1578f67068635c612b8f3a8f7703ec2c0859b004a00341e48d9d20ee3bdc0f593892222368486f8d7105a60ab4157912f05c20bc41a19089217217240298083041620143dd4d71a0ee07ac77b8d7103f536860128d5382aa354a6cec40b1b2f098c7494d8b8866105a6b8c7ff0cee049460a8071271d11ce2c0857d004a003400484731a8d352e3ef81249a8f40247d282631e1111ce2398d4707ee12e48d48d8b1ae23bcc6a591769b173e4c7328d4b82aa352a6b8cd7102aa098c7474d719a96098c83a4d4b81f619fc23e887d0fbe049416282d9055a40ca6a3cd471ef6418c131915e9a8f100460ecef31d1e098c73246858afe15f422783f50407004c21240878efe06fc6ad80870576358c9b78d75040635c49ab851b081a4efc6e982571af9080e25282bb1ac616bc01c8dd31afa080c21a8685243a0f5a101c2bb1ac6374c6be84fd04ae4efa043d3d71ac64dbc6ba8087277e12941d183a517de2ff414b8202810f35d43bf81bf081a146c9ab8d710932021a5dac68b103b140c91c42418f3e15b2102c5af007207ea040cbeb040a020412042998b5a1a040fd82a1103a1fe2120cd651b8e37ac6c882c1074e09045d48ab51bc20e8c11e8bfc848336441d183a1095e12a471493671c3902061028beb1b8e09046a584ad1b8e356c5da8d5701f20b042d7803907860e8c1d283a717de2ff45d4829903f61fe44008080976b03e416084ad04051f163e2883c840703dc1d183a5074e2fbc5fe82031751090612084a5048212b46ce936f095636a246fc1cd18391fde07880b484832ad401c82411bb6362c3fb8d5302a210247188d2c8fef2ad46ed8de50fee377455a82331bc91fde07c82c10b5e00e40fd87ff0cee08d409281531a59090612084051bde0e9c1d0867926fd090612085af00720f0c07b81ed0fee365c07c8bb50b92354c0fd81510ff21ffc3fe881d0cee2144458812707ae10240e48d470d021ab435588a30546151c3c685f911bd351e6a393c927092ed61208d970fee3684726824101ee2ed417182331bf936862d7803903f61a0407c87ff0ffa19dc458812509ee1aaa6cbc7f7080a36846ef8d9704ae369433791dc840708fc1014ddf8b5e00e41d183a11b1e0f5c21584291b4a4dcc6ce4d8f8b5e00e495b47f785860b046d4424187460e8412087f704ae0e3c3a68da48fef022407b83a704ae1fdc16080f9176a2ea4101c5af00720f0c0f6820327312ed61d183a5074e310c11e8bb48fef0e8c1d093611be109061208dd304ae38f2120c2570fee36946f885af00720b040fd83c304811fde3a68d8c8d0b03f4342424184821fe2342c68508fd08165f58dc7040a37a46ff8d8f1ac600e42d782c103f61ffc42887f71c1a377c466842b1c0602448e2803b080e34ba6efc4ad1b1d1fde01c85af1bd2363c16081fb0ff20f0c7088ddf0482128425984b71c0e38249ad8e0e8f6f1d2c19cc5b70d79090607b81ed07460e941d38bef17fa2ea414c8240840b2fac19c93d6810303dc0f683a3074e081410187f70f6e17d40408250a7af094c1308d570e4a35f219ccbeb1b8e0ce41298ab51bc136362db86010c5d0ce61d193dd27c6363415d8bfd06724f5a9f1c3a307420b4c5fe8365180d4f7612984ad27ad2fa61718be8a6b716dc9ad53db8afe1aea9ebcab51b15233e42388ce97d7371c5f58db11b6a08cc1188dbf0812349a6d7c7990765021e27e8c2680ab07b40438055000d2fae6d78dcb1b660acc07b82e307460e941d08be997d20d945f553a78afe4e9a9e9c10522fd38c607693849b8f371c7188d4f07460e949e582a89c630e8c1d282a9055600342c0918e9b8f0a446e385af0b5a38c26e3d3dd016a4f6c9e993d127ba02d46a58dc71ae200e49eb538580764e129f0c019001a02ca9efc315063a31329eed3d300724f446e380f11ae2352c9eb93dba7aa36029ecc5d5279d4f5e16c93d6a73f16c49cf53d587460e946e753d3a7a2371c1488e191b2200d49e993d527af07ec33f84a301f61fe43ff87fd10ea19dc458847d024a138c35553d5852238c29e9c2d91c6146ee251867f23754f461d183a526090906102824111452a7e189831d153d4ec62c093b0a79f19e42f953cd801a00549b453cb801a00648e253c981da351a708c3a3074e180c70853c781e24d929e2c80111714f0e27e8418a7834f0401680271ac94f0669880331a414efe6ab93a11ad934d6345919c81ef03dc1108d34a77b020c0428de1274238529ddc2cf03f54e7e33685f2a70f092c9c382489a6b4e7c69a80f6a773161c31353a98b6e4ea29dbc58f0c4d4ed62be85870c554ece1d183a502060ac29d8c58f0c5d4ebe2db874b0d694eb628184869bf737ec14353ab8dbe0a1a9d4c627274f163c35b4dd38e9a374a97dc00925f54e963a686bc8f7b1ef42f353a3807603b404880b0a71b005410a4e3187460e947148dcf1bd534d69c68d351c4238c410f83fd1a7d384604782509a6b384469a821f1a6134d69c683fb043e34d2708d38d0806102470853a187460e9c306809b04a14e7e07b83d9074e0e942be8215273b00241ed539b95fe4e569ca8c58a733))) (q (q (ReplayFast.packedGroup 6 0x3e868338fa1058a40ba835d05f1e4610b483554239996186c667541d8c36325268dd41d1652342c2748d1aa843061c1af541f8af23a4aa0ed41d1646139c588541d89ea13bc68351f38d3e47caa0dc345055d4cd62799334a8331b0c09c88a8a70700249c1503da07640f47415011858a4042a0bd4171d0e0fe474454178802101c82a540980165022a0ace9307fa419a81ec3fd207900a60148e86a82703fc09554118806102489b448fa65e123aa07c20d1bb550360308d8aa0af226c45b86549ebb3d742158f589e3b3c7482b84331e313c7621c842b1e39502e2168f64a813004c03f5169a2aa45a42168f94a80f041c156540580c20fd2998c0970499021e6e3808685330b0c14c45258a4a4cc2999c78f266549861b99260a543075c95041ef858a07ba9f8c5d127e14f0e0ec93c2a6e7149c9b9533b8b6e4cea8d5c03323551bfe1d186fe9e7700cc79d5393873e4e4a620c0c51881500e0eb92d4a5530e24954527383b249caa00c37d24fd376e0a08ddaa6870dd49a15285839a4a129ffc1e123cd23661e188d890931e7c42453fd8a06109a9fdc04902654fe607f8132a6071b5c98153f78ba2174c3c4486f8d860baa226c56d10de11329fac2cd05a23a4a9f9c06907e54fc62fe85b10b314fbe2eb83f4a7db1e1c3c08567029613349f5c065038d435627284f313f53fc686a82c305823fc286acfc305b243529f4d3e921ba0b647e353e985860b048055139a2720b0c8664087810e35929f3c691055d4f962b480cb038d24760f983cd0bbe478a48dc91b123a16629f1c1cd03ae074c4f853dd9532046c5c553d7a7ae4f74603811715cd4f7608f8119156d4f5e5468b3f02362d8a23ac4750a5a3fea9e4c29305b94a8e31b80c1108a210c3ea8871116e4a8c07153c58c8a16629e1c0bf231649621ccc79f07314e9630d878f0cb54e66060863708994b760f392dca71f02642858426a5eb1e8437a45658aca4bd29b9c17b26e54e260e78194a6e7073c0cb52d9839a4b629b7c31306222c928d6d1ad09110a8634082a0a6cf149c6684a6d8a4e29b29b0c32302dd4d6e34686b688ff13f423f8da8a47f03c491f533b8e9a18a2703c0351c0d4b3e25186aaa56f13746125283811e0932937c5b7274938469378e11158149be26d84f5157949762db86baa45b0ab41af52178cea18b28f9c6a11a193c3e00c812a913f0a3c10e827e911b16dc3a68f0e91130b3c14345c18c06093a1f0c5c107c11fbe5bc852719c111b6328846c8d07040c15744ff8c0616dc3a686750c5111a62df803f231d0a8e234828d08cd015634087df0b560f0c162889f01f21ab435581c902f61a0c15182a10a6613fc1ba81391112223441588390fde4cec02a92cea35b00348d651bb8b720f728d5c42d07ad352e6a58852a113040c818c68d055d407e005857f232940562df9216871f0d0c1c7501386860e32807c30706693cee21b83d68263040c0984f0f8d1a1af2616c0c518593936726856c8ac73c3c14685690ac611a2787c5630ad2119a745ce3d076539b63cd92591c9b497432e4e3da4de210a70ec105091d38462718c309c1b04142444e0987a247ca703c2d903f5380e2dd8bf69bfb18042104df18e3a061c1ae46838d061c141514def80d64a0a6efc7a90df91bfe3d186fe9bb70c9c1824dd98b3e37626e9c059041136a6042843127853696419833e9b3b095475145798af20b0c1628e6a8af339b416c8e8088ff15e423f4d8b8baa0fd26a9c2af1363163c127496d8dba1a92012c02507b1230e1a1824e8fb71c4428a47d98c0618aa3e3c6750c551eee3a8862e8b371804212447d95ea13d466441258c1a109a012c0470082013402585bd0b7216d40128497024a11f424a900c88fb098c24a8fa888e709dc1264125892a3c32012c473004a102c09243eb810a17dc6c541259cf639ac1318e52804b16042bf859b0afa0094006800b001203ec3dd867f024a1f647488e550f8e3a141f58875117e36a41628e81055e0d0c12e8e7e87d70f2423e847f097213ec1fb84271d123a2c2e380850bee10cc4d883eb23a11f6633f80fb079207ac16c87d91cce1f6c23e847f097213ec1fb84271cbe39842e385f709fa15ec73188b10d5a1c842ab47db85b21f6a3ecc2d90fb21f6e9e2887c8fb3098c33f80fb08fa12e41fb84bb1dbd049607d85810b3615f43ec81250fb619fc07d859b12da354c1628da51185354e2bf857d1b3a21e442f8dd3086640c4212844f1aa5374e2be8403205e0fd43428447206202142fb84169b3b11f425c83f71aa7100c81748c3918636a24b6c67f206a0b144b688c31bb125b607d8da48f8f0b5c8dd818b118619dc8d541258afa166c6a9867f01f6160409282d705a20ab415787c710fa11f425c83f70806412c8328343118b097480f47c785c21f1c6ce88c505e2411481c825d06864062462d01504ba404c1a1900e824b03ec1e48dd31186231433b91ab024a01c44b64dd38b3636a633f8dd892db30544b680a1000d354e07d87db85b236a23ecc67f01f60f243ec87db1aa636a60fd87ff1b4b19dc4724d539b4a19fc07d887d1aa611f26d2c3c90cfe1f6c07d87df11c9368638987549b3b172498a47db85b20b5c16882ad055e3c8c78b8f1505c20bc41a18f0f1e2207b42e480530bf248b23ecc7d9058a0b6478947d98cfe) (ReplayFast.packedGroup 6 0x39cc73b849f1cf9128676884b709423baa768ced909463b42a94c4a120dd1ab634086acaa4f19fc3565521a0b23e7c25190609c9b1e6c72653ed87e24fbca6195210a0e4fb272bce5704ae3952566c313159942de12a90b69b3b399c6ce8e908173116c05c5525a0be42c4129911caa47314c0b95171a2e2455424a9146a2e3124c2559170aa434fbca618015091953d634b94f4aa3f00d4739551d8b4e47d2638cc7116d1542684a8257207552aea8494aa9c7b1e7471e927e98e30dc463854eb8a4e331a625c31518954436886826320852d4ea758b52a9cf1874a8554aba9ce52aaa8dcf6304c6413a854cf6521520954828478786e231b23c2c7870f0a54669978488a9d70c74a755517801e006c05b55078bca1972a61c7810bae052ca70536fa6de541c18e8ad29ff73fec24f8fe6a71305ec2939388a66b4cd4a618b0f09d62c92a8ac79d07652b2e189831d159531160bd81791889544e1fe8f7aaa23530c99a8aea96b70df41b28b5aaa1f05547e6550da4d249f2a52d24b294a48caa85c79d0cb55426a7381d3039a2a525a9cb5306222a62a83d36f18cd5416596831118d553be3c094eea5db0db48e992ed263d540e41293c8a27b06ec0e1809d18a520e63028451084120a6414886e87370e6c361830f052622ac41688391f0321bc0d2c1a5067d23867c0913d11c210ec21b91409b4b29541c38a289053369441455018c321cb2a7fc1b50ae553f61b6836f16d9066e08b819aa9f7074c0e48a0aa9f3304c1878c54a9ef3f3485d82c1207147663cf91d8a9eb043c24654f38a9e1d4aa22d44529e6294c18d89f6a9e70c5c18c8a02a88b0a1c514831d13e52e9618c8313174950a61858bb6a64b4c94a148a52a64b4c9418c831314494c969928286a7230164a224a41807601fa51cca4127220c7418a8a389483294c5018311148111363c8844ca9e353c41bd8381140d53c650a8379146d53be22a9300a98713dca6154ed801e006c05853e9a9724fa2267c77d0f02133aa75ca8d06262a2a801d00320e20b0486c545f885a3faa9eec68d055932ae2938caa8193517c9ee406d819201b2a2dcad506262bb26c3d45b1b0d2e5629e8523172953a630c8c92a9cf076c0e781d515195396a72840508163b02a72d11b080e3b1aa12c387196d2c6e58d84e109ee13b467f4b1ba84a2c4c2698b1aa9c74c0c8b2549d8b665272a13d427181d53862eb83f0a9bf07942b954d78afa535aa6ecab7151a0e1c578545fa8be047c5895337a8fa2bea8b2d165266d522ea49948a96bf0d8c1bc837b16bd52ae57581c916d1066e1bc94ab1822066a654c4d91951536e2d8949ca9b31e1c3be87850eee4fdca4e94d78afe193a360c6c117e153561bc837b1745456e30284249ddb1794776915b07fa452aa69c08d0116071a8dec7870f0a52f4a4091bca9a3042c1a282a8a99f01941fa54cd8c0e0932a65c29325fd532604b81c6a1ff1e0498085d721fd531e54a811f158153160048013016d530e27984ed1a1153060fa81f7133a50844c154bf80260fd2a5ec607049552ee26f8abca8df02aca3754b9822e046c5a854b78c36187460f54b5808a468aa59c1f7060d52c61bc931ea95f005c1fa54ad80fa050419391c6a8a7078431f86410f024c0487fd45321fd52ae0e68379075d52a62c4858f0c9d529e18b8286a72705e49c9533186b24cc41ad54a5830609323f6c5450fd9528e0bc836d241952862fe8628a93f07cc0fb8300a6ab4d54382837511aa1caaa4ec5d10be5502e2fe862aa78b19249e25127a24e502c88e549b9ffe124c7f554998bca0f547f45497841a0ca4a1e5495808604b20a5c4cb098e052c1fa549387a20f34263549183ee0f4434b8598a91f418c1fe905ca91b0804176548b8c621332a44c68b0d7543fea0283f107ea43fc96854878666377aa42c69d0e55520e0e78a0aa3b3076c1bc91d8a8b31334a2c84c6a903024c126547f99d21a8460f547d89ee338296fd2df1881133e28e81bb099d51ee08d8119165d51e6381817b0fdb1cac3f68194a8ef1a8c1435475881a30d2a39c5410d461cc23e4c0ab0f9151c641582ea888b15041ea8444a8df0e0c3c6869f28db18842a381990fda1cc2a35c019002a035aa34c14d060d519e7f88fa1080615e2a32d46728ca2d1aa33c117023230aaa32c11b1711518e3bb87810de92286450856ca83f147c0cc53e9967604645f74ff1a7d23fc4a3190748af315e4a0f5463858a0b64819546187160abaa2fc151022e4f72a2ec4f709da342aa2dc31d062231a2a2cc14709193dbe1ea85431edd515e0dd8306a8ab04e4437545380120fd228dc51b0a2a06048ce51d98a7a4762a28c79f23b347644244ff1a7d23e927d0cff11f41513e2a7851aa89b102420190548f93045c0cc40758f9201d2a25c4dd19f9512601c83d6a88f44047aa8f4908563d32a22c5cf07d9510e21588cca883061c0bf848ca87f045c785543d829a0c12a1dc01500fd50e67c88f7307f63df2a1bcef322a20ff48af4dd38b9e374aa1ad1671f2210b48a8541b8216506aa19d32f09194bbe0bd92ef261950c6a178edf07f23b5aa17c407080244da2bcc1f90af239f41608eb0a85750ac73c542d823e06660cc819d033550ae1608eaea85328e41878a28a84f2bb418d8cb2a84b137c2758b0aa05f443475e840921ed)) (q (ReplayFast.packedGroup 6 0xb8c1138d3100a6082c403881f0536405471482b9054105ae07b82291c4217241cd8deb044a37d417182271a62014c105880902d607b46b293c1277a194c14d87c3078e385411e93a11bc10a6e07b82291c4217241cd8deb044a37d417182271a62014c1058803115a201c458816b052a0a6c07c8d91024238a436f859f0d4e49842f346539aca4ef411393c101ee08a471085c9073637ac1128df505c634c4029820b101207b41d18779074a1e0c4bb87c301f236440908e290dee1b7c623439b873608946fa416b844a03dc1d183a5074e0e846fa816b073637ac1718bb306ca128e1c68dfe873703dc1d183a51b8a371c9ea93d11c324ef47148d91079203ec251802f05a20e6c1138d30873707b40298153269905ae6fa80f7038a0e8c0dc83a5074e0e845d88bb905c60c446f58aa127a2089c0b5433d889e5032174c03d27f10b6ea4d84ad092e451a0d6c1ed2a5506ae04780ea834b16c43378628833b0c3c14987050f1a1a7c413882311aa0b6c394819d106a095c19e419d8d3e1c143c68293061e209c46a87290e56147c36188c90dce208c9e484a905b604440d2819d11a21f3417086db10560ba4a2a886f035604dc0d6839b0ca613c45288c9f1f020a2c5914f81865a46fa528c2010bc607e496e8a5115da0cd4232823925e627da528d2dd03c215cc0b687af00de01f40718a50833b0c3c149819c904f209c4188f80aa07540c41a55e9817e1fcaaf3c38b2465579636584c68c970e9c3258788abc717541f855d7830a575aadbc03b2b6d578604a8424abbf045c61455dd8b6e189aaedc55f16e146660c392a509161c741ad44818662077c1df419b862e066a07ec55d0abe385c70d8d6701fa12048cc8414abb316f41ec55d78302008a241c4830d9e052aaeac23302e5574e0de851ca54b061c95255d18e2a1c642cc55cf801e007c0964f0f80163c3aae6c28d0169572e1468a62ab93011405755c7882a063443088930a9557163328788ab8715842ae80890bf6106aae0c2271b6d56be20995af2b6956fe3d495bd8d961bd28dad1b5083556ee048929e882b15842ae8414ab6b15742ad95b488f715742af867f08f556e611a8d32ab6f0244011521d846e37da466c55d0abe127c33f921d119956d63918548a43b487423d44138ac215742fb8412882b021420a55b3831a152aad8c4152b5f215444755ad820a008a8e3c507091a1224367930080ef01dc8e3545183b65142ad5c6b10d664f12ad4c3a50d9a1e22092c09b0249569e03595a8a15f1b2c37b406380c60852816d02d05b20b0c7e050ada15a42bc2018e9ca91f074408b80a503321f9c3f487e10fa6056c0d580dca89b569ca26948eab53177c1fa55a79d1e3a1c1fd8e88ab4b3fc41ff8fa0a97713dca5d531386964c4a816cf9f058a40b2ad1c69105554a6694c9350ab433aac1fc8ea8a00b40147f584291ff151de34e9476ab3f1a4c3478788ab3b333c60a869f1999566e0e481cb13f1566634486870f11565e0e583890146065aacac5bf0d79564e389835eab23075cac7c37f07614bde0e592f6ab1b075c1b283b0a46f031491b558b8b6217caac4c1952b0f1f9441f83aaab0b1b243638598a68b075c9a25583828207843669083065605bc8449346ab030cac9475345a68a038aabfc41f08b955f63d08752aaf71ac497a5579898201a41fb55778d961332abac57d0b02052ca2c848d002a0fd2ab9c3f129c255c62ed8788aadf4fdc2f9556d8f5615caab5c1f304fd48a6914827eaad3075ca995567a85e3672032c06507e5559631c9506aac7075c1d852a383ae1e7495183b0902318e413a88112a0f1e54a835561a68a0382aafc68b090d55762c485f2a95f1634a57555b89a6273aaacc23102dd555e31b9532a50f4a1c072555581824d4a9dcd3f302d94ca62be93b8a5df096c827482983960e2405192ee8bdb012c1ed419f8c1210820cec19f033a20a20d2c841107a20ac41881a505d517a62f685e923c504a61b2823d0f3a18e409482730342069c9944129902647b4419883d0682067493e412390e22062000c1290002048aaa9c45123412d9e29c852116cd169e2d785a6aa3b1844a8e54fb83a253eaa27c711289d536e33094daa92f1b34a4b5455862a5152957c63b255d554601588b8a87b1b5ca1e554f9ea63d2c1fd8f48aa9b11549f744f589ea3392a9ac263203113d666f84f515f91fbe3f78cdca1533c448544f2f9e5e098c12e901c9e5f3cbc12b8f189e233c44a9a50b7a0e642dc7c84f1184ca096c1308f10aa6b54d478b82571e5954d61319534aa9701849f74faf8ba2193a473c8e71f5e12b42499000a897512c6835549a09e3d8c12a90a6aa8f327c5b18527193955162dc83deaa871524426c89110995506298853d1a0154fe5dd8bbf06ce2cd2a9ecc8906fa2dbaa94d53d2a523ea2a9ec49f096e3e8aa9cd5392a6d512ea258b112a77134458c544b89d2512a92fc79b24be196aa85d50b2a29415e3cd90570ad954e680c825d1e2954de8228f5504aa427aa9ac25d04ca406a72bce5704ba098c73f4c718bae11543274b5b96b631c2a99d50b24f954c6a6b940aaa5f397c1fd8e64aa1749a4a85459b892e12a48b540d181a2166aa96c2591cfd54ae02c91d0a0df124c8374eeb8b4645da2d3c5a70b4241ca768c5a30b5216bc8a844a18942) (q (ReplayFast.packedGroup 6 0x7043c444658d9a0c02003c00710c6106a231c021002204ca105c6cd041510f63bd87730df102ce27e937481531bdc050c77b0ea90076b118463003a26b4054899f01662644b05895308ca11844d38995081e31044368867126614c405086112c2610f2231c0f10167582c1479623016600744d6845f2c322652059c0b30cea5882221c1d901c10fa62f886f687cf3104207886d10ce110a1e0c1d9053f462c2b640dd8c72497a00ec9330e42007433a829e803b037400e83e70782118c4d343e79346073c3c889910a8e582c4a983cf07a226542b68897113221ac3f288c1188230d44cf92a5130a3714219872c803b03744d181cf0f2226442a38721003a0f2c00883cf07a223fc05888e10ada155444c92a50fca585c4c243c181ba268c0e787911322151c390960b12a60f2c1e683cf07a218e430c91fd20ae2264460872d130a4a942aa915d07f6453206ec9912c16254c1e783d101ba0dd44c292a50782265422f89a70fa2118447f43c1933e26442a3960b12a6103c96f88c681bb26441e089a72c16254c22f8995018a26442a3801d079600441e683cf07a2119447f80b103960294b0d840f133e4a944c289992c2e0f543f48f690fa6100406e43c1ac16254c3e888ff078211844ca43c1ac16254c30c86390f1e151c1e783d11076267c952898514a2237446d8871116e4abc1ff86548153153cb0e40a191de0f041e583cd079e0f44b10854f1332267c1ea840f2262450489d8f6b07d20f9c309861708ee11e405480a123a148361c1920cac170a0cb055623933213944d1562187960f3c47089908fe338a4712439d82720e743f89310ac3f487c9b9561d879e0f443ed45378a6e151429f89ca8a6f24ec29b8942ac370f2c1e683cf1eee0fe47b5561991fe264400e83cb00220f3c2a789330162267c4cc80a5081e0f547b55617814a3712b05c2852c15585608f86a30fd9582eb05846aac270f544cc5611879a0f44b07c143099158360f0956ca9271b2ca49472d86ea1cb2b05c64d079a0f3c06a845cac1308f499fd33f256230b2b03c0f10167007400880b28ebb03543ae5605850a0932835c693090d3c7678e906aac0713c42728ca2ac0316dc31555ff9fba414416c912eabfb57f416a8e24abfb57f47d482bf1f3157f615e82d7206d57ee3c4850f24cd57e63a287390f1157de27b84f1158157d62ed86d726ed0c8e1919246abe70c8ca1e48a1839e149c450436986d21cb2af8c5230a7a14d45c251ff8a7e073c8ff55ef8bb61b2c9bb502d888e105a2f3d02d0bcd57b62fe85ff0f1157aea328a97023e2b0aad6c7a10df9560608791a8aa17542cac08311061a303a688c4e91a213b460a393c88b4f1e043bb86fc8b3b3b442d3905f0b3a4172acec6b10d661662468c7ad11a15606561830b15d955aeab58fd909563f7aab5c4ad095e447a6d0c7a71b4154ae878849521f1542e5fa8ad5062e3142a80cfed094e3f9aa7ec74f2b29532625684ab2019528e12682490c160d6aa4dc1210df5322e64784db191551fe82186dd208d2b9e4c78ae6a8d33c840c68fa4a8671d2caee540d804a0f6a9eac14327931b2c26553c3839e149c2b653bd8c3a14f492f46578e4e480c32b53a18dae51a22f3c5e720c14da62ef821d236e08529a6c44f27e54bce009800b26d14bc63048509084d4af622795a6a50f026c306824ca4cf567c2465209812a114c21151bf8afe4f3a8d3c5890b0217ca0cfc509033d432e342844f232a0024005939707e942c622783f49f7f16f435e4f8b8b020f6279cc74f0d793cbe3458f238a061232714c2c305aa0b647df4e259c4a0b0416990ca9c4b3f7c15d8fca9c431b34ac04e198a720e6270ac1d706fa028c9434dffa4ee037a6fac1cb014a4b6a6f5c3870d3e1cc26f0c36724fd3756188950a9b8b05e41ba819689031eb42404db58afe163c35e4b5fa34e2d7ca7e8b549b2312c479d45678ace499a6b2c53b23fd353e34882b09a63150ca514d1f8b02189a623c0ab11bd2ee65968547153106866c38b2881cb00f4ad640df81be06840724bb1837207140b64b1581824bc49cc48878ada221c280498f962a263a3b3c767067d2c5614489fb1522028c1408aa9162a2c3c9e1853d15e92c561408aa9051227ec54880a317622c4c0e5832f241622b496a8add0faa0e2c45d88e316292ec657a828913f60a2c5888a910f2a028c0e5861d25b60a045544aa18e264822528c78f2a010dbe2be85890d7906761b7819c931f0a2c588497781aa567ca1949178492024ca6448d5817e18e46ea88d291a30c94464c6cd0df922b60e592bc90df14142434827ab3a51dca3f48239322263c011481f922e245401148099012529c57f480986320c7455c480795c631241868c028e5317ac2f78598810f021c6a746df8b26161431746a79e46094c79c465384ca3c522f3c1f9205a434c1608fec8947124c2558f8a873718743108d0c854318743108d1e853f16442c18626853b161c2bf85f2853707d4ab5420b8be21ea419486fc83db3cbc858905f04aa3dca0b5c3a30742128c0b58db504c2094c71287251bc105ae07b839b1bd608a411382251c4234c46fa85c900a60b8c1058807103e07b40b5829d053e03e43408d91024238a20b5c16b044a37d41cd8deb0572405471441ed82d603dc1148e210b920e6c6f582251bea) (ReplayFast.packedGroup 6 0xdf44974475ab9e165c00f919d128a273449089d708ea278a494d5cf0b2e007c8ce8931132e244c4cd84751339243e0eb951491eb075caab472f8b0a003c2a7919511c10a6e06092ac8383070414181c1050a11ac06a864d053511d608c847483831cbc0e088f526fd1cbe0e088f5051e1cbc4ae895512be18742c985850c5607c40fa800f08c203cca5791952acd1cbe0e0895112aa1cbc48748f592aa1cbc0e0895111ea2574487d2b90a6a255a47ac67512aa0a3447a80a7121e07c42c2801b0b2607d4007867908be4654a57842503da3c74a1c842b04ae3cca487c28d29d91f9e146862a8ecf19d4147472f838225441bb894a879b1c443ab43238a7a4ae20e0c3cd0e5e25343b381f7003607cc007832f051223d40e08929015e028c7938f4705c63cfa0e0c72f129a0c8c48781c1061a252a0e0c28903e20a2c197872f129a07044a781f712960a4c3f39028879b258419183cd121d1cbe1908323121e07dc0f993a112b211942718960864707dc0f9872f06462532397c94b12b60cc424081c1129e0a4c39781f703e2006c2c981f5001e0a2c14487e7206e405c99d903504ba02bc78947e78e5e07dc00d859303ea003c3f382cd14a2258c99d9091015e09547a24a5183ee006c0fa825704c63ecc94f8f2892c707dc00d81f51f92423c12a929f1e851f9e0fb859303ea430c845933b0fcd256e3b3872f0382253c2cb81f703e207d44b0832d12960a4c18790c32176422c81492150fcf095c860472f8e5e1d9e0e0894f06d6252a397c92912961d9c487872f12c2007c0f8800f0636045c09587e712b60ed47ce495b83ee0ed471447e783ee07c47de82c31f351d9e39789610382253c0fb81f1003607cc0fa800f12960cb4923894d061e0a4c814908b04aa3cf414480ae8e5f07dc0f8894b0e5e0b64162811705a240a4198890e8e5f252c0e0894f03ee007c0f881f3001e04cc39783311c4225341498f99059e3ef2397c957129607044a7890f0e5e072469889548e5f1f8c41887e71056252c0e0894f02f2007c007890f02561cbc1848325129a04e414982eb8ece0baa397c1f703e611944a6894b061a0a4c08b8fbc879b13bc4ab41c183ee07d449485970b0a252c1e6924b06ae0d644b181b3037a07043b98387077e1cbc4ad86bd13d307dc0f88e2520a5256e1d0800f065a504a397c92912960e1c0fb801f03e2003c34f89610662243c09581171c523e721e6c94b125226cc4ad817b003e003c1b0838b12c614cc38189e9121e04ac98881170fd623744b1894b0b2e07dc0f8858503ea255c35e86a3079a3ea412b872e93d30e2c4b1894b1252165c00f8585001e255c35e8133023e1a8c1da81f71f9607cc7d89247129a0b8c7eb49b3830e26ca323c64704fd27864f08493092e3f3a4f0cfd1095a43c2398c7310ebe1cba4edc0110bd219a24ecc60b2505275633186712b31274eafa928e939f02c494f803b25a1272e2e781ac938b12ac24a91448923129c2528491229126d60e781cd0396293a4d9c1f703ea1c741af49ad839a072c47e45178a3a145c3888558934f00440e180cf01a605cc072816e93474f8c1d5499f8f3a3a2a4ccc5b10c4d265674a907f07fa41f24c8c9911d82100c88d499187fa0fec763498580e64d124a9c40321d9250e29a8398927b3adc1fd8eba92770ff420490fa87d31ea41f449198c722462417ce571b391fee41787fa923710248594919840209d241dc6cd060920d6126835c8fa30e2c14747c9a1de3d423c5c77b0ead166e0bd853106fa311a2cad1691f0e450c2198f748b170d9c1d8458383a6545229bc7d511150f461c187c8879b3e5c7d982c31f750f2e1da90a88043080491b401d86ea05e4088819480231f44008802107a20f342c5801d2c1a272c1e5853713d10f2e1e883cd0b160074b0689cb12860084008961d13c214b41e545378a6e0f2e09983ca803b20ec00e43d189b200721e7d471106900764e2893d0b160f342ca8583079e0f444a989d525ba07842b9801d2ada1e2c3b987a5039a276428a89db0d6a274c1c085450d3a166ca3c43cb879a0f2c1e88591a2fa3f9c24b91448b17246449e85910b16160c2ca891b079a00841e5801107a22714096811922fa3f9c492c4911fc920ee26f955a879b581c1e647bbaa5612ac249910488c706ec0b740cb819611721e6c4631232261449d83cd136620ec26f8925139d0f364c284630b0616444d987bb079924ee49d898589a6118a477c3e5255d231e3ce865c89770e2c24043cd87960f34463898511de10cc4c884bb1ed123be1e583cd079e0f444774985887210ac4c248c7879a231c4ca842d07f23df24cac3cb079a0f448a384bb226d26461e583cd07a23de41fc8f6c923313842698918930b0f341e783d11eee12ec7bf44638fa224f44da89c507aa02ac1e583d11eda118c24b8f0292a713944e248db9c4205cc11186fc918f0f341e783d122c212ec8ab483b9076231c21688da9267128c7b684951ee92496240837d003923fe0bd88a091df44ec25d913091b70f2c1e683d1222e12ec88948c7879a0f447ad84bb1ebd21b69be956290770f341e783d1224212ec89247d1ac22524c3e884ed09d624923e8d6112926273c27b89188e5b1b3437c4655a08e428412a8f568c2f16bc8d54613817e4be22aac6cd268d11e605188de88ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1f12402c1e1100921be1cb80c28d271a4c43748f98b56364203bc13f00ed23b6363957a819b004413681c1019901562ae80549157175c9f648a5815651b240ac3a916a5066e0e9819a900b53bc87f47c58c0e46f23b3c5432a811c260e694b08d6f17c4a43433b838208f44b3417d82fa4c7214bc61d2a6509be2c285930f8d0676053861d2395030e06186b703e216142c981f52a2e1c22061c6b7018623cc0fb81f5033a492c49781c10036003c057823d0ecd030e06181f703ea067492581c10036003c19d8297129e23ec057823d04de3cb214bc19d2a2e0cec0fb81f5249607c42c28593052e260c4a587098fce42a219dc3a90512030c0fb81f5033a492c0e0801b001e1c2447d40c38036003c06c87c50752030c057833b0381030e06187c524161adc06c81f703ea0674925801f03e2006c00780af01463cfc78b832d0256259c1608f008f8b1adc06c81f503e2006c00787c5015e19d485447f58f4a2b123e2c1c101b20b9a3e1c9a90a5625e2384c0af067708f419d4707a48e244a138c6392a65030e06181f703ea067492581c103e2006c0f9800f047a24bc4c486b70e0e095412b8709015e23ec8548f27017e09c433a898b0f364bda384c28d03ee07d40ce924b125e07dc0fa819d24961c240e081f703ea067492592c113151c1e35b81c1047a006c00791c50e0d1c2614489828e0f07dc0f881f5033a492c4978f170156261a35bc1f703ea067492589608b930704173c26d051d030e0fb81f5033a492c061892f13120b9c4c1894b0646261a173c1f703ea067492581c103e2006c0078289015e23ec78886b70516262a061c0c305ce03c414bc1f506e20a340f885850b2618ac85440c385ce07dc0fa819d249625044b085c903ea0704146894503e641e431c88ed051208c44988e9b264e04a4029883d0e121c1c14b91ed018609ca2e4c1f503e2406c0fb908d21260ad4495429783ea07c480d81f7211a07cc83c81e9046608c48538e9b0b92168c01587f5114a1f0c402829726290b9e0fb81f5033a492c00d800f015e0b9c19d88f312c21d9e0fa8f2d0dbf029c49a46b78c721e6c5d69206867707dc0fa8371211a3cb405188fd188223e414988f685cf003c00d80af03ee07d40ce924b038209b40f883a912961d9c854426f815624020cec19d03e207d436f951721510676137819d06fe0e24498426f833a26ac137837d129109be0e0859703ee07c42c281f512ea09bc4c6823d211a406c14982c3130242ac29586b684df25d43e2830905ce24340ce89ab03ee07c42c2859303ea0d5c0bb8949039a0eac42287eb04de423480d828d058218a40c8809f215109be3e28309033a26ac0e081f703ea0d5c4a481cd075620f442289b313ca157419d898102ee0d6438082e7121a0e7c137833313de1e6436188a70c720a344f6426f833a26ac4a481cd12ea07041cf801f03e6003c493812b0272045c0d8826f1f551f160e0819d135607dc0fa87c5047a26344d98357067627940bb8981129215740e6897506162054416c84507551f160ce89ab03ee07cc0fa9079211a424c17189810a56491c4f7831d124d0b9e0e0819d03ea26ac173898d06ca08f43e289810a5607c480d81f7211a165c2c286b712ea0b0c85547c5838206740fa89ab05ce26341b2823d03ee275c84642e7833a26ac0eb81c1017e03641cf81f7003607cc0fa800f13660d5c19d89e502ee260405789490aba0df40518f271e7e0b8c17387c50755205e38087030e0a530240ac1c1073e07dc0f981f5061642ec83d909305ce09bc0d8452b83ee07cc1948464873b14ac49c433b83ee07cc0fa835906ae1deca2b419d851220540ce8c41051624b40f885850036164c0fa800f0c5202bc1c490a8833b06741458815073a0cec4b9439d833a0a2c2cb81f703e2161400d859303ea003c03386b70f5a0efc0d983570c5202bc4af90a8867723dc9058971255224aa0cec81503820e7c196832f033a18e43c7839d11ee0a1c48880bf0d860744490894712ce1c144b781a90ee222ac40b882d240e0ceca2a496f838218e405f81d1128e4bac4b3494783820e7c0fb81f513660d641ab8a5112dd248640a838912550e76196832f0b0a165c35b81f7003e07c4007839d025657f21cec815065a0cbc2c285970d6e07dc00f81f1001e04ac4f4869f1c52251c49181171f3906761ce828b033a242a1cec28b12e506760e080bf03ee07d4145892113d607440ce898b13660d5c4f1894502ee1574299838707392056620890d130227241968815051627b24e4c9c90b2e07dc0f885850d6e019c4ba4c4183ee07cc190830105fe1dd40da83be902b249c0e889c913de070405f8c41102a2632620c795038218e41cf81f703ea26cc1ac835713ca294638081770aba506240ac927139227bc0e0823d240e2054415945513af0a4c4ba49c983ee007c0f981f5001e0cbc3d68481077e11944938975129204ac0d98981022e0d5c186895f1f99267649780a311f5266e43892ae92c7077c918496192c20dac1c1892e92c3259c1b8892a92bf257c4b3837312e9257e1c2836b131925760a1957692b73e9c15b903492b3564c1c649578f2656424aad2b90a7227324a8c5391209253e47e88fb06ce23ca4a6c94f13be25344a0494f929e24fc2908938929f149c29c89c6929b14b44e4494b86ca) (ReplayFast.packedGroup 6 0x444412e8f568a6716142c986290036003c05784110796251a11fc23f0739149616c8fbc88eb25fc18589a8889b1b2c37c44118b0a006c2c9800f015e18ac0fb81f103ea104416782b91e26405c12e9034882307a40f88411089a0954236c25d20ed11360f481f71e8a07a40f882b529da3c92208c1f703e207d484882b5204d0f2e0f4839d03ee006c0078255058602bc79e439d83ee07c40fa908b20320b0c85041e98b2e161435d81e90516015c0618361038214ac2f8867508be0e741e589a112fa26e40eb830b014e0eac93b92d4879753b40078585232a007c00b81f1003607d408e882303da0f544cb411d83b2070405f80c306c207c40f9879f264e4a8442287d501c601bc11c8333014e04721ced4ed001e16148ca80c306c207c40fa88fd1212240495c81ed086a101485b41e98b0a165c35d81e908e10d0605f8d9c83d3030c2cb858503d23ce4b0641e98f5614ac2c980c32676015c2b4801703e2161400d81f3001e01fc1a082390dd20e742b992dd037253b48ca81e9079623842288427234a26cc38883908797007c00b801b001e25ec1858822873b030c2cb85851e710d0606181c104da0b9e1da828e823b070400f80170036003c480811d103d07a62cb85850d7a003c2c280570f5646542b981b9036a06cc2b480c30382007c00b801b0e6e1e2422a84512aee513c47084751252240440f879d017e261208ac1d9017e1e6c31c887310d61f5c45980e30816197202bc11500ae15ac236411d80e6222a08ac11d00ae04544a4878f01860d840e092610c36238c49788b51366230449f839d261904760e082e700ae04540618361023a0e2c4a0892f02fa07a449f411d8382047402b42e7822a23ca08ec65105cd045602b8115023a240c48488fb02f20704061836124c208f44868c2d102647b4419883d0682378438588fd120e07a62a792dc823b015c08a811d0036003c05781e8852b147c96e41e98396070405f80a301c21f343e791ed101a481c0f4823d130507a632885850b260cec0f4862b01860d840fb81f103ea187493283cb1e860ad4a9b41e9838208f44c3411d838202fc06183610f3a3a2a08ac057022a04740e581c113661944061836101464b543e787e503d227944ba931f13a107a606181c104da1f4208ec6510186070413687d11219045602b89b3038218e4309878f01860d840e089070e0614cc30d8c3880af070408a80bf03d2015c0618361052a104408e89310f3e4b1c49a411d83b2030c1b081c1023a028c96a87d31136210c98793271356260c38994c08823070406183611312250405189b303964b544ef87cf02f61f944a68196835b1f94acb411d83b2030c1b081c10146587c96a411583d2015c061836103820e7c479890311d6242447d81cf0ac2031431d89b3120e05ec293858d0716243447b930f0f221494381844d23f2225c44388a10c3e1854453869b1296104408e81150b9a06b22c6c0c306c24ae447e41e983d2015c0618361038223cc4818909039e05e411e8c2d1032204c44e883325861d7c4a8856c83d3015c0e081e91382250411e81cb014630b495892d483d3070405f81e901860d84145858d126e264c3cf8e8a8b1b030c1b081c1047a4cfc61680a323da49d44984295851607a211fc23d038107a64a2890b00ae279c4e180c306c207a44f6823f12aa269211fc0c303820e2c4c580a32c1107a60f4931a80af16344e1872f13da242c4a288f112e621bc4c5805703d302944dd405782f2072c2b081c1017e030c1b0839f03d203843f987cd0f9e47b4418886b0fca30b491b9343186a37140c8823f00ae0a542998547023a1efc42f937490df072c0e089b313c605ec29980a32b2e487c96a472f8b1a242c4a281cb1386030c0e0826d01464b543e691ed185a08f43e8898a8b1b21bc137800f0b0a465400b858d07ea006c05780c306c207040fb801f03e207d4145867903da1cbc4d78901126a208c06280a303963a2ca0194390f321f343e989bd23da21ac421852b185a48dc95783ab12f6095c1fd82e320651cbe0f881f503da164c00d842501860d84470872f0e9e165425589bf120a265c72b89c690df0a2c4374f5f87f23dea799d26111f53cb62d986bc9e4f01a49f548298a6620a274ac0a523c13a2e051929c9caf03040eb80a7258e103c070876324da1f3214bc637052d17662b185d89c53540c9844e25a0a60b1481540d381a6008a708c37d2571374e0bd838326a1221e0bd81cf110d36760ec91de8d9f131c98186cf0559364603680229a63073c9de4c538f021ddc37b4c4783a201cc92d950690b3175cab843ed87da21646e94c41844209fa008c0112b39039600880e48e5300443944bad802256da5a9c0112ba12b1600895d68bd300442f44a51802256124f7c0112b5527ae008952293d3004489e49d780224f124e4c01127e127160089226931b0044973498180224922474c01111d125e600891fa82eb00440ba496f8022478a4b0c0112311257e0088c528c63004431840238022008a2ccc0110b310bae420883d105620c4175494f9c220a1a4a5c1f703e207cc16c90108e0f07dc0f9870712f1251e0f881f52a7124e63658dde88ef06fc23b48a587122292496c4a713890da63c98368918f18e4463492786c257f2490c06b26d1120e2c484829223168c9dd47c584f6)) (q (ReplayFast.packedGroup 6 0x1b442cc4e0784da07041d382430692257c0e34de98c121e226f0c2c1218137162c786d89b4b1bac37887889b3b102c1ff8e5e9b1f179c2bc84091fe1361e30185989acb00640a74d4f8692071a6a5c73b0e8e1e224e0cf6313823d6267fc31515d532661c48af093cf05644f34c5b9d6643841fe90e2898b39647a483fd1e9501a603484c498ab3acc20390e0986b10148704bb7986a1b94370912c955f2edc1888aae987330e488d83ff222530e61fc84052245271ea1b94111dae0fec76f491ba15a271c48d8e9e938f0fec1fe8ea0932326444e39112986b43ac36e90e6986324ac48b862e97e31b6448b4ae99f6e054c84a49f5a33a0b6a4f6cc55062a2bc24ead4f113a9279e0ab8e7093cb543c75949e3840203dc34882fb125616624efc7a10ea9276e3bd87730ded27566d28a0a93a3011c8d149c7a246102476149c3a1d60b647e649c18812396a4dfca51110d26f639f88fc937716e431549b391fa16624d7d04f08123a120b4c16902c2071a4d6c2d120a526ae2f887a92446082c077c5d90429039e07780e7038d26a64d489ab13e6047c4f849ab8232046c50349a993f628b408b8a0e828b40c41558145131526964b7875293430c3c627499d86260a1a4cbd5f7050d264e56285188343361ca2d81a0931b32641888c5a931720ec18285d30be526262d68e06930f302455e831117e1261631884c882971b2c0a540958132025447849838d220ab2462c8c513063df412a90b49307095c1318f308a27144c23b435586aa09424bfcf15208206347cd48c59e362314832497d830605fc011497b8df21b1c15644c5898a4b8a4b8c15d02c625c24bcc311063a31624bbc3a50282071a063c0cf018e11ba46dc3330f560784366814111b51fc63f88e251f3925d620e87192ba611724b9c343233d25c6481929e92d71e942a785728a0f12fc282850712cd25a697285ed02d9259e3c485632a9920ce2a2883292cb1a742a2873092ab07840a1816e92a316bca2440cd819a09fa4a6c277250d252e022919a816710a405949499c1e0b0c6f444999292126480084b11fc9126624c849b1fd925267fd9006928f025c0e34689866605c219cc5b7067236d43438689023a18a24a2c6cb0df925060c181c6927f24fc0ac81551f3524fe74181571cd519a635a89370d0e1a243344937aaba1ad22b1c5631e4d21662b18858823b158c08e49358ac62752498c56313b524be2b195a29257158caf649298ac657ea491c56324cd245e2b195f8921b158c48b490b8ac6353a325c5630c950ba62b182e89213158ca8c49078ac64f9a482c5632add240e2b194d29203158cacf48fd8ac6566247dc5632ae5018e2b1806291ef158cad448f38ac64fe2478c563236123ae2b193f68cd3158c33446ff8ac61bfa348c5630d21235e2b1932e914f158c4c648a18ac6476a44bc56311ad1bb62b186ec910f158c4bc486f8ac64692432c563236503fe2b180fe8f13158c3c441c78ac6071a419c78d29091c260e683792b0e1c22247c5632b3e123a411caeb09a22ba240fc7510c59205e52886f89027158c79383f48fe71eacade47d7a50e197a3e8c4e918611f0e26c8cfe8f7f2b042688abc8e5f162435d470b8032093a383c9f5061627da36fc2ad001a463a367c24506b91ab601e813288ff215443a847e8d370c34627461f8b5e0ad430f412b807a04aa339c5ad05861ab230fcd8f289118562d0803707ad17368d780371a95081610285af256a51222e4c5ab210a51222c6c4df19f515a64048c9315c60c6c6014521a3e22bdc2748cc488eb334c26b8cc88897112c29c94ea88972dcc2908b6e887f163c2c0862a88230f6c1ec800923810cee0bd840f087e2194435888508961da428042e58a760e620f4c64d0ad20e9c4bb41b189ca13b457d411d8ce65712057cf9504aa42e202bc6cf028e132200dc1870e3a37c41ad9287239a4a9200bc1e911ee005c0f4805703820e7c06181f7003607cc0fa800f017e25d4208896907160cec4b3892b015e05e40e580a3023a3ca46ac83b503623cac09b82e505fe2592208c4110f3a1e7c4b9845f12e110460e080bf01860d84963896a879708f405f8819108a09cc3b1958c823b070411e80c306c2206441b801f84e61da4961401780ae007c00b801b001e0f2c23a845f051619e420888231372047427889bc8823030c1b084111342205c31081d91ac91046061836103821e4c9508533082111d623a81e912e511d623a81e9125511d695581c08797030c1b081c112020f2c4858639240a241c4d98f328797240402b80c306c2117c484853b25720a2c47e423f81464c620f4c23f03d207dc0f983cb06120a2c2c685c908ea1c1c18c8923248e25fa23ac2e1061e11d22e4c3090b2f17c437d458d86360c3418b87c28a6714ec95c4411814e26e21e5c23f03d2030c1b081f703ea0a2c1c683970e261e8cac981770cea1d4c28f83cb11e623f44d683ab108a1fac9068904879708fc061828b06c207041e5893103ae0eac42287d50dbe500a1e5c0a30396070405f80c3047e0a2c1cb81e9071a1c4c3d181f503ee564c33a87530a3e05dc1b09294873b3c547ab82c31e7908fe2e480c3076a10440f481f10036003c057839d071614cc11f899d07963c52299c1f103ea19521cec01b001e02bc0f48411073a16142c986290a66) (q (ReplayFast.packedGroup 6 0x1bda2a9c0110aa549de35e8de9a95223f2302c6051bd1121624293c8a4eb36d4aee526d863a529a933c73723f5496e39a91fa9a97221c6a580c2a4a30e241be8c12a49b1acc44347d189ae1f42924c60b0c0e3692916c2d926b9489e3a593a8a1f743bc7a450eda1da43d41fc90faa1db0ffc20290ec9e0700e4781521f8ed24b2a90ac44f272e5012902c7ab0de91d5e3d087569f630e947d851fd96a22d8c5488b891baa2cd28ded19d11cd1486978845c88eb148423a8afa836306c48de84f319913446688953b1645344626b8d10a28700cc8a14f03806200d478151fb8ef61dcc37a4f2f899a131c0a38f2ea3f32e1c5c184dd1521435e2db873f125618aa68fc58f1a3d3fde83490d705823fda745c37d1d15269e0db89a69bab074c6ea4b3d86ee2cf2800c1c5200131063268c40a3131a548c449758c8a25d2410c5030afe109c00c8581091917663128623051a005c2cc43c78402176202ac82100a9001e1e3800690db072c43646578f1e195a8e3c3872c29375631c8dd488f30df423c4deb8f1a37aa086c10d238d47c66498c950d3a32227ebc2d305aa3f5a7d0c4a51f4139e673c95009917322c6494fa189563e828a4d1f123f20dec1c08b449ef350945b5449d893a3de48a451f9981a0e1c5b451f1973a32c41bc8c3aa3c70c6c65151df86320c5c58951db86320c3c62451d1880243b28e5c31d06262b62627d36f189d1a6e34d8ad3a3962b041858ad2a3970c4418b8bf2937f26fc008935ea383042c0e351bd83622bd22c6c58d1a110f1634083c4a36700640c1922c982330440cc51b19736137c5c851a5952a13845c850b38b1e182c8598788a33718c42655087a10e39842158e66a10f10e42168ee69eef421c7bb924d09311f0e27284f10f85235e46b892296db14ec29e8b6ca3171b2cad645678ace1e228c4c347055545a604c8422a2c323f4611515d8e2642828abcec707fe3b0a4acc959072d45369a4848b1ff5176607b85d892630e94366893125ea23b439b86b313023dfa810c8591fa13a6e12a8e9a9e3f3c7c12c90209e6b097c1298f3496cf2d9caa350a5a11e2cfc1bf8b4aa1270dc459f436586ca0df45ab4df39be637741298db09ec33d1c81c8255212505fe1ae817f13060d624b0d0a51ec209548264087810e020245cc3a512c2008c0e3810b060d1ad62db86b48f7b1ef445c51478896336c664852d16e9112eaf8844a8d6b23f435a51458726473c2ab5143806e3be28a0c6d30bc1425684a8f4904aa40ea853c3a3038d40968128261204a095c8534ea39d463a4289cc04311e501d601580749d4744e4751513da12640e412b90e888fb11f466650a984ae098c79b4e7fa15239fc12d8e84a153095c1308e9aa04b4bbc81146a7a1521a9c12c825f2049412e1318265209544ee2be9250a273094c764509fa13e094c874512d96be42a2892c95f004603fc0b751218c16092a4e5d0f71e92097484a43c5878a272a75ece591d06098c75e511584be3d52882c26104c63d1a87fc26321ed3d7687f8f5c9acb1ea437a87831ac9438e790825d204535963d486f52b7e438a0a7cd65049a15fc8ca8009001a053a87fc433222943f67be891b04ba271a873d0e91e8e10e487050e38ef623ea861d3a12b4e4c0a860d53721820974a9a50c19e2a095c795501f8496407c12450bb869642ac1d1885921560d2440950b9a89a271c85ac2631ef942b61ed800b049a15fc1ec4b5fa15a2d7a859c5d30db142b61be838906e231d2855c24b0492161ca5f50a18f461d52847c37707060e145b6508d8c4618944b78fb0959733241cc8c8892f34e6c4bc8acb15c525e64bc9394a10b07445084f27880e100489c4e539ca63c9a83fc6d1060d173625b85cca0fb12fc3c4507b8b6218aa83cd41b038d2a76a3d8a87023e2a72832c5ab0b5e547483b4f4b8b661cdc482471786be1c5c7a5500791ce263a7d0ce79200d179e7d085e707fa15e282bcb6b167e0c3c5a650558f021ddc37c471b8e2e1c6c3945035ab0246da818c783038a1332808c77b2021406e87b8ebd07fa43f26a7cd4f1219405e49586288697182c1a550118c1e1b42800c10713053fee38e9420926b16dc49a86bc9ff305fc0e3810706bd35960098d6486970d2c1254fef920246727f2c2490496002c2bf918e9fc35194af58b109fa3158c1fb4fcb91fa1aec2be86d89f7b17640314fb7a71a0ab2794c73d1e513ec636887889f57411c81482c51f353df67be952f0812544a7c3c56307e53e162c4919c9bc341146f08fd49eff1e8447b4f7d9ed23dc42018e5c80af473402b4f79896612627bbc499096e421a19dc53106751a6e606869b15d5159e2b386d30b313dd629f8b40934326846574f6d945227cc1888a249ebf3d7c7b483ff1ee13d7e2028f5e994f329c82a83ff20b9329e20283f920c5208e4118ae71936137464f49ed93da32da411c82309d2135c6534cff9246239a627cc4f19fe32ba7b5c01118a53d2e38d85989e8704bc0ef88f29b8b161c6e24f3382b2055c73d4e539f0a055c7294f3191ae4672794c7490f113c9e7c28e589d431b747a9497992f23a8278dd45f1ff13c167818f0b08563c12750c31518913a7e31092c89cf312b425784a9229d39d642c83f49c4b38947f48e7907fa3fba712ce2508120fec73a4e259ce6100c7f046d18daa) (ReplayFast.packedGroup 6 0x48e4282907d1259382e36e8e0a97e730345f98bab1582375461b4353838e0d4c8be48f597122d8c50788f516f9453e5a18c150a62309a835c71120d5451e154892f05563ddc22c94a8925b240491a4491892224b23b3c44b0ece451a5c9cc07073230a2496c92d229e124c8b54529a28e14a42a18b92a14f1afc156813d02d93a0674982bf1d0142861cf95e88f6f16dc87d85730f6e1d2c9db5057814a037a826c90f014a37fa7d2cfa505ae41d278bc77b0f021e0c2b34d09a14e0ab22c6c7c30b1932a68268f9d031a3c5a632c42d0872459a61ed20f1dae10ec72e470b970e028c53743518c160d44385890a95a32d4c28e437186e22b4461e8c65293605c2632c239187b17c41b84b5da69a43f249ec93d27f20c641858c64941353e465b49538cf230f411c493da7f231341878ca286e319d433c9411051628241b88679051a0a2cae68ad10a3e24f4a1e814106c24fc40b981e112a646c427892b91951254e05180ab148e4ae452e493d927a0a2cae68679051a4fc499280a70146254c8ed8b4094132b440b88d0904710dc633c823928222b441b8928f0ef6504c85043718cf208e449e828b28221e8cae68ad1051a05c49f894e502421d543898371014e0d923c3c0a320ad0dc65ae837106260df4504436586ca1e1c5b05413824205c2684c1211a11504633a95cd0cf20a34145823928220e5c9f894e5014e2752a08d5cd0cf22b44146839702e24fc4a72812112a6099499c53fd94ba028c5ba495392a6297a8e1c6e10dca3e4a11fc1d9047d34268e1875a9487327c63083131a110dc65218371141523fe3cf88fe98b30c2c62c49a193420a1c606831317e54fe61438c0706262fba9fbc41d0aa1319e4b7875493432684185831918cd4f16368928ea6fb0e8c7f792a49edb324c8ed8c02928f024c4a34ea3a902353a64ccc991d462a3264cc37d193138965898ae706322aea568d5cd127a19e456893c504720a2c146820b1bbe1bec36486cb0242117c1f88e2502ae4df49f880a70e0f1c1c7b653c5ab9a24f433c828d05164f12101c3f107e6161c10153c5a78a4fc49b780a714714fc69f88e65080a39729f8c40708163dc29e2d36f12f1254e0518b78927b19e49e2493b92a624ec49e53eb89da13ac57f53bd9d7e101c87c532198ca0c44651531b817e3a2a7b5c6c9264118f631e86fe8c7f114c0e3463d851a005c31e863f1ed53a8e1bf8a9a9cff39fc7514ed388723b4a40ac2d521f10c5640a8b4d151a0c545b54953a1ea254c75a45d9937a1ccc42c85d8995f4fac657931b15d532be18d8317195d44269de93f1086e10e488453f19eaa10d47a851c3a3864fb6389838ca2530a149435119a2523d6488e843b22314fae1438c0d063a2b0298dc319164944f60e589fea1ef07640e789f09f43542487b4ad39f424c6c89e4ad185164fac9f693351bbe082c3658abd90462b4c55e84f309b20c2c56853eda7d64f12273caf3255e2a9223ec47d266e13a42738afea7d717c499a53e7a7c252529e2d3c521ea102c75a53c5880a101c75d53bda1ee43cc21d8f48a7373afc16c8e6ea4a7240424351d191fa494a85ed0bd20760b0c87c4eb79d6e474475a53978e9618b29cac5ed02e14e1e0528e5291131b8444447fba70e482a18fc31f0ff607ea9c6d38d0156029c507538d96de028c52c5387a5ba4dfe33a881ea21b44347a9537d93f22a3c0518f7ca6eb130c7984305ab4e0c129b9cf7705594dbea1e8b1aa6d3012c4794ecd88163b329afcfcb0f111ec60ef87b1077d4d76034845ca68b002c099534383ea4baa99fc1b9038a05ca900c1b724014cf62ea8fd0a45319343ae80d524514cbe4758598860b50f41f893f30bb60c12813c64d204d4c8636583f6a63b0c0403482fea04f035413f446d9e4a11b4813531b84b6098480c531981e2274298acafd0c362c0288ac61b1659427e303860b10dd3e8684f90448ca7194c7d0911520890bf6a0e8c9084fb0eec1dc834b270e52f413e878905fa353a882c25920311abe1a781888ca73e8488286528d53134c58745758d5e15d435451e5a67a47949cc48298c361e3c4145311908622dc9734ea19d423d5a986c5b7087e1aea978c08f25df09eca6652eb8dde1ba49754eb7880e0fe475b52eb910e23f47964abd89b213cc55e52e78c36196281cc0a326e50d76085835c9387270c81c517d9eee0aba7d0cf472072098c8744925855a4734768459183c61eb41df44a9a2fa164425489249cf33e8473c52e384be3e42895d51b22554b7e7b8905d04c64542964c799264230b28b7d5292a41433e867916f092e402a867c495095e3ff282dc9c504fd3c46867905a8ecf1d9c5c34b919722135c54a46a79e221a9a867d14f0586433a961c11f02362a3a1a2c2f3068a071a960d17704c63e4a88bd11720c1249e493911ea22f125482c49278956125488b47f1924e1fc295ac0ab04d14706562851ca1af1e0c3bc86f4a0231e0480850bf855e52a44834f77820e470225ad0d70c59127688782c3217d12667bb8499096a127287dc7ab0f4a1ae2464c7ab11911f2687787c921f610a47a64f1b9fa6410c16090be9e0b3c1478d843308723f8a314c5b712561ccc3144d119a22512a210c60508413c8e9fe858f1e454ac69ee868d214f042c08390a705554ab63028426a53f27bca3146f78f42)))) (q (q (ReplayFast.packedGroup 6 0xe5c38983551362207c9da843f04de429c3a4815f038e061ca2085290922307c7ef474983ba4b440b6921b009e3cc47e8813f13263bb21aac32d050603a4112807d061207741aa874902be53b49864749872e4b440b6921b0e9249ac4708529121212a45654749a50e2d721aac32d071a0e5c38980e9044a0ccc03e81dd051a0d542a8818710f6408485c43b7a10e3b3a1aac749076d025e04b84770c160d52753d0c51d4e0ff48634eed851a12642f382871856453c77644a183ba054414680d912123f7c250916f1f5a014c03a5065a0ca47d245cc1f300d6008a036c06d11710d5e4ac8356a7b71d2493553ab8b761f629b9c2651d094cae04c84248c6f18dc94d530d905e07b420490a88e5f15f4397451b8e22146a86cc5b108ce4774a05845c9323030c4b787569237246c4c84f75887e34224f4c04f13d1246e48d82591ef926c6146930c869f025c1a789b122f93c462de93229d1b0e8ca528de927b53a061ec83db251215fc005824d0d4d337e7bb8cde917352cc45c4c699d020aec16a8eb0983f436478884091d192d2e60f932b1695307e60f8f7518312fd6185831918d126764ce8bf49d13505ca0c83f91d1149461438bed18060c4c3294f6d8d7e16045fb947a99bf4dcca548982918b23141fc81ec99170a241cb4c59905e07b41fe88c491130b449d544db89b6148ea23859511123c7226dccdf09b63db4928831918b1136e64594510a46136c3f75367a89a246c12a8f7ca2d3142c8b44c6598ca10cc89f4cdf96ea337c647936717954176743840b20b953b61c683a31a9d423e606837d16893e1e8478f86a24f37bc13f902729c13d767ae9126a9d753ac7b88f91086a3e32a75d4eb22a210dc8b954eb887610e48a554d5837e06f4a6a46298ef61dcc31454d59eee4f721b5c36b208d534e8838fd3031a3d4a357c3a512ee3ddc35754d1a15220bc20188c4a8f716242c085f328f545d699e8eab9bde08e24b6c59f12d92d2e5a5853d18753a267558e889dc3303c1cc8c368d5f025c3574eab9d560b0c77050d9a0e245d416190d8a1c72eac6068c3726ce2d1285bc2651e4142a685b90a921c550de2dc87d8a56b102c1ff8e88a2af188495a50a9a15242da1e2c0f907893b6e94392ef08b900961ff840b004a3b6a891d1570816100489153678c7238f2655ccab16d5345e2988d16972f15ac5cb87ee8a47148c9b38b708a4714f42918b8ea27b072489e424b84961a9a928d437050d428e12b90a28847144421150a5a01210e47844ff5886a10ac7fa4ecf9dae3b3c2198e5c80af4c0c02b4f87a4a242924c1cf87130553061bb95329de3028c5d14ead814a2a22572d3e315192b365668ae49d1b3a3477882c31d59192e0088a510c9552fe1e382149f47124c7d1532b8a76151c5a245e18f1217845a952959806514460c4f4ba8ae0a1a5cccb95173131e61ba8c78902b0b1c40a4b55874a3d2a4c6cb551319450699589ac975b4e0c5d646498c9245024a2c7ab128936863c9958e890b0e2c6d04147828e1212620c0d51881361e0fa8d86939b005c14689cc99ff1dd467f4055806e01520a2c68d02893f2e3ba8fcaa167072c94a508d8c0e42ca7a5c7a321193d0e3a18f4a93c707dc4f146698b6619a279ac3a11e853c7e16790e086a34bbc1a84c4b935a1afc0334b55863a312a557caaf1789258679a8f1f12c12cf6a968e8486d70e0c59e836b16a952c610e9027051d4396977878898eb0ddc1b5838518e90d76156835d05553f367e690e5031a3d1aa57c38306ee2da2882d18321f125064a080229ec33d8412f9104a94f02ac0538a10a0df12ac83752cd8c065294966435186a21e22a4dc32d12c5525630192cd29024dcca5250f783aa43daa49c2ad0556042c91554878472424e106828ea08f2cf48498bfa879b1e942a783cc9fbf2d0c6158c15180e309c3ce859a9faf029c5034f359e6a25824e1c20d287926b64e18fdf1fae26b47ce4fd785960b247d449c393863f5c82382d71f353c5e3ba8f16a8bf2e6c2988d188d071a0ca2f548383b2520a5cbc53d0a462e5a7efc2cd058e0b3c7ef5485837a145aa3dc215047151e618082ff28e31dd4a7f546d844250f2a2fc06716be2edc143545b809223caa2bcb3f063a2a22a2acc0f063a2b0aa25cf7705513de67bc8286954f18dc31c8aa6a8930e9417a892aa8773a5442254379832136c60b4fbda31253447de542583c24b42a10c03d02ce01fa9f2c00d28753e1e1d182a89bab0184aa64b479fd20b048684b2f965e2d1a5d6c01727c22eb23dad3e51f0d0ede1db87b4965f2cbc59f8a891baa2cea360c6c30d8150762b981b52aed506676c82c31d51413e3f8894e920b1ccc39f8904857f40cc82782bf20e924b6480892ca82704bcab54db38ade405a493cdb3124d5046092875ca7f300b401b8e6aa76f37a435d47679bde46a49c54529889614a43b3520f980e31bc1b68b6299af138466b50cd880e100486649fd89ee137c4fe51db85e60bd41a98477038d3de6a6a8f78a34b469427984d9152546c61f7930281a7033c069516b925631c43c44d1393ae11aa3c5c7750f151f0e23594df08cd03460688dfc8b1b16343e184eb09a6344a8a0c3ef2281459e0b58407080a34fa31fd38f0c7d458e78b84ca9b67128c24984ab085a458a4a4c9491b6541f62e98916925b) (ReplayFast.packedGroup 6 0x51243a280e901e203d48be865f001e54444cb896106ee0d12233c097029e0534112800f0fe2119c27ac329043a253a233c28d276a18b42dc86110612003c1448283066a264428f834997623b821a2c28d2a920d143db85e510690d16007828d0fde179427a426f83aa076c55b414f81ea03a410e8289029a053c194800f071a0d140eed3a122c9053e04b826f01ea03a410e828901e20a0c0a682252512013c146862d0e8e003c19a8467251210fc684873b103e0c241c6814f22d6115422783490cbe3fe42948cff1725053e0a7928728c6032a0a7c38d1a1225647fc91b3037636420a6c097044a0a340f28461029a18b421f93b50f4a0a0ca9880f105120874074814f23b64e8496683f12512246a0a7c28d0c5a4ed421f81e5001e525419a87f307e24a249b3414d812e0a34316881f0e8e537a04bc22505120874074828301e203d40ee8097029a0ca418491fb13be3e1c146814f2bfe2e5c27991f6829f2d2c3da414d8d4e003c5f88334812f07740a780f501e20a0c1128461029a1eac3f983f30ac6025c353414d88c207740a780f501e203a410e8289044a003c353833512ce053436a83f092cf0cd40a6834f27e60c1a493c46108211ed61468967124d07760a780f501e20a0c0748289044a0774a3183970f421ed42f34b939b1e2e4a4b3d4b7176107760ee82a68f6b0d2c6a780690f110d261a58d4f069201a44b341dd829e03d40788283044a11840ee87ab0fe642ec1f983f1001215f48ca930c83bb11840a780f5050603a410e8289001e077419a45e7a152102c41741dd83ba4e841f893f30bce1ed20a7c289029e2e648fd89df1f0e448a5ccc28917312fc60a6904f069f0bcc1a7414da74205341a7c34f038d2e66007833526062c6a153c00f2669053e1128283043a0a240a78329054e2e624a7d3a1129d2e6600794e2854f03d4074846103ba519c9d0800f29760a1a0eec28d03ba1e941cb41dd85e63ddc85f82a720f1053e1b0822501e203d414180e905120c24007828d066a053ca6881dd0696519c5cc851f124e2ec430e92949763003c1468bf307322adc5d381d501b92e66abe8396829f42e400783350f561bd436594d1029e353a3ebc7d71ff50a861508ce90c3633925cbc00f051a3a7c007828d26292e560078b1a95a310048af49bf8802418a4cac6cb25e9249e6079451186d20d65cb945e8f6f2e645ca8d168e930d6c3bd91fb201d1a0e1db81551e091776275828686af1ddc3be875483bb0d0ca25407d887e4ed45f84077846605c2007c0f3001e01dc0ee81c52ba901de079800f176217b48b3400f81e603c403e817106ae4dec0ee91e70fba08a48ba835700ee16cc0ee807d02e605040b8880b0452088414482830fba480414688f30016003c2ee868308c243ec3db8de9276e1ca484f86a68d074364341941704c250c2341c5e3282e316c4ca8ea7056a0b8c87184e517dd17762d98289051a322c3a189591e861cdc47594cd2685136e38987a50ea901de1ab807d04520a240ee828302e605048f387dd02e2480403b828d11e6002c00784db0bba1a0c0338749106a16c48ee862d276a2b449198fdf208e249c2698c16906b20d43d585eb0bde10f4633835b049244b241ac29d049a31623a4d2350d1e4d1ca3d45dd89b6118403e920103ba0d5c1148289050605cc0a091e7051a322c4b587a50ae6337c40f94310e923f7c2698c330c3a305a26dc07d240207740b888f3001e002c1ab8229050605cc0a091e70fba01dc146846721b2136c34185dc89b708a4144828d19160e3438984db0bd617bc82a957d08ba4fdc4df44db9eda136a341d44b0d7e1a542c788348bbb528c35344db86c2178c4ac824d250e42349ed84da86af01f40ee8173028204f48f387dd02e24804146936911e6516c89c800b04720a0c14480630afa161c2c485dd049a3cc4156895906ae3a34397858d0d06019c230896b1fbe411c21293b5124e4942746c6fb2b5a1af2744cf2d0e6a21ba740c5bd0de249244d94dfda0de445a086d34f021a583a60fc7a529bd2b2e42c83f693d3101c2028e8e812f0fc4a7085db012d179e2c4941b268101f6078807c8943030c2e18c6686ab469c611407d865a52b403e81dd06aa0f844b483db07b206ec005857f0b020a0c12690a712b23a021aac35508c20ccc19694ad00fa077414684a1044a08cc07482830bce337c3d28b5c8bcf030c2f3862d259a25ac9258dfd136205b40e380ff11e6002c0c449b182be27a22f3cb5d12d61e942f3921b020223cc00581890e263a343aa45e796ba21ec3539233297a44849af875489430d542308333065a52b403e81dd051a0e5c4b587a50ae6207c909822520ca08cc10e80e90506337c4d88d4f2176050c0af85e7094126c61cb838d0e26256490d91791cea53423a4d4171e4e3a221aac35507c20a0c740807d03ba0d540749369243652b43a48f8b214d1d261aa8283065a42b44ac435584660ccc19694ad00fa0774146822501d20a0c1aa8467136218b421f90a7292a492c3a449b19596307c07f815f22f223cc0e3800b136206245ae875b258a1c4ca6a872f26ae48841ac83f71db526c600d89b0983f2b2c0b6921b027a1d245ae875b27ba48ca5aecf8729c92b2e2a8801b0e9126c648686a68e930daca72435581d20894199832d295a01f40ee828d071a)) (q (ReplayFast.packedGroup 6 0x4f440dfc7790f062ad437a877f07460e840df875512920a1c1b98e0b1c1d25261d183a118ea252255ac1211bca2fac1d2880b01e208d49b2933f0be22ad26f2c23317d52ad655a83a5074206fc5598df297d749548b3925517d506fe55a81bf074225625f5c16b013e2fac55a84051bca03b423382571c9130de61b828d14612fe61438bf90626304a482c2132789049e2598037024e48441eb46618b6e19844824c0180ae122a5fdc00f08d50dce600837306fe2fea7f3c23502e13f165a582cd056a3f042498fc49fc729bc95c8a4a9fbf003c1474faf801e480404980d692f7202c4bd4fad851e3e8e13b82389f170f849bd82389eff027c06f4f758522420a1f4c78307d24d927b6c27b1f5d353e0dd81bf1a9d078e3d381e29d4b3afc1618ea49867458c0e2856683c7078c1df46918d2230ca7a2c1c927250bd63ba82f513053c9e3d683250e593bee33f92ce86930d247bf43e78a620f9a77ac1b7038605ba121c0190016090c0664eed8b5a00ac9dd4edb851e0ed411c4eb180c201fa4e8c9d121a6101486e8235080e3ac24e8cedb206e27447a2825504c6424486f8675286d274676d903701e22744848825725d2437a490c9211bdd1bde36686f69dc3003c05a4edd8dca0a1a76dc3e121a6089c75882290812437227ac227044a13d2767c225044e085c755c3e106e13a9e115806c9d3f3a7c77a84051db13a7e203840b22a53a762b38aca9c4b4ab400c89229bff37fc487431d9c4a0c748ef91e2863b0a1c18e8c0698cf030c3d085eb0bde319a74dc2c71eb93a3e358872881431dd40504df18e821cd447e932e9bbb1e6437349b38e5e16fc4d94db18b0e15fc96b89a49b2340147fa8fe7085e3f8a68bc55f0aba3342107c20f051d0ef63a98349077933fe0f8828f042e416a625c9c5051d311e5168ba9184e276e615817d17f9213642683d68f17311c23547498cda4ed49cf43bd93b61d4a1a4c70f0e1a1ca2074c1c326b901f603e8281077901f61de83a70b7203a403e80b50cea16ec2db85b10b021d24316847108d607843d2864d01aa25ac2b98c3303d2207c1a487f111ce3f7a1a4c16706911d26097867501d201f410e83bd074e16e42dd85b70b621604316847108d61e9432680d518960f343a48c3329ea06d42b8878b25ea132c58d4749a04e04943ae87f11fbe239ca0981e9090e130482381b30e91312e33a80e900fa16e42db812f046202d42d8881f1cf24e349f843bd81d219d4147807d01d219d41908231077a0ed41d085b9016a16ec2d885810c5a525417e45c1865a0a3a03ec0e90cea345c3fd828f01d219d4235807d1a2e1fec2db85b10df603a405a86750b7216ec2c0862d0f4a17045598cff103e15c42a78c4b03d204bc4f08fde99ff1fec2db85b10b721bec559812f1cf24e34357cf53080a3d222e0cd170cea18b43d280d50c9a01f41d380e90b7616c42be820d13864cb411c940927ca4ddc2e08cff0a9e3fbc9a4407d874e345c2db85b10df603a433a81e10c5a11ac3d2896b0c9a03542b98d8f0d5e01f26c7c1e112aa0ba49ff4d178cea03a42384d09a6ee3aaa67fc75d024a087c8134ce98396028c9174cdf84aa427265ad47f0dca1b8483a4ae995d23a724a0d19d09211ede64780ab16d103a607985b10b6e03a4144800f191601b2074c7b70cea18b439c881f001e16e42dd85b70b6216142c0857f01e60a2407880e901ea0a0c0978239040203dc37d89ad009e0a1c5db9047266234247bb82f9042225023dbc2890f6d322e1d290d706691ede00780f10f6e03cc2db806d0b6e16c437d800f0cea18b460f933498b71bec99a47b78b7616dc2d883a521ae1c9455983350f6d2b5e0ec8ad6988f48a41474c33a3b634225f9c74b0d692d2e5a584ad1f452d2e82c84971f3d26f61198b4a8cc31e8c2d987330c4619844de932e83e7080407b81f324992fc6336907a9763131c8188bb10f112fb6a1883b70802101c89884331ed12ec628288d6973315cc3d7846a8d5f083499686af248d2e4eb06874f0df52d2e1108370967b02fc31c8c46965f0c1498149bf8c02580217ed3f129ca097c12c82fd0816408a4ddd03b21fe3d224cbd49f06021a342cc4991a62643924b3c86f23a12586300933a929f3bec78582571df124de7819142918f5434463491b918e49a49934835986e0c5c59147ef991e2bec18b8c188f6f357c6d882551bb91ed6188831717d91d5e2d989368dab461487984932205182e8c68eaa8baf175485844f5842e0dc2233c67526c9035e02d80d687370184a10434f880e0fe476e4349a9ca4fc49c6825f1bf90bf659e825f1d35064e0e580a50325025e17e8621012d0d1695a89bf1d1d09be1378ac103a63032036c06d001e04ba17bd3a116350bc6305824c81df1e2417b80ee80db08cc0364183999a13dc57a40b98cbe175c05c414f8736508a0a6c4290409025e30e8cb480db089404b814d029e0d141a4846705e20bcc17a80e9050603c407a834f038e013c146862d087e45f41a98df1030601b48b587450a522582233c349012e0a3407480f51ee90d260a7814d044a003c3f884f5044a053c3f8814d012e1844184800f051a0a24141833517e60d2428f8b2f0a7214fc8fd8757185d0d261468348868b053c0a68097044a0a342dc89bb0c5a10fc3ec85ff0c02119c1ae83210652) (q (ReplayFast.packedGroup 6 0x228600288a0912f001444b46ed800a1bb2443c005110d21be002886e81ff001407f4789800a1e220e3c005038d1aa635484ed09c233ea354c6a9162d358e6b18d691f4636d49414d6981e252d26b1c00503ea1ae484f86ef0e5223f413d92829abf3ed4160908a9ab70ad41668fc71f820fec7e14d57856a0b347e34d43859e278a4edcba913b628b269fc5e5050d34be0e892be9a5b0cccad64d21a926492a572cd2109022b92693c03d2321348619586cd191656b44688396991708847104ae5841638840079092914f1184572412d800a00f44538163025930561968c1515722a3c1c1832d025e2cbc6384c15865a0cbc60a828719162de260acd2109de3052690c4ef065a2dbc645c12f0706045c638c3b508cd201e0e581cd15c6003c52347b58f6a201a608c005128e44925f4c00502e201ec8924b2f965e2bd49618ab8965f045c08c8c149613001493b4ae586522cba101c44f04052b3625584ad13c5272600285b10dde1ba42f5892b0022405a4dec9bd08020fe476049bda226101c7614467931a3f6423392bb1e01119e4de8f9d08ce098c7ee49bd931a0f847ec498d880e39c420282351fb522e600291608ef320e4228854f05451c9603e87c688cf1c9473884671fb655142028fd88e4b4a242338fdb08123f62233d289046a3f642038e7080db00140364131809604c21d3c3a708ce414c131912e88cf097c1329076874f3c947ca82611ecd0e960028e7c85670b1c15982c91f310e8e18b81171822268a1d0c9c918a50c4e53a8a710c32296214cc66b18e1071603c807b12f906e60dc93df159e0c4c57341b9a6422c4a07bd0351171001607b8201053206e40e2823925ca00120e2c3e1000906e61d181b907b600120dcc0050096010414c81c503720e840b68c8a8747576400242999b9200120dfc98d159a2c220b5c3e1047105366fd94fb15c9020603c807b00450016002814d02d634fc1138299010206fc6bc429982d600140a68d3f053205ac002814d1a7e089c6df82631c910a66079846682d710140b540879566003c9924005845240dc002903101ee0e8c1d283a103f20a640438d811ac6371c6ad82c304662fa46af42e38c0250ca14cc235000a053412f8d2e829b101c0b5400582d608d41148d27045208cc11a903102d605340028263080e350a002d3c102d603dc3bc81b9074e021c6c08d5f1b8e35f46908d5b1dda095c17183fd0ff2355c9df82991ad2215421585f7000a40b485d414d846a40c411489bd046605ac0e281b9074e16c4392881f0f8e34b40438d811abe35d46b684b1059e0532696c255080e34b281bc23502d6349e2038d26a063027c0df82290101408e39a8741078d407647586fc9f273e4ca92500f9dde102c8b9500d9e2e466a805c50302491a4e34988e68f8f18043e34e258a0620e47124f939f2609848514f93a03a096c8244f8da74a186c3c792189f1339549b98e909ee34a1c4869121297a03a43c44f63801e06c213ac63904e93ce62cc896f12561d62791c68d1e713b96632826303de432c1f09062904320848ca800b001a3c8a740c5a910ea22fc7c64c6583de432c7bd92e512e710047324337929a42a20f7c61118ca10ac2198ee103f23b943fb8f710c4209848548f6325ca16a40fc81ef07b60f64005857f1f4609320f7c1f51af207bc7c991930e9e484c005836f25de3a020f7c5ed1e1250341ed83d91f12002c2bf8973049e3d0419b81ee816f023c05b4f8d8c42549a772cc65085e10ac8a5843325763e32001d36b000601d2770cee11dc93e0e07883729dcb319421584330fee3dc2770cc6508664aec1f08f2098cb3b847c1861118ca0f8413190689dc33b847725005844e05c234ac14312061a527fcc56f0e8215627fac66b08e13b9607892bb227e101c9c28ee48f071e043c14fef837e44e26a7c1bd1a9d3db63038f6c8eff0e248ab43538efe0d4a7d4c1b51f5125c60df897085e30bc494b4865837e2192751c7a51d450bd63c082f49d63010475849bd846a26f2074c78101d12a861c58aa0926f0f4c49b4fed819e55fa211c1cf2279026604c84229f970a346f94fbb83b615aca55800f2905015625b8054939f16cc97541458b6605120bfc3a302fd1e0e3c18fca8d2b003c4e743538d2a0d4a2ecc7a30bb13ea60e193749e1b16cc9a14ea38e2253ca73ec9470499383e19986fa9c171ae474f4dfb8392072c0e689f69be701f43ec47258c061c947514de5801e11c26e5cf2120460964aa44ce78bfa193a265ccdf20850fd626584c90bb60fd25f5cbeb0f3a1e4c6734beb99221e3c64a49e393c63fb4203840517d531d607680b480ef08d403b49e39b92278a55ac0f308d52556118895493c7402c55a8c7513c639f263ad2e51fda08d4202900a97d739f411a900a956b0f847d449e38fee3c341318255201a3eec2048675286e3fb24a9c5b129b617cc83e9328929751a4838494985b2081224dd1b713c650f2032cdef204e019489342ffa41611c20a4c14905fd0fa61f4910522150fa61f49103093e43ca1f4d183093643c21b9c04327c204ca0dfd3c701ee08040df8233046a4dec1b841bf86e603dc10081bf12920a3455a83e907460e946e591411bf525261138952837f0dcc07b8201037e089c4a58370837f03dc100809f047206fc9d98dc70b020f7a1b9c2252702) (ReplayFast.packedGroup 6 0x34f421895c69b1f15742ad88f9086e12c4aa14d83885a105442d91aa903b19f440e48838abe156c0c5815709f2220c0004d499af608d46914ce99bc6094c7004c098f5611321a9c3530fee360a5efc2a3033e15bc6b44bd78b761f1a215c6751be50d4e1a98e5108564a24715442b885635241a98e510cea102472785b104521f646e182551bcd10ae1a98e51046a393caa28bd686a70d4c6e182291c9e0d4c6e1842b1a9210241f08e2a97b7223c2a5442b86a6089c6e1435397b638ac2038352882710ac2094bdb84c64aec6c1435386a635225ebc4051c550d4e1a982631b050d4e01d80ed04ae468c6f343038ef60d4c1814507a4424c040f087ab0a0e58325eac55b0eca15746478c8d17ae2b8c0f0896b17aa32525eccae317af13b46444bd58ed606a40d18b611912471c6014bd389e613645854bc9a96e306c3108c3e977f3b84a1a46d1a82a418208ec6d102392eee8d684868f0b1b948604489921239f422c846b0c861e14a358488975319bc4a94b35a2761b62562c1d72ac12aa611a8c38943b3f144f04985846a43b2423c8271c151c9e119834f8e4e10141a747278e4e10041ff8ed48e4f3b3489a45f186661ae20e2c56307e5064e60484d3180d033e0e28aa9019e064c7de8bbe87a3211cab1429ba622255a0c9c1c51552033c5d48193166a045c0978297143a0e0c233838b177605e40ac8ce883270a2c59a8bdf17b60a5c50e81c51552028c30d80b50c5a2ea4097943e819f0a6c2f88bbf019e0a5c50e80c1038a2aa469787cf0fca071455492dd0a3e2f2459a83d11751033e5e98bc9052e28742f88bbf038a2aa4039845f17b6064c5ef80cf09c22f520c9d2dd0a3e079c0e28aa9052e28744b58ba9166a2f5c08b905702f61f3c3f28192819f17c45df92dd0a3e0a5c50e81c5155201cc067878f0c322cd482b87d5117649e43c788bb11ba196439385e30d321fca2f8c297143a071455481d11fa20eac42287d500e6037c5e480a516690a6e5ec8fc3038b033c19980cf052e28740e287a105362f6c2f8960d016a147c59a8bc9271a187456285e30cb222ec3f591e1130a3f445df45f185360a5c1478bd9052e287414d8bdb019e12041b08b3523d614f45e4429b838a033c2f8828b177e0a6c5ec80cf231613645ea429b852e28740f0896b08be3f445e48bd71cae2f4a0e2c297143a2f7c0e28bd91b1e2f6c145845f177e2f2414d8bd29b1f033cb06851f0f560a5c50e86510c362cd405a80a30712478456288bb0bc64b9a562c6fb0dfa57649cb93f12bde50e20e2cbdf052e287456281c517b52f763949222958b033c2f884d91bbe1b2c5ea41c5a5522cd2067c297019e0714145846a930b4b7428f81e1052e28744b58b351752374c5eb41c5819e2f745df8bc90f320a5c50e81d717a603040e283b3108a1f5405380e090db158c6c541c586322ea2067cbdd09ee2aa426f8bd509e22f645e4810d052e28740678bbf08be2f6c2f28795038a0c244878843116e196411981ee838b2f240868bbf052e050ca7781e1143a07049ff816f00f601e4088898508ae071c0bb81c5158a2cd4a9f8bd70a6221b24c2c1430992269c22e40cf97ba13dc55484f117b2137c5ea8143038240847c093ff1b1e00f40678457134e2612086c14303c2113c229810d038d408619684f715514076206865ea02f2c3caef8b86852f0a0c14b4fdd8476099a7eccfd9159e0c2c55d4fdb86ee0dfc6174fd9862e0c445f74fa9965e2dba14bcfd91f8e2f645e48fa9001e2aa40e9828d17b60a5c2308bd29fb33ea47e8c37717513f1e0078fc389e62aa27e0c7890e2210827dec31717513eae30d925e9f530a241418bbe8cc31d34061866081df084c108896f01dd3e76118917a9ee33dc43ad4f97856a0b3c4e84f77929e09741318f968a4b3eac29289e305822742292c2c30a493dc69f68752867f474c19f817917091a5691d9408800b001434a4e25800a38927b3c00520393ce60028f389e8700147b84169800a05a2330c0050cc1254e0028952812b001404a4947800a251a4d9c00513653a9e0028ea69be300146f84e9d800a3a725f9c00517e509f6002827c9b1f00146c74967800a259a4c8c00513213cc60028fbc959700145654691800a1a42077c00501dd3ca6002945a9d1300147444f0d800a512a35ac0050d69178600285e086a300141a84f01800a52526d9c0051b6524b6002892c9d8700148a3463f800a18fa73ec00524a5176600285d89ceb00147d449cf800a273a738c005267939260028f0c9bf7001484f4de9800a4ab26e3c0051eed18a600286289b7f00147984605800a18126a5c0051a95108600284209b4b00146f444b5800a12d246bc00511ad24d600289348acf00142b34d81800a40826bec005224935e60028f289aeb00147a14d6d800a3f426b4c0051ce930c60028da48a0f001428349ab800a26aa58bc0051861039e00280e68673001419c4669800a19a2247c005091d204e00288128ac700142b14859800a216208ec005023924be002892e925700144954929800a24a2491c0051245245e0028916921b0014486490b800a242a174c00505d124260028908920f00144834903800a240a480c005120123f600288fc91f7001447d4063800a018a2b2c0050ac923ce00288f290f7001443d48f1800a23c2475c00511d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c05b8099006235fc6bb8d23086a12c4ada847b111e00e43dc88551aa2104c6b782191aaa220c6b58405067a35ea016c02d01e202640ab402d816e0264016850a81db16ac076402d805a0d4c255849e8af710d4ada450b81e2359a24fc0f108f70d4c2d58099006235fc6bb80ed886a2134ada40b786a6156c24f850b016e364c257847b001e03b46998155161e003c2b08461160511ee05a849e816f02dc9e9849e816f127c285857b1b26010c1a989111c3611ec43c885f016e378cae18e170b3f03c4add457b86a6142c4888e1b08f621d445f887d0fbe19fc0188e270b4a03ec2bd8efb1bb223943708e23243a34ca2bdc50b093e0d4c16c82d11b6e37dc75380b48aeb101c1fc8d411a6e113c2ea91691025142e2858575080e34e42028d4107f234dc22785d722d20a8c2b885628aeb101c1a984ab006235142518405007235041148d288a170d4c24f80ed270a4e8c25584050a1608d471d450b81da25c4018850b1b4e368c251822f00723612285c031006e128c11a8e4a893f026401883531afe359c24f8d4d006e12dc2518d6f080a35ec203850b1a45128e209885b2885127e04c84a31aa20264261809906a612ac2028d7b093e35cc0188d7f0b4a08dc6b086e1059e15d4425884f10aa22c420986ab103a35ba2bac09906a600e425584051af600c46bf94431ade142e1fc833d1ad5127e01c8099006235fc1a9849f119a11ec74082cf1ac2101c2028d23046e35ea251c0990946130e2038d2289470264117839b880a35ea04cc353094616942ba8099006610e44668d8307360f2471b44218ac2157465e83f9089e38b21e4c55b078a33221cdc57501320d4c251843907360f242d28d83080a38ec2038d39045e10821cdc0330b4a10e41eb884f11260e6c1318dbd080a391411784071a790f262ae8503198d02662518b1701320f841e484c30842142c8658e2f07fe39149ac84011a79142e2ba84a300620d4c2ad87230876098c12e8dad024a333c7518cc8898720846e492e51c76102c69c43c981322c5c25183c907c210861318dba879302648658dc925ca5034720859f1a75026658b857506a6128c2d2855d0ab6385c6ac80991c360f2433f847b10ee1f0442b84210546113c70988831b9a130c09289dd1bc617e42bd85c70436388a261cb171c2e10841a984a30132386c151844f1c26114c2ba847b10f222441cd8e1f10ee215c6ac855f0ab6142c20f8cfb098606d426444c3910637340f881c7043618c4711803f080634ca210c4a30aea026458b8e170062130c7518420898715d404c8b171c2e15842ae855f19f233b4086844f161a579427b8d04884315841e2896d19e62df430c80a52b9633c21e2c5610abe331465c844f021a57940c14099962e385c2ba84a300620d4c04c8e1f0e4610ec12e8de3078a04947518cce878b156c6644099962e385c2ba855d0ab6140c6808b171c2e402c6f18083094617e4281883924120d4c2d2856f0ae2240424792391b2600bc04c844f1c260ffc7118057044237b41e28dcc8133026421084c3038d35666db8263094535262278e1307fe1004adc8e2299d3098c6db4b178aea128c219855b04b233244b6c461271915d625183530aea12ac4b685ed020a098c9fd8db692db12ac2578d9307c2098c6c245758aea12ac48845758bda12bc2ba4911892a386a441c5610abe4e42440c4330872385a2cfc4031c5915d6a068d9a894f129c1a94549810a15842ae84312b6213e2251c0310946389c2a492e51a89152601884a31c4e102c6e48e4a894700c41a985ab095610146c18e4b1c7e106e1fc8e35067a101c6a2439b887656d212cc5611971055e0798d22806309640ab92890fee0d4c03e84a3006216ac2558d831aee10a42028d7b0cda0e6c20389511a4608bc6a8439b8aba156c425884f10aa224cae185750a9100c603e855d0ab6359c6c98e1f0862129c20a886310c2200444985490e42380c6db80310b3e388c20583ff122234cc20d8df701e60e6a2cfc66d269609546f144a386a61fdc94482590946106c2cf83ff0802388c699866d045e207c6f98ce91b6d167e1fc841b9c26106c6b544a3910601f4331825902ae4a243fb835312da24b42518e1b092a11ec43c885f2b8622046f144a3910601f433183530fee4a240ab825912da24b458b85db083635cc251847b0b3e21e4390885f2762570c6c38d5892db364c20d8d4c910719c43a2862c8cc7198ca05459f86a612ac3fb867f08f621d445f840712da352220dc5ab0956360a12cd2890e4a385c2028e3b046a101c69c4157a5121c943fb835302ae09642028e1684b30d4c3fb8725251212bc0ab859f0836374c12c8861082a570c2188de31106387a12cc41b02ae167c6e9889309f2387c12c8883a6fe380412f8db70b76220633a87d884b3167c6e9889309f2387c9bf8de304b2380227cc55d0ab610c4ad9441b82ae10146b341578abe156c257841b1ade35ec2d8866d17e21f64a0585ff053a356437686db2b8635844308157110213e22bacd590e424d2a20dc4af0836385c71d866d0b624dc45f8940b0e4217fc14e8d8f0dda1b6c71c8df9103e0b444418e048837106c2d58d8288370214711866d0b6215842ae937117e2502c39085f50bfe0a7420d86db0dda21846fb88b105a215d26e9c4b71b05370e2ae855b1a72) (ReplayFast.packedGroup 6 0x1a2c91a821902ae03442b0855b197e332406581a924d606ec14e868b246a1e0422a84cc853b06f42b0855b197e117425f85130f42104a0d4c1570ab6086406880cb0cbe31ec6648111005a1a643b581a903461d9414e40cb82ae15640c781570ab6158465f802d0d1648d406880ed0e820f1449680cb27f90f163c08455260204ba0c7c21902ae0344088802d0ab6063c66483c507d61cd428e81bb0ab64f24209c4eb19c10fae08880d102ae08642ad8cc90ab20f16952855b18f600b434c876b0352068c3b287db053b338c14e8b748433055c2ae855b1a0208642768b1c8433055c2ae855b1a02055c2ad855d0abe343c016935727aa13ac68c415781da15842ae812f001e0f140ab8a651702029465e4157805a04bc0f081570d1648d4210896b0d71055e01680d1025e0f1408881570a9e10a410c4157a54a1f6c28a81570ef648821e2c3c5025e03441f581e1005a25ac20984298d72108636585068827044401686990ed606a40d187650abe4b8466295db19b24a9463c87ec87d70f1422f80d1000e03b4216843906e638fc2a7862c878b117c09781e1001e034400380ed005a4d5c21a93d524421dd42b99227078a10b421c8e3e878b157423d8cc686e7001c076842d086e38e21a9c405016e38ea0abc02d0d321dac2b081a903461d942af8ceb16fe33d414e8c7e81a303440ab802d067b0b8c35c960d025d0b8e91e812e81a3055c06881750ac2156c65f844f08a611440ab80d102ea063c00383d3005a156c17193570a1e14447f6841d13720cf423e86cb10de522c01e834e867b156c4dc818f005a4c044788f170b660d3a171c44f02ae03440ba818f0aba156c26395e50992583c3bd81bb0a32340468c84ef163908ae26394710991063e2af855b19a503460168601031e16dc068868b246a4d5c089850f0186159c4c0940a81a300b430080d1031f16dc39f86710c4d0346003802d02ae0344228822b031e18042db82e30e9a1ccc061856685c7363401640d18c0216dc068862e845700b422f89be82af00b45da833d08a2113c1a9845f04560b8c0ab422b81da001c21c856f005a0f1424984211c5a14242a7809912ce39020abc02d067a11441a9856f11fa055c1154353800e063c19e844f08a200b45da800701da3cbcaf2960f0eea1dec9098bf301860d4c21c847c86a71144003802d0aba156c721822b0b66124c619841d1a010cf60168bb50432067c19e855b0ac233bcaf2960f19ee13bc582433d805a2ed40cf821923423cbcaf284c90d0e4ebc90981c306a61a9a0cfc2a322d2067c2b8856f0ac635a214ec3750fd908ae00384051c95086600385610abe33ac1ea8cba831f157c2ad8cd307aa33ea0bac00701da10e421b8e4682af3cb461187791d11044e345926e81330fec00340719b7a15246dd40078132001a013d33b0b26272414e400781da00b40038e1f004e388c2d98679044237340898e1708620dcc430885d1126215c4418e130baa08a42f98db70dde1ba41318e2700e224ac0d241138cf200b4089821912c2389a089c679005a030c07e82191c4d03f62d9860102ae36ac37781750e6623aa038c02d0aba156c390874d0a9a063c700402781da102c6998027045636dc038833d1c4d01c61158ce8804f0ffc709840b1a66178c00380ed01fa223c42a80711baa018470f802d0b6e009c3a6873f0e66176406187c315961e2474e844f097e17d470b8da91c35009e6ea802d022619c401340fd881634cc1ff8e131baa178c01683eb01fa1764338811287d703b4038c0711c4d03f62058d3307fe384c2f1800701fa03b2089c6b52bde1bf207ece1f005a15742ad80270e421d3439f8e010f86063c22784130a99009e01685b71b564ca49d48e1726ee25142188f6308e1001e01680071c4e1d2c013862c81631d2c0584027800e19d4713400781da009c00340ad889e01845ef402784c613d46db400781da001c0138ab51a6501c613195c0804f33a4114840b1c45001e076802d0ac215742ad80fd01b2003c2308d491c2e220404283eb0bee26dc57d826310c636dc3e580f31a66009c03880ad000e044c0908d9281fb11c4076802d0852127c44082631b6e129c33e868b0d1a03f46f644a7805a0994a7e8e00893f153c2b7802d089e11442848e1312ce0ffc71144298ade03b4016855d0aae1cd42148435021a53bc4408789198e1b2c23dc4eb19b910d62ae855f171e345c0528a76885303b42ae84291a922202214ccc709da2be2209c4311c2d0e6e33a874d24e90dce218841486a715c4794433d805a097c12a8e0109fe378a10cc22919d1055e3008661034903b604c8d67073608d404c84c31acd02de2db866d294202c63368669133217fc4374099abb200b604c802d016237249728d7b0816348a058d2bb005900c6058815f02ca240a016c02d080e00c2016c0991ace00b405a4031805a02dc04c803106a603b46b38e271c3e34cc0ab8219175a385a10cc42f2b5d055e07680b7094e387a076c3530956055c01680b701da34f410c83731b3d086601880b71c8e00b401b84a3175a38e2076c03106a6086401b80ed1a8a101472583f91c6a0cf41178e3f1b8210a44a4421982ae00b4018821906e6369a10cc3530af603b4202888f0072215420983f9043210d41b98d24886b08bc6dd833d1b7108661b98da282af)) (q (ReplayFast.packedGroup 6 0x3fea209ceab04710ff63cc8ac487ab0f5420384051de50f568a8840b1dad0f264f4905c877b1dec3658aca84970ef499a867904960f141188351a6da1bea125c679077a4cd43d4828d1d62092c37d86f52b7e089436483f70012004c1a8919484970ef41468eb10cf24cd43d480170b7a0f244c0820b050a4e2c1f082390dd630c435e80fd0e26225c2ec824a879323f4345864129850f166ce89731ef50ef633c933527e23d7caf782311bbd0dce7338e5504c2396a1a8c6790afe16e4b0285e680b7016c22e4325864a13dc66b432595fe137c57b4313a7d6060a179c9fd1406138453d4043a19a5682018c04300624f9a015c02b2a3d0a761668d42844707844bb41ff854625d42a8418f831e241c00c82231b8d07de3298ad3011e4c5a06bc9d701ad04d608b837908cd039e14480f101ce1a3492e800f01ce0a0c09a833505e64b5c07a83a4826b089405c86a681cf02e434686eb0f420ca4156949300320d4205cc0e70d1a1d3c39b874d053a1d0c47b86b303ee26044e280b923520d845728313026a4654a6f800d0d52518427281ff1f8d0c4e3a78737053a039c572812f0e8623dc34686b303ee26044e280b923520d8425480cf03fe0e2c4688325044205120ffcae50d9a0a3ca6f832910461aa46888e8d0bc6246a05cc10f233e300405c848c81cf0a7435987370e9a1a34156800d232a373c0ff8743002a4734a0393c915960d0ca0d831301ce2312189c7370e9a0a748e6868d280e4f246e786b3055a00348ca81ff0e8600545658343016a231214ec68d0d760a746e7868d055a00340ff83430e9e1d0c3a685b30b7a0d4c18980b486a707b420290a8853b1d3c3a1829d0b1a48ec58d4313a9be0a9a14ec6d701fa4c0c8d4919f0e9e1a34087848d0cbe116c39b87431ad2004c8ad4259886210ec773422b95322a3418c8a88826b1a3409a822b055d08be11c8285297d04d609a822b801a464a09ac38b0b7a1a340fb822b189608ac34682ad07160d0c2de941b0e9e1d0c39b81f711ee03f47d8948905f6404409a92090c8e0a3a115c68d055a16f43a787430e6e07dc4c088f71b623ec2111c27904910866335878883830a3400b8980835f2b2c1a741a98fa21efa0d1c26d038227120c7c27b2979001e00390a08317001c4544175800e4d520abc0070ee103f63a187370f1103b643788b881a31cd43c440cb8f420ef202ec05d261502de74581a708f102c634887f0815b16cc47e8598800f1fdc00340998b6617542f9407190ca4c5a019c00f12e100b633785b30cc64ed4314886f2b15001e0c7803300e205d42b880cb000e03b401684050aea02b46ca8e33095a02642a78503016e0f2421c8e348133001c065803300e205d42b884050aea02b46ca84ad1c6603b401683c5107210e40588e3480e3032c04c8071006605d400380ed005a055c6d180fd1b4e236442587b9031603446ca418b8196026407680071b3e10dc019844f0315055e2028006813303b40038157087205d40c5845f08c202620c5c07104b10266076800702ae10e40ba8071006615742358451089e0264115934f0306331c3d586cb028e24a204cc0ed000e055c21c817525ba2f542af8cd501322dc20abc00702ae062c2028e44831701c400380ed086e06345b74157806605d4003802d083603f6300866f034a03f460f801681a30ff44418d2504463622038c0cb01a2001a019c0cb000e00cc03880d1895a055a038c0ed00660dcc0d1841510aa212c43088930196001c0688951080e01c46c2822f1a4901c60c58070834700cc1b980cb000e03b42ae855b1c72366414e818d0a96224c427861512a2101c71d8dbb031708bc6e140d1800e03b46c185a10196391427c8da2806705d4068854f0ade147c0658007005a062c2028033095a124c10c8d9b0b6619e42828967294203b40658da704c608a46c2403381da001c2168175006600b434c876f0ed615842518cb9199e195c22f8cca831705d4068854f0196147c00380ed005a1a643b58561034606bc3b28d99053a06a471f843916de32e4667818b08be1184395831311ba101c6e841a982ea03442a7800706a600b2068c175000e03b4016855d0abe03441e2842d087238fc2db874b19f206a49d486cb1b650f162ae8cc6853b032c00384ad1b31034601680d10e9e155a068c5570196001c068898d01da00b43a582651b4d05d62ad855d02ea001c14e83d519b50a762ae855b1a0205d601681750abe156c14e8cd30852158465f8455086a0f1466485591ff2145c388841308ed10d628284bf1ff21e22214c5610ab60a7465f89b902ea00b42148505199215647fc843513de3fd4670800f09de2bea21ac55b0abe334c3c484138d96104a214c3c50ac2156c14e8cbf0abe334c267948508b90f162ad829d0ac232fc2af8cd302ea03b4281844f2bca0f14238800f266d0f162ad828d27f90a7607680ab0ab62dd4003855b053905d600380ed0ab60f1421a842902ea2dd221ac0ed051a001c2ad8a5d02eb10dc0ba84050cda3912214c0a301d90f162ad83c501da0fae7b193fc878b00b41b989bf02e90a761ea8b86813303b43b7818d031638bc04c8e3c8433032c00384ad1b4506a63a58934831f0fe40034157894a367a068c4ad000d032e00380ed005a03440ab80cb085a10e41b98e3f0e961562065c02d031e) (ReplayFast.packedGroup 6 0x13248d7884b10a6213c42a88b1083202cc27d8f4f29ea3cf407c82c500aa17321ebd2891e920f5c78a8227080e39621ebc5b70f8e3d342fd80890cea4e5c94487c91ea23d2412985af00723d1c25283d71096215420c80b309f63d3c9ab84c90ba20f3479e45d1807216bc25283d710a6200416081fa8b8f43042e385d107c23d222e8c5c7218217441138e588ba310242e390c104523d4a2e3d0c10b8e0f844e545c78b8e43042e8825d1d3208a4204909c8ba3171c860822907a640ba2e3c227218107ce3d08def077a07cc85745c1876e102c5df45b982f24c1a2c9d5491b96094c12f8f368b0b119c65482cd1f99159e23394f7059a0adc815449fa256126c97190728937098485b449380f235f21f3d20b0f62379202dc06100b500fe01f804902e10f3634680b90d790abe811913a854b164c2c2862a83c7077c20d8ef5256104ae00785c0823b047414581b90ea20bfa08ec11d00461d2c37d8ab300d104760dc82210acd008e3a880c30e72008c31286230239008e0dc875105fe008c0dc87510e96078c03486110ad25114152806f27ca089c09589ad050e5154a2b85e50cb2472482b42a5804601a40dc81e30ad251144a980b5054a0a3c84989c30472029c9d580651ef90a964a983e1290d078e3a287390e96415447b40238ea2030c3a584d303c6008c64586f68047008c3a8896303721f641479093204e11aa011cba90ea2258c0dc80c30b0218942dd9093051e4a3c92382390f0257d403d80790486008c152878a8487006412182ae83c719945aa41b98e721d443a2874b03721bec03481e3089a415447b86f90d8e08d40078fcb0ea2147c69083cd08c24a24af1836b13790f3634d88231c2246920dcc0690ea2078c3a2874b0b8e161c2bf85fd093e0f34230800f0c220c4c58d849b062a06e40df8283015613ac276849307ce2c8224fc5c70e8a24ac00780690ea2078c24f85b88b8f01f43f345b98506003ca55828d0a3e18440d08c4f01ba124a2cccfd7086112fe09793d709910e867dd89b516d101a63a28739074201a42d8851680d30e843a887450e721d2c308859924164a242b8807d21da198c33a8859122e01a42dc817316360c4c24d84bf0f761fdc357938d01560a0c8fe45b9a1da4ddc63a9405097e1abc23087bb2719166633a8471001e4cd41d0c5990ea2147c33683a108e216e400781e3122e1b2c41183990d5116e607a8ff487431d2c37d92890ea21d2c1e68c09074219bc05a843f090e1eec9c685a59e92101c11a8e588b331d2c37d43a18e961ce43a880c3051a10fc1d092890f42245c365846111f61bec2bdc2351d6d15de3d3838b1e850b2e31686cd096a1bda164c2cb0592278a2bad0c9031a3cfa06bc017138a035a2b3c42b0cea11ac23890270ff60a3a2b1d35b1b9e25bc05c86ce8ac3463475b455f9cb2101c7a4455d9d4a3a0a2adcd0302f611e201bc03927f100a601b8035005115362c391be8a97519409784668a934724697451791d64f3a28ac0a526a5144e7bb894f1f4e09547dc4511965201cc54144cf85b20a7426743478f120d1c48340b1816226b2287d15922da100c774450b85a60b544f145098a86033a27fd2a5097e473a27cc28f0442191a066d3e12346033227ac3470725133e26792e51d7d133e6e4840b221d132626484f90992133c27a8fce899f0f84264c4c91dfe3e6c13184cf1fa913d620484fe899313d47e992bb099113d695d84f48a0f0244023c0472389132626482351cdd13fe1138e6e89f308a47e944f5880a3f3a269c00f002e15f42c38904899f09542158fb4899b0d0c29244c9880e3f3a263c6eb01fa1ac435989c489871ba430280ac894f129c14e939a894f3a0c9fa8e6a894716ec9d58cfe893f1b5c8b242118e6a1d043c4414984220522249caaf153e375a00fc179047a007a23ec23100d911ee30d8431100e2b8c1c4847b25961da494d447b8a8a2bd2209c679082510e69208ccc886310e4218445b8e36488a218c43108b5118e079893a88b72de45ba817d151e13b45b74435a48a23ba0bec33302fa2d8421a8b7109a62dba0bec00f141a0784240828b05020d845bb8b3308b62dec1c5896b16ae05f45b9445b88c62de4328845a88ef4e941c292032665118e14082891666283405f8639274a22ec3ea84631a5e2a3a231c32f24160a045998b410c724e9445a88c106c2583428f93330d462dba22dc45b16ee17940ef84df16e213c45ba832d23d200143fd8235044e443222dcb7708b62a3c0078281141a2ccc05f88110402116c5478b41061e2d3c26f95f316e1116e1448281141a2cf459944358d9610d433c8dde887313ac5b7443588b610e421a445b88622dd221cc00f08d61eac0f093d5084207a221ac3a91fbd10c62728b6e885306cc231441b83be05049b044158ffa15dc4588dd883eb36fc47340f583ea118407a41f583ea0a347b6841501e21744114828319ce1a9a0fac0f1051a08a4322845108aa41ec11981f4882b08cc20a80f104520a8c228845503e910563bb8781046a0a3401394db00da1be20facdc9046a1184322800f03ea106c3949055082a1a2c47095e508e9106e5f6847c882b41544f7855883eb07d462c40f5850603c414682290ba2193c3038ce70d4e0a8c07a828d04661744327860729b20a24a6b838d2ada41543a785571e46))) (q (q (ReplayFast.packedGroup 6 0x1322292c5471d29139e119946c84ab166412a83e4856f149415b82cf09cd184688a8b2883e30a04067403f83e200fc3088f35044e4802308d00503e304bc0fc87fb0fee079c3d98573044e08a41f081f10b7f0d3c0b485c083e30f8411481e70f6615cc0f8920b0c2e18449098db50b7e294437e461787c2079c3d9857324161d3c308c2290df6089c140828924161fdc3fd80211ca6185426489e31e66209c12e838b0c223f945668ae88c2b2cbc2184611931e4e347294607953a033a00fc0bf003e4b52111c7dd2402088a302cc3d0c0900c607880308c0b398c7698eee8bfb08ec81340d18f0603422fdcbf914120c2c18c8c6a8b7324f427289a0898335d43ab449b8936546a1b6c36d0b7109f63648f66821309dc13e403982121302015c039005517e60e488068bef16f4a4445f58366353a041c28d0105134e19384d28be71a3c73a45d982c226c22ebc1f1136514b62d98df0899b13344d644e785720b447cc42b793c6274415b8524898313047c29578873b0ed4161c39d1f2e0b0c792447b9ab6329a1f2c0a3145509560558598847f029c0558a12841f18642a081f3a43e54ca0d6c23f261e069c0d68898839f03d423540f78712073c29f861b1f561da48ff40bb81ee10c2010c0bb1602008457e81f305120a044fc8aa50c7202fc97c843083e702ec580802108f62bf205dc1b115ea09541f28ae300422bf4218837d09ce14b457c8ea30c224a249da863715e611840108afd07ca2b8c218837d2802210c45b883f101a201c3ce89f9016a028cab485d71d16385432c880f0c6608ec05d806f080610242f185e503f2227c11c8f6915fe083c0f944e787ca2b8c0108afd08625004422837d09ce27e42d2c0a323c1139e21881e509ce05ec4b58af889cf0f94571802115fa10c4a0088450fd6201c57a920d157109561f28ae300422bf455c8377086249fc42287eb100e245457a812f165e4c7c2338af90e9e02e41c6865f1ff64a1c3068255062510d6218812f0b490f9614489f9086a0f9457d443580423054218828913f22bf4905838b05022b6c4568aa487cb07640108afd086a2bfc3ca8281154a2ffc31c80bf0862496497b88ad0a3e0f9221ac02115fa0a2419789f908620a0455288ad15b60e2c17f43e58c222a8456d40f7825e03da00fc01f0f99008614581b106260a344fc845f15e603040108ae315720a344fc81d708620de44d188450faa028c07040218cf2117c184894515ee1684571828515e60f9455284e7086a21cc037881b00420dc221ac28d13f2117c445843515e5175e1be80a304d1160e31c81d30b06267c42285d187fe266a2e6c155099117263c290a88b8f171c97293948b8f168418945c5921a054a2d7c23b1ff516ae9be855682a720bc86081530a25169659784c88b433724265d5d90df50ef61de86f486e70dcc7c4826304be3b220cfc0bf28064a743e68763250105a6227819e811b49b45968319158d022e045808d02d112b625684c889670b441678fa6894b02fc0eb879d2ac6231c41e85e323da246411c42758c721f343ea91ed1176129413a44b1a84e49b456183191651129610082390bc6197221bc1d703a22bb220cc419086d0c3e1878ba528520a1a187cbb3174e0c3c5e2443798a2303c1878cb288332fd44ce44178c160d3a1ebc1cd03ae281a1e1ca99062e2daa162cf97282d0b0e15c8f1284ab1e8439b86b30c9507ae3d585ef10de205a0d2d4c91fd612bc8aa416582be05940e3418d887a044c911405d82ba0172093c07f11e2040409941138bd6273a017c937005e45ec9ac8f9d126e00bc1a8917a81f33dc41cb402f9e063c640178f9e81ef2cbc233401fa3da20c400f40b383f21fdc72c8ebd04aa10ac74c40898f12488c72486f8810b50f407b948a8107190c320946a80ab19d4235402780aa02cc7b080b30b8e19d40448055004e46ec84a808304aa426c04286550b6e4cec08987c70bea1b5484c90970c2e216c6d440858166171c01391bb212a0154044808304aa426c0428405099502162d887c7212e021447c884f1162212c42a84b1086e19d407c90991b5217d483d40f98b621f1c84b8855031a17d42c78419082e049c27d84470d02387407c908a831b16c40d287210e761d1c33988eb2922422a093c5b10f8e425c42a85af03d60f0c33a8419082e228c27d84470b8a049c36d85f2824f16bc2e486a505861c848458d1f1c1203e635f8057287a01ac6c54083811202cc82080550b8e19d401391bb212a10dc80c80830c5a1d3432a88f91096215403e86750c5a1d1c3e3862b207e17d420b84470f85009e01392890b8d009e26480b30b8e022402a9095058a16bc12a909b09663cec4298801004e262432a40278992095484d818d0cea16dc1e6908b01f20b0421b81270b42009c26542c58166425402a8089208210dc4bf84308167171c1f0808900aa16ec1138bf7099202cc0c690f31d7208a420494d28167171c02a808917ae0f8487784308113171c034921680ab171c33a805500d218b202ac5c71e564a247a483d71eae3d44258807d0f8e3d343e480890bf60154162884b109e22c442a8419082e129405984fb088e3d3c34b8e090d7e015cad3943c894b3cf42528e03073912967a48f570b564d8c2d28ea0858b3d244a88f1504521aba02ac5fb01123d447ab8f491aba) (ReplayFast.packedGroup 6 0x2d428f8331007e2b9407c836104da4e341f2811103321fa43e9814f09761d3c2a78c47260a0e720a7ca7503964b5207cc4810662077c3d680f9050204e6067801f0c36583440f851f06c218e44718f8d116a1c04460827d0e621a6422686fb091608d46e4943081f3007c14080cf0c7203e43098a6e81f303dc00fc01f029e2e2409c8a710146072c615838301f2583428f91e1108a0b94650817d07550b960a7801f01f2583409c80b50a3e0ccc5c48c2b070629c405181cb0502033c96a87cf0fca0a7e1f28111033103e65c48c2b0706007c09c8a7101462c447f080f9084605f46508281019e02fc14ac07301b7036c3e787e5052a066207ccb8918560e0c588854b029e007c3d5813914e2028c0e589cd061203bc1978ca1072e0e8c1d5851f108a03e43ea84c7053d007e0a78b89027229c405181cb1a0e007c650837d0f3e558c42287eb05ca0ccc7f08191034e4a72172c3c105ca108a1e0c01f194205f461542e59a0e0b94686814f139a060c26c8cfc82fb053c18b830b16222b94631401f85ca343400f83cf1621007e5c4801f02b5053e5c4817d1a161c8409c8a710146072c17283c119420a0406792d50f9e230461592dd0a3e053c6f543c182fa2e241e0854702b50f060be813914e2255c4228b8907121692172cb89027229c40d68d0682fb3434685813914e230ac0be8d070f2e0b9414080cf017e2e2409c8a710146056c29e83c085cb2e246858ca1063247640ad417d971230ac1c18d0b0f4a05f4650879906320b9491e8b110846138c2a580ef043a0cd467e8f7101724e82172cb89027229c428f854f0ab505f65c4815b003e2e246158383162204bc7f0817c803f30ac1c1813914e202940e5949b05020e2c067801f19090a7ea0180ce828f1e4429d829e8273056c0078b11052e0a94686841f051232840e9879308fa0ecc1728845107a341c8f687ab091e11844538cf10f86318c5c48c2d0aae04e411d8483028e3d1464282ad1ff5123e0078b1109c233f223ec00f28ba2c4220fc00f083d0a960078b1105123284152828919422e240ad800f185604bc7f0837908ce476468387a5001e2c44a2e84e129be33f43a786cb0fe603d46bc4423825e3f8426443cf89e6341a175c179062e07341bc813905260bac1d7875f0ec20f3c1b6441f96220a2465082a5862e30aa077c67501dd022e9c18a4101164c5a0eec65f071903be20f847108fa16dc20f82830512003c152862d096a502c39f80e70dd60cd407781dc883f01f420f84230c5a1e943a594de884711f420fc62d0fb211aca588289065e0c849448749083e079c118822505160ed4140843f1e0202d417e441f85120a2c23843cb86d61c4c7c34303884643dc84242c38b6a4f62054c7a118ce02a211ec12f135213220c1c7a1066625749ea844d23161a2c359811313ae552c9f7917902e1026e3d080d90ca207844b5846b03062d8c04d8b8312ba4f54a77845711ad060eb0681e10f420cc424084bb007e1fdc5a1874f0502560c0538ec30585026e06c865108d607844b58183019e193406a809b16a21b1409d823d121e210443f882b05da0804813812508561fdc3ae83e3097a50341999446847b0354326809b16a20c2c5a1418382b6075c31c879d017e06720bec31b0b31056e1818ccb079608f4644879d02b629640be8ccd0306179421880b70536147c91e8cce82fb0c0c665815b14b208f4644879d0796107cb06817d0a3e02da20fc021047a32240ad8a5900e60c0c665879d1c2a10c20adc23d1912003c01081d30606332c3ce841f06120ecc42087e1052e18e47d4848f0652315c09c815b0816267a247c00f0625107e1818ccb052e18e40078021047a32241e584312a7a38f42f185e5199a25142708cc4847b08f41448a58847b0f2c1818ccb0502033c05f8639047a00841968431241622b497c841e847b0a0406780bf0606332c1e58d2f167a1f343ea8ccd23da22ec1979207241608f4471841f98ee0e2c66743cb99920f2c279802087973794181c30307960ccc2e38679051a573420f8cc903c21adc4a2938d0d92122c7af441f851a296414280cf017e0a2c644879f1d1610c21e5c28b191233343cc8c89051a29649c6953d2542107a181c28b19120a3452c802103a201cc27b8ccd050a033c44587d30faa210c1e58da118ee333c1818c57062254f41d543038cf20ca4366863c81371eac0f0814106560c0c47b40938126026c22e448ba6ee1f746b6447f873a461a041c083125d06b629f81ac848307342938240888305ec052935111be1f8c3af88850a01107e14280ce855304440b840bda802210c45b883f101a211443487d506fa028caaa879d0c3a166ca7392c724ca415c32c8635017a1024aa891b50881020e15480831e1903ee07d84fd08fe2f6a20dc7150e322f721f2c17125ca482c0ef841b25ba1ecc3fd803f051605c411a8281091e0e2c007846b0852228400b8ef517d205bc09e887b0aae1c7420f851d1b0203a469a848b0dfa148c15b843107ca3d7a247c00f08d605c421488a1002e3bd45f4836102de04f443d8f43013a107c228848f1216155c3a792e5056e239c62346318c5e11be23682631ae101fe03f805b08dd18be9729155046a10148bb45a98b523baa314c9e713c918962ea939e8c4731947c8461794de29b4507459998e2)) (q (ReplayFast.packedGroup 6 0x44243e4831b051a180422786850f860a8c3d2862686370a343e4910923ba118a04ac09526150c464ad904485ff07e41318de1031b0b3415a8fc8826701e40ae8163007a059c007821f051e2fec089c00f002e03546089026812b058c01e8167001e005c04a84531af9040635c80d78902035c972803d02660414768810102c60bfa06bc00f002e059c0b18ae5101600f44798133003204040828ed10d621acc06b848124660dac97287a1022606346c08c3885ff3e1c1b78d6d15510a9619785910cf20bfa14dc8e7013508ae11589e305aa39aa115c2d305ae3a4a0d3c1a7167e2a241888b3a834f069c546830b1515069e18b830d169902667a5822b06360f0a044c2a5011219e401685b3279e174c8d3829b0132069c3348b1b0fea5162152c089034e4cd214dc0890cf21302094c4e51279022633c8088815b13b40ad4089811204a40568229046a00b411985b3054a0a6c799847109ba026c96e920b2bb21d3c1e686bd0d1628745e442a5834e04ba14dc233083d022609480171bf61ca434582331d1e08d46b185eb0dde1ba4044827b015a08a401681a7051e4bbc04d800b1e1e465c49f8e5304c60b6a094c1a7025e04a20a9c82f02b24302094c0ad0bd608a411a802d046603c407a8e4902a503de0978628815b17ac37481a70b66178c056856b06f60a2414182a5295603dc14d8913151a2b9c094853908f90a6e14d8a89150e0ddc48d429b9c220df429c891b052d03de2b594ab193203dc48d829b07a103de57880f715190a9657682a5152d0f3e29d8020854b384429f8539054a2caa1bdc0ad0ad611c214dc0f7150d04a64f78886815b02b414d8129051211c2094c1a7015a0a6c591891f06c217ac11482350dd208cc2d985e315d60dec14180f5155621bc380845b02522b7a1bdcb2315d61e7448f89ff094a558c5558843079e22dc9738b2685371fdc14d837a87a32cac4638ab086f71ba437787c308d6073c3a7828922890a6e2f5802d0dde069c23080170042372414d88e108a2130a14dc235034e1d3c6e48021005a08cc2ab841b10de11440a2c45517d902b625a80ad0b1e051406c85eb0dd216cc6da80c31a26221a056c145097a030c119920b097617ac11082290dd21bbc0d385b30bc63a3c3948997015a1a34319829b06f65374097856686f71e74185865d15b222f41bd83d085372b1c14d8ab6828b12ec119920b018617ac11086e90dde069c2d98145132e02b407a8706828b12ec119920b044200b40d38dfb028a131c38341459bf608cc2d9898b08ca06ec51a814489bb0a3c620846a898f08a407886a6897b12ec119920b0bd608840d386e9046616cca85898b08ca265c0dd81451bf628d225dc2330bd608a401686e90dde12ea25ac5eb045200b437486ef046612d425dcad30ca64bc404444b5834e12d427386a8896b069c25a82890d3512d60d38a951646030c2f582290b66178c4ff84b5164e1ac4747896f01c604bc2418ac11bf60d741598466896b12d414d8aea896b0a049558aaa891f13943544483a98e046408d8b4488fb2a9c726441f8b9a09aa0d3c2290cf216cc0d385d504664f3c11a8171083e4f548bc860a883f08cc2d981a70baa4f3c11a81712402003c00b868b25c21ca48f48dfb09f1069e1198fe7001e107c33c847d034e527223ec41f08fa1534387886e88fb107c33c800f002e14b491e8470883f08d411987dd0cf208843ab8e21090611f420f4483844219e43ab8e21101617ac37486ef046648043ee800f002e16cc0ef83e701fe0e5438b9345132111f63be880b24aa0e5c1ad8b5f1379107e33c87570dde23f479643e58d860e721e7c6b10346221a1e0c7af24750e8e74a882c873b37744678dae86633a1c1308ed681230244ae4402980523e7a181ce7305823aa2172c00f051a18740d0429592d65162135c22903e302cc74141c982d23ada0d3c0171d1e044c32281ce833b250424881051cf1064614680170bd221ba002c1e1000905f64f780fc829f100c9cc40e3803e29bc04d8c9f0f3a075c614837724fa21143f580e3161e2e1c3858e151d1601bc0d3819102221a22071ca6f062e01cc3858dfe813703e404d817d23f2026c07c83a915ce0c0c0a7817d0d5204bc0718117256d038e00f832f03e213241d48ae701c620640ce84dd18ba0c3461240e3817e1f540ac80e2833b3c9c31c87ad11a6080441d8465036a0efc1e685ef11a105f604d812f029e03e41d48ae70606007c0be8b871852045c19784c9061a3184a1e82810402033c03988d4829f07c450780f914de007c0a7815a82fb0ea404d813989e62b9a07cc01f0752026c57380f9027206740be89a8833b2e3408b8c2e8273026c07c83a915ce0cbc905836102722e3453a8281019e02fc051829482fb0a0406780bf0a92238a09cc09b025e03e400f861b0c5a02d49c68f0a81f30cbc0ad809b025e007c05a938d01f226a430e87fb1e1503e61d48ae703ce056c918836107164e3407c81c9016a04bc14080cf017e03843e687cf23da2034903823b0c3a4acc135802717fa0ad414e82cd01723bf207cca0f16b2074495981f08137007c07c817d141e04e404d815a827303e40be84810662077c3d6828102722e320bec0f90502283c5c381d9003e1e6c0678639017e06740ad40f981f211c20a7c6391a6103e60f884812c1a) (q (ReplayFast.packedGroup 6 0xace14687af0566117c8d080b5044e19d446242bd80f6078424942a988be1ebc1468679044e0a1405a90ed00c20aa46b442b382d21a5490a42a98cea0aa41a590c0855319d43294297a5ae175a14ac0a516910a260e6858a85071c14419426fa33a11520eac2a9033106e61bf853281eb0a149c540f38b461ef2078c5670566132416982bd2051039e26784c881bb16b42d440d98666036437d92550b7a0f7c0b840d98b6a0f740b8935906a101d624b849513c501b65668ed9095e39ca028d0bd080e1572007c00f00a2037401081b900da014603a80f101b20a2407a8051001e0c240ea87a11ee2147c07392b90d3614ac37b82e50691039e1b083cb13bd037606e806d80ea0144079800f00da072206ec0f123ae250c42188b701e20a3400f82970c72539a03ac0f105120144007828d29560a0c06e80750732250c29e801f052e2d0c30e8639298101d606e8283001e036414a812f01e20a2407a807500a2046c10181c908ce039c375874f071a03f46c8826f107103761418289001e014406c8295295604bc07882cb0d36046c10180dd0d9a119c30e80fd0c6654ca165c28301e2003c1658377062e4ae4191853515210b2e141800f01e20a9c5a184e915110a9e1be832285070a24028800f0042056c14184e90fdd0a0e06c82950862056c078828900a2003c21a8e1901ce1bac60c82030e1202ec66d874f071a03f40ee826faaa63fea101c377211d0756078828900a2003c657880901320c8c1be8098839304bc264811b8906405a078c28900a20724606800f15d6327c08d828d195a03d40978c8f0f6e18740788f0a8393003c2798021001e04bc27981c9001e0a249eb41c9801e0a241468aed0c3a03d40788f0b01562a3206ec051001e0a3441a40d9801e01440d8828d01ba2f241448051001e09bc06c8c13187630fc5638283175e09c42748fda81b303741468bc905060a24028800f04de0a3406c81c9181a303c5d3853b0c723eaa0e4c37f0a660f3206ec2a7051203d406e81c90c420e140ea41c981ba0a9c14480f500ea03cc1468203012e0722101c051001e0a34220837701ba0a9c14480f50c3a07561cb90e881bb0144007828d01ba075418b8377172e2c9c59592b90506080a0eac00f051201441658cb081bb0a24028828d08c20c5c06e8cad03aa118418b828d0512014406e8cad0f1e0e14310865b116a2304a398c9e81bb1184310853b01b911861448051001e0a342308aed08ca18e41418aa288cb2bac29d84770d462b9a230c3850c420144007828d0f2614cc5918461274a22d44609473161d1186007863905062aaa0e4c0f103923d52153c0f101ea01d407982a708c2102c30283cf076d118607880f3054e03d403a846329d60f3e0b4834e87870edc2058462859732942748af081eb03bc028800f01ea0b2c19c8c5a859703d407880ef052a0a247e58051001e0a34165918b06dd03d614a92630f4203bc2d8808901ea03c41448fcb00a2003c2f5872d1a961b2c1b7cabd004d0d36a868658863753a465b41d58c720a0c5e140dd83aa13a4146801f01ba0a5a101c00f03b609c41e78ab0818f080c470409d818e0272172c0f518a50a9e044806c852b014415341b989d2056a0a5c4331dc501d603a80f32bb201b203acdc900a2003caec8c5a80a303cc141814b00a20a5403a892707c208e4981939d042a15f41ec4075829606e40a58051052a251403a80f105121184079834f2b4e0c1411c81f90b7e0c6c17283d4852b01d4028814b01e211840798295069a0d3cad38203047207e42e0434d829606e214ac05106de2e520f2c0ab062901d6028814b08c203cc03a87ab0b4225141f8407588fa003c010814b050603c41448461051a009c11d807509ee2f3c6618583192501d66488bcd198233940e992c880a3052c14180f10512118400783c30a9a11941828d8b002609340288979004d01461e1854d08c20794232886d2656362c028814b060a2fc46e48229052a03c414480f3001e03641a68f1d076e2b240ac807488cb0f0c114854d17e23724078846101e611941e1854d17e23724114814b01e203cc252903d098a098c80d44a5878611f6144800f0ad10f0e3d58dc902960a24230800f08fa00840e28089087a302447d87b5078511f607980f102961eac6e4846103720224114843d181223ec232cbed234223121f8c34f244623ea1b7c14b09950d366e480688373498c0dc8c1e852b4194044859c838b23243668089268d052e079806d04660a0c0f2828908c20a340a582950ade57646d2834f11f60fc40e287350b0e143438f834d16b90a560f2956d183e1ae4036414b829603cc036828908c2003c19a90c301ce1ae20a5c0f300da0a0c0f28461051a1eac375956d02961e24a6b8da511560a54584414b80da0a343d581e52ada1bac119925b02961414aba8b08829701b41b7814a88c707bca1a442588c60d3c1ec940d07b615fc287800b084a00940f7446391f6071492d850d0aad116e131812f05b511568b8893304c637f2220cb2b1a1a13a468e409b8512026a20fc40f0881106e5a989928097012c8c843d18ca61b9424f43cd981a30dc1388baa87230e445af8c38878715ec87641cf8cce11440e7406980d2157a0e4c37b220205a480d406986f601a41bd81c9220101a6034937086f7442439287c88637) (ReplayFast.packedGroup 6 0x199600b881684ab003c12a40cd801e03322b1c0170ac5198e0078d2a8a23003c28842f3801e0bca0fbc00f03ed01c600780708947003c251405d801e0172244c00f0911032e00b80ca8cc3003c9c6465f801e276a0a6c00f0299197600b8f388cb7005c83f4657802e403232ac01712f9193e00790928c97003c7f14649801e4c2a322c00f1db5190e0078b988c7b003c67f4637801e227a31ac00f296118c600b89a48bb3005c2ec462d802e47022f0c0170bc118a600788f481a7005c0694627801e2752309c0171261180600789a88bd3003c4da45d7802e269a2e9c0170e51173600b8a508b83005c4f745b9801e566a2d6c01713d516ae00794fa8b53003ca2245a3801e28e22d0c01713ad166e00793e28b33003c86a4597802e25ba2c9c01712bd0a3e007828e8b23003c4fd458d801e28022c5c00f1459160e0078a268af7003c51b4567801e28a22afc00f144915760078a308ab7003c4f94559801e285a2a9c00f144515460078a1a8a97003c50c4549801e287a29fc00f14d114ee0078a668a73003c5244533801e2812296c00f14fd14ae0078a788a1f003c531450d801e283a282c00f14e9140e0078a3c8a03003c53944fd801e292a27cc00f1489139e0078a6a89cb003c52b44e3801e28ea26ec00f14b9133e0078a5e8997003c51944c7801e28fa262c00f14b5130e0078a6e8983003c51044bd801e28aa25dc00f140d12d600789fe8957003c50144a5801e2a1224dc00f1415125e00789f0892b003c5094493801e2842247c00f1505121e00789f68907003c526447d801e293a23ac00f14a511c60078a1488d7003c235446f801e291a236c00f150111a60078a5488cb003c5304461801e28ba220c00f14f9005e0078016885b3e1c1e58758883b40ec16c90f887e3022437e43cd8c3a056a18bc7ab025a16841f84311862e30220c6cde1031a0c42167c2cf1d820f349448ec8879b10741e68e8504c6396a07bc15101ed10761f08ec1059f0b3c2028246879b0b3c95d94e4874b003c7d642cf859e372476042cf8fee396c0448ecb07a619e41148e85001e12ac1198eb3059e26f4102842d08d6113c7624391912a08e2061c0a30861004639b80c30e1e1acc008891d0c920a8a1b7c2111f822382057c46d08de02ba1a8c679069d02d605a860483bb51d40ee4349843a444218bc0891289094696b86b924660942187c00f08e10c36044823884bf098412f8f7285e33f645738c4d061a301a172d01518a50a366e4828c8597495c123428d848e4b942058e8484fb197c178912125f9091e13e8ec7048e101c88d424787c2091a13ec227048f1fdc24f842b0b2504a63fb849a812719e402d82e5012503968198f4104c6436a049c227048e01e414580932b9a19e413e8675051a42a4142812900ba058c07292d7074904a613e828b025a04a427884eb148504a633c95cd012609f4145812d051a0b2c790812924490b2e04995cd0cf209f433a8317059a0a1a049c35106920c3c04995cd04fa091c1458079044e0a1417280e50cf60b2c15b8edc81cb0a3400b867500ba058c4a383a5127a03942bf83dd08a90d461a4827d0cf257341a88675044e0d4c2f686751112144a1a8c30f2b9a19d411386308693165c187c67900b6024c14283490bea4a1c11d828b05ca0d8413e812d051a01bc4d09325061e076405f8ad70f9a1f4c8f6889b108609cc99387630ada1b9428f8cab24d60e5a1a4c4692b9a19d433c936d06a50c5e784826320110b9610f8247025a050441d943d0b190b2e1a191b9031f0d0c0c74093ab9a087c33c82470126274c11392e50cea0b2a049c2470f6209f4049812d0b710b2e24f840507fe3d7c8259136857b028c7af42b389e20a1a13ec28d016a09f2154c27d1d9e0a3401d867523462b4a13ec12d0cea0a34049827d0cf24b94357802726f2511c21893fd014613c452f427da5ca2612123c12d266a19e4096893903ff1aa42478bd2812719e402dd2e500b604b4ae6828d1bbe57bc0ad8f5f09ca4ff202dc28b048e04b41468ff50546005c6ef95ef00b6024c13e82a90eba117412689a703fd09f6ae686752252238202dcddf2bde488c3d4827d0df624e4123812d2b9a0a347fa82a30cea005c02d8ef508ba0acc15e82cb083a00448a683908597377c37d86871272121a15ec4a9271a3d7a159cddf2bde04b41468ff50546091c77a845d0553154428192230f5209f437d828d002e15444ba80110ab1016e00b803d25c20aa402d88e10c1e47042a942a980f20252123c12d2b9a0a2c105893906de19d409695cd050a0a2c105893908ea4a1c55e9446825b4b940968679044e0a14165828d016a19ac154845f0f5e005c123807b03c20f047d78079182205740a1814127e63d7c65382b311fa097c61c834b0e9e2cd43c442b3853a0952123c12d0cf2089c14282cb051a02d4154845f2812581412485870afe163ca028f5f194e091c35d83431f2e0952123c25f187104b633c8227050a0b2c14680b50f5e005c33a86fd12721b1caf78f5f194e091ca0493e504be098c61c85f5025a27d49c642478cf2089c3d786fd2bde329c14680b51ebe117c14282b30596082c49c86c7244609f437d866b0552005c03d81e107823ebc03c82bd18220064123815d0562356c12a42478032091c00885aa85970a3405a867506a5))))) (q (q (q (ReplayFast.packedGroup 6 0x153cb06824102b6301c00f927f108a1f54b068abb0b1601cc82b4241957604bc2c58b43026a1ac435995cd038230c40ad812d270d084e1808c070b162d0c27d821308be056c8a7841f1841084e5a1817b09f60c04603858b003e1e748a78478826b0c043898711026a2d0c2c58bfd180e084c6148391003e1e7414488450fd6453c1b3817926a2056a109c301026a301c5a1871317fa0d9c3888c270b16149c93941358e260c0409a8363241d04d61808213005604d4418883d106e1fac38887130e6e0904233812f2112420c149932707560c2c6304293993e32749c48b6284830c04109802b026a20c441e8837113a1c44120801f01c649f427e8b6724b109061808135042620dc3f58711048213f464f8c9d20722d8a120d5cd06021cdc3898135106220f4109824102221cd41499327170e3b3c2c2424182364c9c1204213826a20c441e87130e6e1cd4180960d07220534120801f06c649f209ac6b30b2e1c3c38887130e6e1cd438083010f4204d4195960d025e09041b1846707360db419f8291073215cc0da82130cb50e66a5c8ace87231acc3d0839886030a2c04d41358e261cdc1c88135048304bc3364135872204bc7dd856b0d66165c38887130e6e1c043bd879f06c6119c180839b06120db419f83af0522211444e83a1048204d458643a18d66165c8fc8b512362430a180c12f08ce0e6c19f836d06024fa4567439b95ba045c5ac43018522084c18043918e221c4c380839b05260e421cdd20f18de32741b691d31eea31321ccd5cd0e661df43bd845f02b60f641b7432b993e34046418b5b170e4c248e98c610522420c0978135161d0a4e1d487352c1a00ac38887130e020c241958293003e038c3cd9515108a20f444e883107322d0c9e18c2687330ea4015839906c70d8c1bc8b5887331e6c2b6879b07320db462f852716a10e665ac93c319010db61b6930917090a4e389832b1b9e0c2439a960d0e221cdc34c83a92b9a0e646308c291a02320c5ad8b87052615d4714439986121c44225839887231dec3d083f085132d0c1448bfc870b0a144d54375935e0a3214ac1cb05290a0e1ba828284d708cc135435d8cea45721acc62f1ded0d1e0118522867315841a742fd820625ea012c0410049020e0418ec2824f00f409342dd8d2639e2042c6d70109086628984b7015d07ae06792af192d047633d8218805717a47dd802b0741042e1dd834680fb16a411e40558856009a011c183004601f433a822107220a3c11a874901de10f482a81eb0c06191c0db92012ada04749b84023804619d40c18391051d008e21586750046409c2354023843e01f407786fb0046015494482391f460a041068e9f07921fdc9f88051050e042c559810705f9042e36e8cde80a33e5c02841078fba256202ac05501aa16ec33a80ef03061f6421f803f0c7901f601680578722060a016c02d06721cfc3a585b70cea060c3ec843f0ae606dc31e402d86721d2c01682e3030500b601180ef06721d3407892890e6616dc33a87d9005a1fdc12a835906d6091c2028f588047060c90b80ef0046089c03e822300ae2324083869723522c6a083c7a501de008c113807d044600fc33a811d0ae606dc251407d804616ec36f80230b7619d42c7862a8047008c03e82ad0cea10fa03ec3e9044201f41f480230cea03bc3ec81070df6488c346839b06b9041e33a87d9020603bc0838183070a05c400688af0722042c00a91cd156611042c3858f0bfe08541ae85630fee207c16e4441820603bc083838502e20064006865716350fa6081810701de0e141f485b104710fa60c18391020e040c1c2867501de015411c87d91882198a1d6c8e702b50e16077818324864f32011c1830046079c1c2439181de1fea011c0ef0306485c3d28022870b0e1490b818301de1e941c88023804615ca1c8c18301de50f402b88c903c22c6a1c2c6750c9d0b7e693816e80af03bc0e2939f09a6189402b8b1a85bb0dec1f4815a8553470c750423f847e10c405184ce830719d41874129825212d427684c2825304a4249855d0552110416f818285530a2c23e855d09261c242614183851611f42ae8377092617a41d588450fd6060c28f8199001e13720c1c71105161e8c33a8f710eb20e3405c82850fad04a616e81830aba11b41c281290a5a1ea45728481098e11f43c983ad108220ac199844d05520364295948d06e104a60c1855d08da0e1433a869f225e43ac1128233046204a4176c40b059d060e33a82dd0be21ec4044847d0552060c9d38ecf15a60e44329428d851a412216ec28b072d09f6943827c830715740c182dd09260de406c8c5485bf047c261418382e2060c16ec30b15ca131a0c1c3610752124c2f481110d320eac420882503060b7c0fc830c8307080408883610d32209441582dd0522420c26382ed0a56060c1cb4505851611d201bc4a509d61412015c1d7092500a601b802b005119b69eb920f08cd05f60f78ad11de5003e00794a6816b003c05a4017802e05f220dc0170835025600780948537003c14d4091801e0242333c017253d03e600780f88117003c0454081802e0202071c00f01c508f6007823c8307005c0c14617801e185a173c00f05cd01fe007807e87af003c1eb4085802e021202ac00f00a908fe007823e83d7005c0f54127801e049a1d0c00f0741) (ReplayFast.packedGroup 6 0x49f45b1404189e6573403981510082092c024c0a707d501060a880110cf21bec118867525ea31cca3189952b9a1e84751845f0ae235940978e7d069e0f14212940d0cc210c408c8e76805b08640f640178022005c07780a118ce4bd200bc011004602a2008c08900220cbc024805b0022038c96e8171231607fa008c05b0d66004439b83d907965392008c02d01c61e843ac80410022016c359846b07b2170400b8c310b9a0e94307844f069d012609780490ef634b2024c04100b604bc199830d01c658340c191790f421d6405c9083297e0a047d1810680831acc8c780e3008200340268049018e1b2c07b40c78f42089437e40118d660f6407186750f4204d43ac871301fa1ac435981c103225734145805b29ca0d3c1b28011018d04d635886b30382064402d92670c2630c41b880f5069d03f635886b303820644ae6828b0cea016c07187a108be04d493380fd18621b2c18b4135a5164b141b7836529c9016e044823126da016c8c580e300820c3cb06812f279a03de69a84a881c71ac435987a10e9e1cd407181352b9a07040c888f70f1230c436580f725ca018207bc0f7059e1b2412382851d9e0c3411780f51f6e45e407881711512156c20180a31eb504d607187350e9e1e84aec846b0b821e2443786cb00c304e461c806129c9038e35886b301c607042d0846a81c71cd4618874f01c6482c24087a10f121b2c02081a907062e4426884e91525038e35987350f421e242e686cb186223dc3a5874f00821ac409a836b1a4218348cc955f01c603640b882db044e09845a540e38e6a1e843c486cb0e9e0dac35985cd11ee1ac4690860d2332557c09a80e318621d2c020814f034e261c1be84d7156d053e3fb89e107c2194a09ac12f0e6a30c43d088f705fa1d3c08a835b06d5038e1bb80e2822b06cc0dd81bd02de0ba43ee40e38d661cd43d087890b9a1b2c364886f186223dc3a780410d620dac690824507062d940719233022a069c25f4115837606cc0b780d70fb9038e1568fb7001a463c11c84d1051e04b45b440418602084c020837707062d8a020c0410e9e147c08a81350f42038c3c48301005a1b2c4378c3111ee053c0bf8195097e51440e4419582e2089c0fb417f8d9604bc8bc80d90271053e17880d9029e45e409c414f85e205c403c8139959630e2020c1150d6604d43d080e30f120c0401686cb0d9221bc61888f704261ac43ac836101720104178813902e2089c03c8acb07be11ea09cc2f1022248d48bc817f02720c2c6308c5f11fe2d4209ccc9b09b2327a020c6b3026a038c61887a10f121b24180821311ee1b2c08a802d0eb202e409c80410d6248d48bc817f10de053c883840501b243ca0bfc519083600f43ee414f822a14a2020c301042604d43d080e311ee30c43c486cb022a00b43ac80b9027221bc35981710d961b240a7800900823dac876414f82e246549bb90ec82730d8409784bf039208f48fc84c91092045c1cc8841108a20fc585882b0fd6203497f94cb05820e6c81c80a3161a16bc1334115826a038c3d08c3111ee1acc08a81392c1a3f640ad87f707b20dea09cc115060204d4071802d0f4230c447b82130e9e0ddc09c8fd902b61fdc11e90e71e8e4b9405280f7152104e63d081350426038c08a874f06ee056c2a7851f060200b461888f701b21fdc7ae840d024a05fc873830b1886140c62f8b51188a4a649494115826a1e8407187890d961b244378c3111ee084c180811503c203645c9848b21da0d3c61c82c7044e329a08ac2f1097d038e18086b10d661e842d081a3029e147c071960d022a2d8c64b8ae702721f3443581eb07c61384a0e8c9a82730c0427e829502b50456180814f0a3e038cb06814d0d661ac42d08023026a1e843ac80b906c2068c0e0801f019e1e04109879d076220f48f681150a1a143c2c89237185a080411d8573036606d4ac9830709f20bac2814115829e147c35986b1004604d43d0875906c2070400f81a3019e02fc08a851502b5045635986b10b42008c09a87a1029e147c3ac83610382007c1808b7d0c52555421d815a81c71acc35885a1004604d43d0814f0a3e1d641b083010346070400f80cf0c6600ac071879b022a04e41d882710a1a20f405f935323da0974139413986c2147c93f884510e204e430b81dd0a1d04e693f88450faa38f4205888a822b1ac435981c1003e038c0a7851f0602068c06785a109fa2d9c64b811524e24e6420683e30a36257409c414f86021ac435981a30382007c06785a10c6609040ca80e32572192c08a83411cda053c64b41958512090418086b10d66068c0e0801f019e16840ca84fd192e072c05f819b01c242cc3e6817902f621ac6378c9d24e2153c80e419b8602065427e8289032f02940ad41958512090435886b30346070400f80cf0b421e740e6927f108a20f43f591ed0526143c616823b032e027c0cd812f0c02119c0ca924f017205dcac984f88337008cb0680d90e9e153c0ad88391eb9065e0e682130336065c96c859102ee13e4b06874f24550a4e14482410d621acc0e0801f24fe1694422428984820c0435886b30382007c2d0850d16c62df431481d70f3a0ec4aaa884510e249c4219815a8483084c180824106ee2d8a120c38304270c045a18c0706fa084c6148301180e2d0c191815a84272d0c1808213184e)) (q (ReplayFast.packedGroup 6 0x25204dc1e10ee6182491d8095a71e18fcaf081c68103020404a8827012a020402180330bda1ae41198e9e812b02040318431008600cc088923d08d617b40ad851f0e4e115c0b281770bba0c2419680050bf20de4ac440818666010a031c043078217b422f87af02be00cc3938063100a24b48bc83f480c700cc02185ed0e4e117c8bc83f2808700cc9ff80430bda0dc46f78350808700cc9ff81e102e6088c09f8063012a02046e4918d01361eac17e80ad0672010c0448f97057208a436840ada31a008c056409ba31a008c8d39407013602b660d94b72861026e3ab918d067208a41624081812a018c01981e127fe17b442387ab01020d3a04ac06303c200cc0b9813f240203fc9ff896b0bda45fc7948e0d012a105a04bc0110df5025604a801106a902560ad802308a9018e0f08033240203fc111846b27fe018c3d580d905fa020404a896b002245fc7948e0d0df6415422e812518821bec331809b12661eec6fe8f9704a902560f0803327fe018c3d5808101b20d3c03187ab012a163c2c080890cc902560f0803300c658342ab93ff0f560204235923512ea174a031c5ed03c200cc90080ff0046088c3ee93ff012a1e944b5923d22fe23cc794800b012e0d1c1aa921300c5025e6f48dc5084d02560f0803302e604fc11193ff012a4b7404b81e100664804011817327fe4d347f788e0812b07840198173027e480407f802304464ffc04a8097269a46347c183c2812f008c19c9431083218642fd40958ade008c235803f2416484c3fb8347269a114419c94172862260c7cb8bc8807324f404a834f1ada00e489d8490812b469c334819c80c708e4157806304ee1a9a019c09711e200cc0b381e100460254b06923d0c86114c2eb85ed0d722384248815a812b008c0f0803d012e23c44508167025a08d411380330bda1ab4082846b012a02b422994471e3a118c37280f724460044316855681ef484c74d8286815b1bec2298346812b025c478822703c2059c096815d05be11ac22b80d50d5a04142f680230066056c04a84550aae0064008874f04a21a9a04bc1670229025609688f1012a11ac3b985d70ade146204ac12d11e2025c0f088a1044e08d44b5846b012a175c28e877b2446485c35c85c3043e178204bc45908d5020624585d50bb61bf2002c08101fa1eac002846f00822f640f0833301b2007424580ad050a10c423792170fee028c04b8f5f046a50c2056c0fd17b2001419981e10f560074245843101b211bc3fb80a30cc63d7a00ec5eb0d921bf2002c0fd08de001400e88db0082525c105832900422fac5de8c91287a251405f8235043609d4697401d800a1b5c07e846f192600749818ddb281e0804ad38bbd08be02fc4088c90803b324c27b8020800b11bc00e8bbd189203f421880ad19221ebc33c845f190e18ec0ad8119192a03dc2a2810d192647c436184ef0f1a05d40108c6d03c2050c002945312d2061c8e7887b0da6533c15e41198232056a056c15b015a046608c804108dd02b6056843081ef056c2ab923b01ed043607e815b084203de2768020815b00745de863908de02fc07b401d803a03f43d58080803b00740408431050a3234648846f008204d200ec431015a008407e8285084211ac649864d01aa043400e875c81030204649413590523252040c4eb02b5007607e923b0a3e078427f801d12d6056c63687eb192a2374141401d81fa07844b58c95028617e443d8565030e06140408c6d003a509208cc4eb1925041e2e3837081fb11bc07e8041192a323c0d6843081fb323c2788c9281ef4be464a40cb81fa041c60785670082046406585670082041c07b84210325046655b84ed180d03f607e8286820f0464083845f1809041e2b38b3f020e304c60180a5052a1f3c4338c070c42111208cc1071826159c60681ad167d038e60680e30acd041e2b38c070082177207ec4eb180d03de6058c0f1826159c4148b3e81c7010415940cb967e30342b392a91825031e13183d48187029c06140b58012004c97d81e10b59010600880c7016a01046e4899503fd010605a80cb0082031c01087f7009a08c405393f0816b031c0a6804d0082004409780b507c24b946e483db00421fdc97a8009001a3dac17a83c52b4a3ab205ac12f01de00447518309002e1e8405a8e7911ce1cf43fb8571091200843f986cb0cf208dc3768e25028a11aa05ac01706c22a4457380b50041032e33c830e818f0ccc02640b58746150c2988b0c80b70044065404d809a016c00887a10df21b1c36686fb004610f43a99055089a04bc0a6851f0cf2010400b8361004237240548a9115ce0bc41d140a980221e8447391bd275a39f40c0944f061d016e03780110f421be436386cd0df619e4011905500b6005a026c01100461e8402686f90d8e1b3437d867920aa005c11a805b82e248048bc86bf1ed60c3c235845d1d460494083404d80221e8437c86cd0df619e4020812f004208d46e4806d15222b9c178904d003d01060088073009a1fdc02086fb046a05440978dc91ca601b40cb4041804600443d080a90082013401187f70612147c0a8812f00e6005c1b084e109da056c02d948f184902a6639957d0dea1c3438785d280b70c3c00b80110fe61b2c6e482350d0602d40e78d78809b005c02080730b560d8421880a701be1f4c42184ed003e) (q (ReplayFast.packedGroup 6 0xd40159237040204a41848093082500ae249837d005647b441e928507620eac23687990612025c29640ab80020bb401a800f050a3b3c000867506fe14fc2a980c501660ffc05540b384b6094c0794035801e0a14767828b0cf219d400280350a72029cae680ad013e179c94383c308220f12056c00f054500d61458005050a000401a87cd10d602cc2a580a7018202b45e0840f08920fec19d8b30815b0a1414580b300922f0c04f80350f9e20340028ecf0cf219d4056823b04fa153c598877f178d02ce01a87cd23da003c31d80c504e608ec1518ecf0cf219d404f80ad8fee179a01ac28b000a0a140008049006a029c060829501be1fdc598840300de3b3c33c867501de02ae31d80ab255d00d6145847d2b9a027c142828b0a96031431d8ecf000219e433a85e7047600d413940ab824609ca024c00f0ad60a8a01ac5d11031003e0248035001e19e422f82851d9e0a2c33a80932b9a179c056847d08d2038c015849b015614f407e835d2bb202ca071d2870cea407c1e140ad850a0124145867908be03fc5e186751d9e003c01a80932b9a03d405385e7250e08ec33d800100562da496a87cf0fca203407194af04ce04142058373015a1d3c06c41058d320b64a0f8f7081ff0a2c33a86791d9e0a1422f800f006a012404995cd01ea0104b0140f5814e2f1c65880bf03b2110c3e687d323da226c5b6856d0ec64a342f34049801e117c02480f5173a03fc07a8049006a117c142828b0002010459b80a7173602fc37283fc81ff03d4024845f092503d6024867901ea13cc26c84f101fe125400889951c1e2a4a07fc00f08e103d601a8ecf000219d404980a7081603d207bc25f1e3103d63cf81db01be1f4c42183b1080a0d841988373263239fa024c035054e1fdc01a800f0cf2117c1428ecf000219d4024846d012602ac059840b0bce0dcc943901f015a0d0c3a785ed0af21572059c0930fee19e49f840498fee003c33c845f050a3b3c1458675009202cc8a48be3012603d2059c67908be01243fb82851d9e0a2c33a804101661e645f0809306fa03d60cf80ef8476179a059c28b08be080c22f8049051617a401a828507624a84422850923c100d6007845f050a0a2c0008005086200d401580b309ba2f2c67187d301460df402088432542338437183aa806b0a2c22f800f006a03d423280ef066613c426740f5851600143cf81db0862003c142800101ee03bc0208309076613c4422840b0a6e2f3a077c28b050a19e40498ecf0cd619d420985c701de37bc07a85df12421b5c08e85970dfe170c1b280b929c903de98d8bd0806b008427984dd19c60104a3e400f8516003c002879308be0a1401a85c7061200ac21883b3254e03da01ac00f01260a2c00287210cf2117c1cb87f708624a9c1c083eb1381003e22f80350c42024c33a80ff0fee003c73340ff88160002079c40b1d2100d631080931d9e000433c86750ca213c420583d51d2257642f683591cf60b6401a8989082a03ca07ec36101fe1f9444c80fc81ff0d8495c856b0332032c08f864a81fb4ae42b5856d0f2e141400886792b7e120c268864a81ef21143ea80b281b339a46cb8358818f0e5c7c382ce813f08c409640938462024a031c0c70791000e1129072800319e400082850fee000c0f7928701b1000e142828b013e0c2400284310006018c010833306fa10c400281cd075621143ea80b328a213c421c40b389ba2f2c1f5940280c7000c0a881b0800710c41458005039a1fdc142809f044a000c18486790cea117c1be90a9075608ec41e91ed00c6008405980a300e63992059c551185a1392031c7f70cf219d404f822521520a1424f85f5250e117c3d7828b0006018c0f09425072e42eca27834f1776056caec90ce800708c404f4001813e08c433c86751de60004001840122be02cc22f80dd004201cc0aa84f709c2402426784c524aa1fca06ec03103c250949dc40b38cf219d4000809f0516000c05987f71f2102ce779822520e602cc2f6900881670014184815500420ccc193802b04aa08fc16c83e50186138a001c6790cea0f52000c6790cea3bcc1ea86790cea57642f6900907c2055433a867920e645dc06e84af05b2262400187ff0cee000405295cd1f21027e0498413016619e407b81ef01fa027c05986790cea141c31140f7813e024c33c86751f224aec1ea409f8126104c33c8675013e3bcc1ea840122be01acad3838508be17b40b89334813f024c2098679016607bc95e834f07b202cc33c81ef013e03dc1ed8679016607bc049841301fb4af41a740f78126104c33c867503fa0cda06cc6790cea3b3c85440b381263b3c08385c70cf219d4059845f2b4e0362059c2a31d9e02cc077c6790b8e19d406cc9c7289a1fdc85a40b38cf20a141458ecf020e03d403585df07ee248436b95cd023a190405986ff071a0d9412340b38cea13d424f409bab4e533c13f40558102026c01980b318ea0152059c9bb03563e8204dc2270065025616c84c881034b94019c0331d6a02cc1f08e8280670f4c1358ebb080a3ad2018c0330086020404a80310bda026a056c0ad1cc639842178e66815b09640a5900e813703bc11983c2812b010c0af859f010200cc2f6809b01de078405680950c8618142278407080250bc899843b1ed102b6b0683cf039e1bb204ac3cf0a9a) (ReplayFast.packedGroup 6 0x4e8c15b82871686162c05282a880bf016c002874f00564b942a787a5000e39f447382350ae2383c0b087f702b6037411a822725ca35e43a780610c7e161c2c783270db100ae02d854f000a001c6bc857102da0374074812502e20ed40bb4007800e089c1128170800f001c02d87790f0200143a780230ae21fdc01582351baa4814980805f0f8a0184016815a80c3008c78285951e3a48b4231405f80b600143a7854f0ae2070c0b08909068e0eb2015c05b0fee1de42b8817102da176413d819e800f4b940b8812b0c9a0372002c05b004615c4002802b25ca4a44968921b0f4a0374aec864d000e1d52015c005002e016c2a785710f4a037432680d503d200ac0b892d102da050406880170f4a016c2b888e700be0894058402b800a016c2b8854f0f4a03740f480d50c9a005c01182270056028405888e72442017e14384df184900ae06e864d011608440749558800b016c01187a500561d5438680050fee0f840fc8571044e05c494892d103ea056c11685be805700141f080170f4a4b5c0158299044e1c9c0b84005800a576402d8571000a4b9496892912436008c3d2875506ae001e02d857101ba0f641ed857d001635b4290400580ee005c02d80230a9e1e9402f84a10116001caaf80050fee008c03580831e3900163d2805b0046017c25080070e6a15c4002920b02de045477a8141256201849198364800b005c02d854f0612526c002400792aa001a041c2db04c23d72035c01f02b63c147ae8f1d08c60b4c69f405f802e008c39780a100be4c041f780dc80bf016c01187a5002e1cbc3aa870109b6153c2b882dd09a6007c0678639073e020c3f8828717de1b045a1858b184a309c3ca81cb017e04ec0bd818a800f005c02d854f0ae24a44968816d243625dc484813700be162439790a711ce1fc40ad8b430b16309c06780a5039605ec003405f80b615c40b6813f25a20fdc1a7405b8046080c02d875b0f4a1d6438692c5002e1cbc32e85bd050210b402f923d0175017e3fb911880b7008c02d821d00be0044035405f80b648f402f83350f4a3dc405c82f680bf0ed402d400582b610c400281ef03d9016e3d2923b00be05ac02d812f03121e940d0816503ee4b7418e41658312017ca1e81648343062402f80b925ba51e4559418980be10d43fb837b02d73724972816a82cb4b74559406b8f4a1d4c38992dd0719017e018822100bd00c6018812e80bf082c02f8ea30f4a1d4c38787130e1a01ac10685df0556085c15b821f03f901ae1ec83db0afa0024005800d08e6085415881890502256202fd5d9002205940ed81a100be01ac49d41a18416004417181db09921e9439b83c70d320d8410a8281247a053425f81a107561e744208843119622dc06495070bca1db437340c981920a1a0edc7a50e6e0f1c1058213042a0a04008893d0f4a48ec4bc831503ca076a109c01102ca017c035834e841b1e9431882170b85082e1068203a5ba052a0fec7f704aa3df20fbc75320d612620f7c709050e137c60b41ed99a2135466e41eb8d420ae466e92ed18f907760978021086a15a424282810452171208ec11d0189076e3fb8f6e823b076c011811d08ea324c5b580a50fee18742a78f8f0a86328a0edcc93023a0c6c08e8cb70f1e11d45b58f790a8e073e29288bb11ba49ea0e6c9ed239654120e4c2b7099a354a0e0c65506bd06f607180a3020906ce26486e113c506c686082cd0a2506b69c58180835714cc30d814483530f3400f41a78ad60312054c5b30a2d000600080a88073000401c409d80020272099c0010265068e000829a81f3000407c401f8002007a0d0c0010845067e00082e6833b0004308407f800201fa0cdc001086d066600084b0832f00047f0419580020a82095c0010255064e0008510832300045e441878002197a0c2c0010c9d0606000864482ff000431b4177800218d20bac001234d059e000947a82cb00046ba415f800206820aec0011a35055600094d6829f00048f9414b80020a3a0a2c0010b1904e60008ae0826b0004556412d80022c1a094c0011651048e0008b22823f0004265411d800232ca08cc001163104460008ad4821b000454b410780022f92082c001091d03fe0008d1481fb000458f40f580022bb2079c0011741038e0008b9e81bb000423540c380022caa045c74f0e9603142a7812501ba1a9c06180c50a9e47bc8c0844f0115037611280c28117022c39340c380021de406180c50a9e4824092827f0e9e482c14740c580020c3a061c7f70e821d3c0088779052e1d2c4a686a6818317c409740b39de21292056c2bb13a1027e703839281270a742599076809310241234035814e1402015c8fd052e005caca400f895a0152000c679000202b404f87f7078a030c0154001812600d401581d7001e3b3c00086790cea569c2098309009202ac1b083ab108a1f542058f7f0bcd02ae2058e7e8093003c142867b00922764a628d688093003c14280931d9e19ec00086790cea018c1a58d690012004c126857f232a0122031c40b06e5012603193f08057003c1428ecf0cd619ec14586790cea00ac04f87f70bce012405595a72156104c37f871311f61b2c36b80dd066902ae33a86791d9e00ac04f87f700024ad41e2840b07fe098c76f40498056027c1458397015500ae024800f0a760a142a486790516)))) (q (q (ReplayFast.packedGroup 6 0x1a6aec808900be018410b87f700d222341a9406980be018410b80c500021fdc90b86a680c3031413b80612416052a030c0c500020d0c084838e80bf008c10f800b05fe085c0b8893f002d016e07b8f58809b4754097404384ae357c12b82b5059a3eca020c0f1001500be15b800a804b1e3c30d91e4804326b4005401780420016002802502460104061801f0a6a04340ae801706c2001401580250246384407a80410186029c1c5813902f200bc859404180560014012812303b2029c0dc814701ea00be05f828102690096002800101860094094878d021a007c34e81971149009600280010186188401580a7000e052c0cd80f51b420dfc2978841108a20fc07e882b0faa20344608b4904d204b411d864d01aa409c0bf932d04020c44088811902761b1417782911ff604e41b48541003d001601581a70c3a00940028a8d15d600b40008af0800b069c30e802b014e1fdc0028183023604bc785402d8f1e151c1c481ce800b069c002802b0002001c54c8bb9005a0e2429288dd266651dc58940258c3a1fdc01580a70752075c3ce80250002485c64c9563069a21143ea80df00de20fc40685e303ae203c13481f901dd00963ce802b034e2a5405b8543161d0016002801d80020312002c61d00821e5401581a7000a007454a8df5005d007600087950056007454d8df5004900764c78001242e1b6c01580a70fee1a7435c8f94800b00ac0d38a8d15d600045788c990a8e149400e88dd12ca0012020c6db0056010442188b70bca1962020c957011a243a017c281155500b65968001164900ae01580010a66125c010802d000e12ac005860128dd00b601580010a66125c010854703560e240a28487029a07ca015c599096900961408ab0803b0e1c74a861911ba37aa005c02d003e031401280cb000e0a1c00e878d005a002c1408b43019e072c015401d803a00b601280cb018a001c2ee402b8c36028c96d402580460ea406280011f0e0e5c0c882550fee3d9200ec0c5000230ba00dc4eb003d002e2c580c50016001c000862701960f5c08f857b041e12f2005c0c5001600042bd858b0a8212f2005c287003a002c08f80c5000215ec14085590c72186c9d288b5004a12ea005c01d050e0d84140800b073e1562005c0c52416047c000857b0f1e0a0419085590abe18e4471800b0d8622dc00d81570e061182012c8c112ca162a00ec11f018a00042bd80cb0c360dfc1eb81f28033488c044843c801f4bec324400d82420c32005d2610b05001e197803f0f660cbc140920b038a001c005922304721bec0d694bf0012464c1a7400b865e4b740e2920b26fe0c440008dc901124d1c363800b246a473415b8191034a0c02005d2dd065e1ecc04480dd000e17bc3328dc90622068c00080b50aae182c4ba4007a5ba000419781e70f6608d437d86fd0d0e3efc00e81c524164dfc3fb8311075203e4684800b1a6a001a005c00d00324f342c9804302dd001e2ce86fb00de1b6c35693dd001e00bc50e8b4b063e3d7c0a8845a800300c40004005803e164454880bd15cd000602d87a500020014008873501510016015800b000e1324012805b000208d46e4800500461e94473806d1c4a1fdc7828159004100ae00380250016016c00082351b920014011854f0ae21e943bd878101da239c2f98e7d11ae248c604920927963c140ee4025800e002c00284c9004a0c7417880110aa900960008235000a263c3fb86611ca5002e0008233000a065c02d80dd0ae2153c3d2800b03d2181c31c94f50912000411a8dc90bc6008c8db8025241600fc2bb87f706c21d3c1c582b7005a054c0c38abe804b18040cb814d27ae0134559899e80171fdc002805b0c2a000411a8dc90046001c034800b0d060094905874f200d0096300804d00560322005c00100b6372411a8023011605a447381a92861001e1198001800a016c011854f0f4a1fdc0008615000e4b941ec940d07b657642bf85810012002c0068427091a0104012817c8083065c01183e3077a03242f28ee522d9001e00280010c2a001c3fb8041004608c41e1404180b608c41e74001800a016c01180070fee03742b887a500be000458d80411e0a022c0b4877908a64c0c5d88335076a0282020c05b0a9e0f64a0683db0afe1604005800d084e12347f98f0708663ffa000c05f00b6008c3fb854f0ae21e9400887f3091200047fe90a5281a3fa2000c05b0ae21e942a780110fe6122447680dd0cce00142058041000201d49728e76808303e402084e709c2164202fc05b01ba153c2b887a502b6017c00886670fe623b4244800125ca503473b840b1ff9017e0028312800f001404b805f09920184003920b0ad10186002805f0992016c04b851f00c20a1c03b807d01320664035879d06f250ecab140778992016c905803f0fee08fc3a7829d1df101ae002831d09da2bba030c00500be132402d809703661d3caec920b063a52640cc405f80b6025c28f86150c02032402f93d724161fdc053874f0551017e0cb80c90bca18041d4859b09ee00ac487899f09d621143b68abb15223a5416b839c805713ac18e400780b61d3c04b80050a9e1854218815b086a16e40d989e30ad20a1c1c581ea800b00ac4aa805b01ba00ac11a822725ca00140038d790e9e153c2b887a51cfa239c0ad805f02de025c0a080e92002) (ReplayFast.packedGroup 6 0x15c403d809e80a7004c01884eb0db6329c98e893c808b004c37286e126da009a020c0230b9100be3fb8013004608cc044802f007702bc37090c0805f004c27587f7050208cc11a802f005a004c36d81750a9a01149bd803b006224f4923936e8077008c04c402f805a004c36d854d011205d41198045005d00b601682310026014c113804100460f42016c053002600ec01694e500560894023cf8302e213dc00b402b804600ac1ea402d80a600b48c0803b804600ec02383e1093d011e0118058805b014c011805b04620894016805b044a08c4029802300be091c023808f0155017e02d823100a6008c03183d500624c6402f406380b60894118805304c20f2498c80230156409202dc0530026008c5db933904b609841328cb50552089c02d8033080e102c84e931921e9016e0098053176e008c99c826505523e0c164800a80a7004c01182330452022402986530dc20e9a029c233045208d40298089247e0082029c0230d4e39fc20392571f25011613d80310686090c127402780464b0483a4025804e008c87e80650062409c14080130db60a8c00093ff004900ae13083c8802700ac009808a8073008c6a340138026001e00380c4805700ac112802b07c200ac0098039000e0a9402282a3012253143d683bf036e0b9422e8f6b0df901160098039054a00ac113803a807300e40158229044e0f8401dc02327e2539413283d4807300ac114814b002600c402285a7019900ae011802b046a00e424f8013080a01f411886fb26da008c0294039805608d4009803b274600e4003832f0902169c03f4039829608c4020402b804600ac01c87f706e6101c029c25f00b6099482f4039a576008c0318053093d00ae011802b00724c64031824700a7022411985b507ba008201cc0230d4e02ac165402b859e004c01894e5137a022415282330baa4154010814b005648fc813809a8057101c03a400d80620032009c01d0025007e01c82ce802700ac03b801f002608cc06383970073102c123403580ce002a009c077002600d40468172806b00ac0098077003e014c0b88143027e05040da81bb006a01ac01c833880d700c47c54053802601dc0b88143027e04f40a081b5037600ac00f80350bda008c19c89bd069e24f49fd921302ea1fdc13740358c1639c41f0839729c900ae00f80348027007c01580a10026014c039847506fe1292029caef06fe2cb2009c02b032602840528013003e052c136802300624204029806b048e08a4044823320a244bc8748eed0ff2200c103820905c2172c2d180732ad22bba035c40b005501661f08062808f091c01194e5008e018a01ac06b001500ae050807700260b3c00f8f7880270374015801300ee007c0a5826d088e00d425c8059018a00040ca4059804600c476f8e9700b2173c1f64035803e052c0098095023a00d41794095806250448134035806a005c27080fe806b075c015836124fa21143ea80df014e0c92015c193003e0d8405a84750056074c279852d00021294267820f0129004e00f8013015200d40c9823b06120d8405980b580e6005a059c4750056074c1d5883f101a13cc2968001014a08fc1344035802608cc03b8035266a0004011819507a900d699a80a900ee008c0009319002e065418984ed006a399a058c023183902a600f814b0062017a04acb1300e61402009c013012a01dc01981930452008c05080a507c240ba052c61b033a01cc25240a180024cd204ac01f029600c404a943d00ca404c98e4095802607e41f18361003e168c04a80a712f102562d1815f029600c404a80df00e62bbc3ce81d725460ec40df883f204e20347ee40958b46057c0a580310f9a1f3c435880d2732099c2fe81be80271fdc00f814b00ee00c411c854d00260b0c0118095013307c420389ba802700c4a1e80650c16004c4618148812b0f8c011815f0b46005c03981d1162a06fc22783b712f1024e00082a2811b0784062407780ee007c045c01d072d020e02a8405221900961f1830502be07342d18025037d01de00f8231029601dc020c22700e20104010868d007600c407593cb298a033497987810efa4a3c474407780ee002a03ec22725ca01d203bc01f044e008c11a849f00d64b94202807580460a347ac8263223901ae1bb838316d5007e00f8231003e08943fb801f076a08cc011802d80c6127a00fc281018a01ac0168107037a038c08281cb24160d8496a87cf0fca002c00f8545285900b6005806b25ba147c03a802d167218e423b86a3171501d6260863908ee1a8c280402d8c361e3c01681cb01464b6c5e7406ba4160d840008be7174602cc25281cb017e03843e787e500d601bc0398b2d25ba147c0ea406b80022f9c25281cb017e03843e787e50fee002c905836100d62cb496e851f053d01ae08b80da80d30b3423340618126411404a911080bf409c06e4031818a000490b805f0d32087410b80c500d20184018802e80d3087c3fb82170442179a02fc7f7042e087402f8069004602bc044821f0bcd01a610e8217018a00043fb827700c2052c003920b06c2002c35c847e80bf085c3fb805f004601a4057808924aa087c9864069818a000413b814b000e1ae413b800b043e088403089210046085c3fb80d900d2098c83a840320cd01a683b8f970691017e02f8061042e1fdc0348023015d)) (q (ReplayFast.packedGroup 5 0x548c88009005e0a0400b81670d7d005e0028007009900560028015002e040c044905513061eac0624017844250f40e28e2103fd0056002800703f208e437d880b11a20612002c00501721ae400b800504661a3400383290de24f748c48925002a06ba00bc7f7002e0eec1dc800703f2013c00280890d1a506c18682811e62234417c82fb2646071c00e810f0031007608580d302a900660038767069d005e002805b0d1a506c05c86b903f2001c044830d009e1a341a78def257a2514492809d010900163fb8005001f0ed40174005800e07e400284a7053a1324203841c800b008c002840703f2001c014906503f61ffc428806d040a18141db8169286223641fc8e5e800b001c0b880050de6005a002c1f9000e001472e4007846a001c03882310046002c0fc8e3101d6023c007802f03c6010c0c6400f801601bc14e84c900aa0b64202910e800f001c01e821f00ba08c40fc800f02c601e400c83e70296044c00e80930201007601e80348033006400381f9001e058c11a805d0462008c0998281003a004c2e4894700a5007611a82310046004c154826326710066003821f00ba08c400c883b001e08d404b86fb1016035c1ca8397007a01e41408127038236d4a4040078462002c037804703f2008c0058007008a194a003c01d046a008c00581f9000e3bd4214802f03be0eec0f1887b000606c417f834b1b02356caa7401d804607e4005829d00c2132416c82631ead001e01181f9000e002c979801d005e0a040d8805387720eec0c7824d049217d4af393a6803b4bcc9e6800b03f20a740e4801c800f002c0fc8007008a0084264808905a630d41234007800e08d404b8396808f02049b6829c808b0b1c034404183f2355c78d4039802613ac0674035a32200d2017c003029500b619683e6804f142c7d24025853a039a00ec023015e144c16890c0800b008c74382631dad000e00182250026089c0238003044a08a411380050066101c20583e121e900161408003044a08a4113802d000a0f848098024800b0a0400182250452089c00986db0062002c1f08319069e4fc498e8787010d000e01787f7005a0a04002801d002613c4275823101621004011840725be000c2f39013001617b47f840038462004c36d80232426495478885f70016400c01c80e50582000c7908345129641b477290cb01f63fda00ec281000a08c4205801d018d001601787f7004600c411c806f0106004c3fb802f008200c4140823909d613dc01680230dca1b84013804525be001402c805300b702e41c740598046187c80980e4800b09e40178031050208e43fb802d004653ac00280c50e9e) (q (ReplayFast.packedGroup 4 0x1b6c00180232aca22cc8f686b9240e08ec01d4005805e4b7428f920b06c200fc0098003003600bc02b88e30c3622d400288c10dc24cca003c233000d000e0018038800b00148224009800a3c92003c231005e0ed4005802d044a002400380052bb20f22004c00506ea0f2492a8131057e102c6344007800a0dd4115840b004d00160058009002a0014003800d0016002400a80051b924954007400d801a0042002c00503f20adc0448040802b07e400480070bc600c411c4011800a001c0fc8050801f00147cb849c8013003c119800b000a001c0048011059e0aec75484051d5d004600580050816091c15d840721a1002600780090466004400a874f0181005619e80c4802300540058017080a004200bc005000e0c0a00ac00b000a101c2058b4680230014003942a801f5764004c2330016001c004802f076a007a004c00505aa02b2002c00f001200bc140800b000a372400381f907720ed41dd81811e6200948ea8130801f1a340028fbf00224b4a004c0051b92012c00580070a16007a002c003000e0024119800529ca07e401540098012001400a880b0016003c0038017058e0b549de4017880e0b3a00ac009000e01340a5400f902a3c7c88f4009800a07e40108089000e002c022803309920b4c02490e0800b003c002800703f2) (ReplayFast.packedGroup 1 0x380130db6000c0628001000a00da001c02f0016004c36d80c5000200fc3fb8005000603cc051814f0d720022001c02f018a004c00087f7007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32510 : (runProg 6 (evenMask 217) (s32510,get4 s32510 0) p32510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h78 h84 h86 h88 h90 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7162,(R u1 Z5 1)⟩,⟨Z917,Z4748,Z917,Z917⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5531 u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2732 113),Z6495,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3729,Z7351,Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4900,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2109,(R Z5688 u106 106),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6751,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4014 u102 102),Z7665,(R u65 Z437 65)⟩,⟨Z1389,(R Z5028 u102 102),Z1389,Z1389⟩,⟨Z2319,(R Z5843 u106 106),Z2319,Z2319⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4466,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5167 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z7012,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,Z7198,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4811,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1918 u102 102),(R (R Z5559 u90 90) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2773 22),Z6558,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z256,Z3764,Z7433,Z256⟩,⟨Z1259,Z4954,Z1259,Z1259⟩,⟨Z2145,(R Z5735 u106 106),Z2145,Z2145⟩,⟨Z2981,Z6790,Z2981,Z2981⟩⟩,⟨⟨Z480,Z4110,Z7697,Z480⟩,⟨(R u84 Z1425 84),Z5049,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2349,Z5954,Z2349,Z2349⟩,⟨Z3177,Z6914,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),Z4538,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5191 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z6158,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z7044,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7234,(R u65 Z65 65)⟩,⟨Z1038,Z4836,Z1038,Z1038⟩,⟨(R Z1947 u40 40),(R Z5586 u90 90),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2840 127),Z6663,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z7576,(R u15 Z309 15)⟩,⟨Z1296,(R Z4975 u90 90),Z1296,Z1296⟩,⟨Z2230,(R Z5793 u102 102),Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z6829,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4174 u78 78),Z7746,(R u79 Z544 79)⟩,⟨Z1471,(R (R (R Z5106 u78 78) u90 90) u102 102),Z1471,Z1471⟩,⟨Z2365,Z6019,Z2365,Z2365⟩,⟨Z3215,Z6968,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),Z4634,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨(R u113 Z2577 113),Z6227,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7256,(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),(R Z4875 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2065 104),(R Z5634 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2886,Z6723,Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,Z7633,(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z4999,Z1341,Z1341⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5812 u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u44 Z3087 44),Z6855,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z599,Z4362,Z7806,Z599⟩,⟨Z1500,(R (R Z5139 u78 78) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6055,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6988,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z791 79),Z4696,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5504,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2645,Z6310,Z2645,Z2645⟩,⟨Z3434,Z7128,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7170,(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z4755 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1834 36),(R Z5536 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),Z6518,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,Z7397,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4907 u78 78) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5718 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6755,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,Z7683,(R u65 Z447 65)⟩,⟨Z1394,Z5034,Z1394,Z1394⟩,⟨Z2329,(R Z5848 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3139 63),Z6898,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4498,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u22 Z1520 22),(R (R Z5175 u78 78) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),Z6107,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z7024,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7215,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4815 u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1929,(R (R Z5568 u90 90) u106 106),Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z6566,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z265,Z3773,Z7442,Z265⟩,⟨(R Z1282 u90 90),(R Z4959 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2149 44),Z5741,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2988,Z6808,Z2988,Z2988⟩⟩,⟨⟨Z485,(R Z4130 u78 78),Z7728,Z485⟩,⟨(R u84 Z1429 84),Z5054,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2353,Z5963,Z2353,Z2353⟩,⟨Z3199,Z6933,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z734 15),Z4546,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R (R Z5424 u90 90) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z7052,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7238,(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1999 u40 40),(R Z5599 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),Z6702,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,Z7584,(R u79 Z331 79)⟩,⟨Z1300,Z4980,Z1300,Z1300⟩,⟨(R Z2237 u108 108),(R (R Z5798 u102 102) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3049 127),Z6837,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4186 u78 78),Z7758,(R u79 Z555 79)⟩,⟨Z1481,(R (R Z5113 u78 78) u90 90),Z1481,Z1481⟩,⟨Z2369,Z6027,Z2369,Z2369⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z759 15),(R Z4658 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5474 u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6250,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7105,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7269,(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4882,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5650,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u88 Z2892 88),Z6730,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3886,Z7641,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1363,Z5006,Z1363,Z1363⟩,⟨(R u44 Z2255 44),(R Z5816 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3099,Z6872,Z3099,Z3099⟩⟩,⟨⟨Z608,(R Z4378 u90 90),Z7817,Z608⟩,⟨Z1504,(R Z5144 u78 78),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6066,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6992,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z811,Z4720,Z811,Z811⟩,⟨(R u36 Z1772 36),(R Z5509 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2678,Z6406,Z2678,Z2678⟩,⟨Z3455,Z7134,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7175,(R u65 Z23 65)⟩,⟨(R u84 Z951 84),(R Z4764 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1886,(R Z5540 u90 90),Z1886,Z1886⟩,⟨Z2753,Z6534,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3745,Z7422,(R u65 Z227 65)⟩,⟨Z1235,(R (R Z4914 u78 78) u106 106),Z1235,Z1235⟩,⟨(R u44 Z2137 44),(R Z5722 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2953 113),Z6762,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4066 u90 90),Z7687,Z459⟩,⟨Z1400,(R Z5039 u106 106),Z1400,Z1400⟩,⟨Z2339,Z5857,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6902,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R Z4520 u102 102),Z692,Z692⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5179 u78 78),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2535 113),Z6130,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z7034,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7219,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4822 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1933,(R Z5573 u90 90),Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6590,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3823,Z7451,(R (R Z295 u78 78) u102 102)⟩,⟨Z1287,Z4965,Z1287,Z1287⟩,⟨Z2153,Z5749,Z2153,Z2153⟩,⟨Z2992,Z6817,Z2992,Z2992⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4146 u78 78),Z7733,(R (R Z509 u90 90) u106 106)⟩,⟨Z1439,(R Z5091 u78 78),Z1439,Z1439⟩,⟨Z2357,Z5990,Z2357,Z2357⟩,⟨Z3203,Z6937,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4593 u102 102) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),Z5431,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2568 113),Z6186,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),Z7067,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7246,Z88⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨(R u104 Z2006 104),Z5605,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,Z6711,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3866,Z7594,(R u79 Z343 79)⟩,⟨Z1304,Z4985,Z1304,Z1304⟩,⟨(R u44 Z2243 44),(R Z5802 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3057 127),Z6842,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,Z4326,Z7766,Z565⟩,⟨Z1491,(R (R Z5120 u78 78) u106 106),Z1491,Z1491⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6035,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3223,Z6978,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z763 15),(R Z4670 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5480 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6270,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,Z7112,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3686,Z7287,(R u36 Z150 36)⟩,⟨Z1142,(R Z4886 u106 106),Z1142,Z1142⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5659,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2899 104),Z6737,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3963,Z7646,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1369,Z5011,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5820 u106 106),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3110,Z6880,Z3110,Z3110⟩⟩,⟨⟨(R Z615 u108 108),(R Z4406 u90 90),Z7842,(R Z615 u108 108)⟩,⟨(R u22 Z1508 22),(R (R Z5159 u78 78) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u104 Z2495 104),Z6078,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3247 63),Z6998,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5515 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2691 84),Z6442,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3462,Z7144,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z7190,(R u65 Z28 65)⟩,⟨(R u84 Z999 84),Z4802,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1896,(R (R Z5555 u90 90) u102 102),Z1896,Z1896⟩,⟨Z2767,Z6546,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3759,Z7428,(R u65 Z238 65)⟩,⟨Z1248,(R Z4919 u78 78),Z1248,Z1248⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨Z2965,Z6781,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4096 u106 106),Z7693,Z472⟩,⟨Z1407,Z5044,Z1407,Z1407⟩,⟨Z2344,Z5864,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6907,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z4528 u106 106),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6139,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z7040,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7227,(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),Z4827,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1943,(R Z5582 u90 90),Z1943,Z1943⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3830,Z7488,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1292,(R (R Z4970 u90 90) u102 102),Z1292,Z1292⟩,⟨Z2189,(R (R Z5789 u102 102) u106 106),Z2189,Z2189⟩,⟨(R (R Z3014 u90 90) u106 106),Z6825,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4162 u78 78) u106 106),Z7740,(R u15 Z518 15)⟩,⟨Z1452,(R Z5100 u78 78),Z1452,Z1452⟩,⟨Z2361,Z5999,Z2361,Z2361⟩,⟨Z3211,Z6944,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z745 79),(R Z4606 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1646 88),Z5443,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2573 113),Z6199,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7251,(R u1 Z104 1)⟩,⟨(R u22 Z1084 22),(R (R Z4869 u102 102) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2013 104),(R Z5623 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6719,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3875,Z7627,Z353⟩,⟨Z1308,Z4990,Z1308,Z1308⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5806 u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3068,Z6847,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z585 44),Z4346,Z7785,(R u44 Z585 44)⟩,⟨Z1495,(R (R Z5131 u78 78) u106 106),Z1495,Z1495⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6043,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3227,Z6982,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z767 15),Z4688,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5490 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2633 113),Z6290,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3701,Z7296,(R u84 Z175 84)⟩,⟨(R u88 Z1158 88),Z4890,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2090,(R Z5674 u102 102),Z2090,Z2090⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6745,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3998,Z7651,(R u1 Z414 1)⟩,⟨Z1381,(R Z5024 u102 102),Z1381,Z1381⟩,⟨(R u44 Z2265 44),(R Z5838 u106 106),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R Z3120 u108 108),Z6884,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4426,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5163 u78 78) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z6090,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z7003,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z864,(R Z4742 u102 102),Z864,Z864⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5520 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2707 49),Z6463,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z7150,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7167,(R u1 Z9 1)⟩,⟨Z934,Z4749,Z934,Z934⟩,⟨(R u36 Z1828 36),(R (R Z5533 u90 90) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),Z6502,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3732,Z7356,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4901,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2121,(R Z5689 u106 106),Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6752,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,Z7674,(R u65 Z440 65)⟩,⟨Z1390,(R Z5029 u106 106),Z1390,Z1390⟩,⟨Z2326,(R Z5844 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6891,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4470,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1517 22),(R (R Z5172 u78 78) u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2528 113),Z6099,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7013,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7199,(R u65 Z34 65)⟩,⟨(R u84 Z1006 84),Z4812,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1919 u102 102),(R Z5564 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩⟩,⟨⟨(R u22 Z261 22),Z3765,Z7434,(R u22 Z261 22)⟩,⟨Z1260,Z4955,Z1260,Z1260⟩,⟨Z2146,(R Z5736 u106 106),Z2146,Z2146⟩,⟨Z2984,Z6791,Z2984,Z2984⟩⟩,⟨⟨Z482,Z4114,Z7702,Z482⟩,⟨Z1426,Z5051,Z1426,Z1426⟩,⟨Z2350,Z5955,Z2350,Z2350⟩,⟨Z3194,Z6915,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4540,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5192 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6159,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),Z7047,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7235,(R u65 Z66 65)⟩,⟨Z1063,Z4838,Z1063,Z1063⟩,⟨(R Z1948 u40 40),(R Z5591 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2841 127),Z6667,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,Z7577,(R u15 Z314 15)⟩,⟨Z1297,(R Z4976 u90 90),Z1297,Z1297⟩,⟨Z2231,(R Z5794 u102 102),Z2231,Z2231⟩,⟨(R u63 Z3025 63),Z6830,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4176 u78 78),Z7747,(R u79 Z545 79)⟩,⟨Z1478,(R (R (R Z5108 u78 78) u90 90) u106 106),Z1478,Z1478⟩,⟨Z2366,Z6022,Z2366,Z2366⟩,⟨Z3216,Z6969,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5460,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2593,Z6231,Z2593,Z2593⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7262,(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),(R Z4876 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2066 104),(R Z5635 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2888 104),Z6727,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,Z7634,(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R Z5003 u102 102),Z1343,Z1343⟩,⟨(R u44 Z2252 44),(R Z5813 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3089,Z6859,Z3089,Z3089⟩⟩,⟨⟨Z602,Z4366,Z7807,Z602⟩,⟨Z1501,(R (R Z5141 u78 78) u106 106),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6058,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z6989,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4698,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨Z2647,Z6311,Z2647,Z2647⟩,⟨Z3451,Z7129,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7171,(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z4757 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5537 u90 90),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2744 113),Z6522,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7411,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4908 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5719 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6756,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4038,Z7684,(R u65 Z449 65)⟩,⟨Z1395,(R Z5036 u106 106),Z1395,Z1395⟩,⟨Z2330,(R Z5850 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨Z1530,(R (R Z5176 u78 78) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6110,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7216,(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R (R Z4817 u90 90) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1930,(R (R Z5569 u90 90) u106 106),Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),Z6567,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z267 22),Z3774,Z7443,(R u22 Z267 22)⟩,⟨(R Z1283 u90 90),Z4962,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2150 44),Z5745,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2989,Z6809,Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4134 u78 78) u90 90),Z7730,(R (R Z506 u78 78) u90 90)⟩,⟨Z1430,Z5055,Z1430,Z1430⟩,⟨Z2354,Z5966,Z2354,Z2354⟩,⟨Z3200,Z6934,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4550,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1627 u24 24),(R Z5427 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6170,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z7057,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7239,(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),(R Z4852 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2001 u40 40),Z5600,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6703,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7587,(R u79 Z335 79)⟩,⟨Z1301,(R Z4982 u102 102),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R (R Z5799 u102 102) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3050 127),Z6838,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4314 u90 90),Z7763,(R u79 Z556 79)⟩,⟨Z1482,(R (R Z5114 u78 78) u90 90),Z1482,Z1482⟩,⟨Z2370,Z6030,Z2370,Z2370⟩,⟨Z3220,Z6973,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z760 15),(R Z4660 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5477 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2607 49),Z6254,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,Z7106,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7270,(R u65 Z130 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4883 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5652,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6731,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3895,Z7642,(R u88 Z391 88)⟩,⟨Z1364,Z5008,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5817 u106 106),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3101,Z6873,Z3101,Z3101⟩⟩,⟨⟨Z612,(R (R Z4386 u90 90) u102 102),Z7839,Z612⟩,⟨(R u22 Z1505 22),(R Z5146 u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2454,Z6067,Z2454,Z2454⟩,⟨(R u63 Z3239 63),Z6993,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4722,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1774 36),(R Z5510 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u84 Z2682 84),Z6410,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,Z7135,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z7177,(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z4766 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1892,(R Z5541 u90 90),Z1892,Z1892⟩,⟨Z2756,Z6535,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7423,(R u65 Z232 65)⟩,⟨Z1236,(R Z4915 u78 78),Z1236,Z1236⟩,⟨(R u44 Z2138 44),(R Z5723 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2955 113),Z6763,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,Z4078,Z7688,Z460⟩,⟨Z1401,(R Z5040 u106 106),Z1401,Z1401⟩,⟨Z2340,Z5858,Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z6904,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4522,Z693,Z693⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5183 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z7035,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7224,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4823 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1934,(R Z5574 u90 90),Z1934,Z1934⟩,⟨Z2806,Z6591,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,Z7458,(R (R Z296 u86 86) u102 102)⟩,⟨Z1289,(R Z4966 u90 90),Z1289,Z1289⟩,⟨Z2154,Z5750,Z2154,Z2154⟩,⟨Z3002,Z6818,Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4148 u78 78),Z7737,(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u84 Z1440 84),(R (R Z5093 u78 78) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2358,Z5991,Z2358,Z2358⟩,⟨Z3208,Z6938,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4596 u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),Z5432,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6190,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),Z7069,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7247,(R u1 Z91 1)⟩,⟨(R u22 Z1081 22),Z4857,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2007 104),Z5606,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,Z6713,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z7596,(R u79 Z344 79)⟩,⟨Z1305,Z4987,Z1305,Z1305⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5803 u102 102),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3061 127),Z6844,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,Z4328,Z7767,Z579⟩,⟨Z1492,(R Z5125 u78 78),Z1492,Z1492⟩,⟨(R (R Z2397 u78 78) u106 106),Z6038,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3224,Z6979,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z764 15),Z4676,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R Z5481 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6278,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,Z7115,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3688,Z7290,(R u36 Z159 36)⟩,⟨(R Z1153 u24 24),(R Z4887 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u88 Z2900 88),Z6738,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3978 u78 78),Z7648,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R Z5021 u102 102),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5822 u106 106),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3115,Z6881,Z3115,Z3115⟩⟩,⟨⟨(R Z616 u108 108),(R Z4410 u90 90),Z7849,(R Z616 u108 108)⟩,⟨(R u22 Z1509 22),(R (R Z5160 u78 78) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2503 u108 108),Z6079,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3248 127),Z6999,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4737 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5517 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z6450,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3464,Z7146,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,Z7191,(R u65 Z29 65)⟩,⟨(R u84 Z1000 84),(R Z4804 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,(R (R Z5556 u90 90) u102 102),Z1897,Z1897⟩,⟨(R u22 Z2768 22),Z6547,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7430,(R u65 Z239 65)⟩,⟨Z1254,(R Z4920 u78 78),Z1254,Z1254⟩,⟨Z2142,(R Z5732 u106 106),Z2142,Z2142⟩,⟨Z2972,Z6782,Z2972,Z2972⟩⟩,⟨⟨Z475,Z4098,Z7694,Z475⟩,⟨Z1410,Z5045,Z1410,Z1410⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6908,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4530,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5188 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6147,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z7041,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7228,(R u65 Z62 65)⟩,⟨Z1023,(R Z4829 u102 102),Z1023,Z1023⟩,⟨Z1944,(R Z5583 u90 90),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6619,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3831,Z7567,Z300⟩,⟨Z1293,(R (R Z4972 u90 90) u106 106),Z1293,Z1293⟩,⟨(R u44 Z2191 44),(R Z5790 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6826,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4164 u78 78) u106 106),Z7742,(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5102 u78 78) u90 90),Z1464,Z1464⟩,⟨Z2362,Z6007,Z2362,Z2362⟩,⟨Z3212,Z6945,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z747 79),(R Z4610 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1647 88),(R Z5447 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2574 113),Z6203,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7253,(R u65 Z115 65)⟩,⟨(R u22 Z1085 22),(R Z4870 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,Z5630,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),Z6720,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3877,Z7630,(R Z374 u24 24)⟩,⟨Z1310,(R Z4993 u102 102),Z1310,Z1310⟩,⟨(R u44 Z2248 44),(R Z5807 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3071,Z6850,Z3071,Z3071⟩⟩,⟨⟨Z586,Z4350,Z7791,Z586⟩,⟨Z1496,(R Z5134 u78 78),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6050,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,Z6983,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z768 15),Z4692,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5491 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3703,Z7332,(R u84 Z181 84)⟩,⟨(R u88 Z1159 88),Z4892,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,(R Z5676 u102 102),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6746,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7657,(R u1 Z415 1)⟩,⟨Z1382,(R Z5025 u102 102),Z1382,Z1382⟩,⟨Z2295,(R Z5839 u106 106),Z2295,Z2295⟩,⟨(R Z3121 u108 108),Z6886,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4434 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5164 u78 78) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6091,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z7006,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4744 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1821 36),(R Z5521 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2719 49),Z6482,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z7159,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7168,(R u1 Z12 1)⟩,⟨Z935,Z4750,Z935,Z935⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5534 u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2738 113),Z6503,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,Z7361,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4903,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2122,(R Z5690 u106 106),Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6753,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4022 u106 106),Z7677,(R u65 Z441 65)⟩,⟨Z1392,Z5032,Z1392,Z1392⟩,⟨Z2327,(R Z5845 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6893,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4472,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1518 22),(R (R Z5173 u78 78) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2529 113),Z6103,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z7014,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7200,Z35⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4813 u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1920 u102 102),(R (R Z5566 u90 90) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,Z6562,Z2790,Z2790⟩⟩,⟨⟨Z262,Z3767,Z7440,Z262⟩,⟨Z1273,(R Z4957 u102 102),Z1273,Z1273⟩,⟨(R u44 Z2147 44),(R Z5737 u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2986,Z6806,Z2986,Z2986⟩⟩,⟨⟨Z483,Z4116,Z7706,Z483⟩,⟨Z1427,Z5052,Z1427,Z1427⟩,⟨Z2351,Z5959,Z2351,Z2351⟩,⟨Z3195,Z6916,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z7050,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7236,(R u65 Z67 65)⟩,⟨Z1064,(R Z4842 u106 106),Z1064,Z1064⟩,⟨(R Z1950 u40 40),Z5593,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,Z7578,(R u15 Z320 15)⟩,⟨Z1298,(R Z4977 u90 90),Z1298,Z1298⟩,⟨Z2235,(R (R Z5796 u102 102) u106 106),Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z6831,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4178 u78 78),Z7755,(R u79 Z550 79)⟩,⟨Z1479,(R (R Z5111 u78 78) u90 90),Z1479,Z1479⟩,⟨Z2367,Z6023,Z2367,Z2367⟩,⟨Z3217,Z6970,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z752 79),(R Z4652 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,Z7263,(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),Z4878,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2076 104),(R Z5636 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2889 88),Z6728,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,Z7639,(R (R Z379 u24 24) u40 40)⟩,⟨Z1344,Z5004,Z1344,Z1344⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5814 u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u44 Z3091 44),Z6860,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z603,(R Z4370 u90 90),Z7813,Z603⟩,⟨(R u22 Z1502 22),(R Z5142 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6990,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4706,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1770 36),Z5506,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),Z6338,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7172,(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R (R Z4759 u78 78) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5538 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6526,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z7412,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4910 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5720 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6760,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,Z7685,(R u65 Z450 65)⟩,⟨Z1397,(R Z5037 u106 106),Z1397,Z1397⟩,⟨Z2331,(R Z5851 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4510,Z689,Z689⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R Z5177 u78 78) u106 106),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z7031,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7217,(R u1 Z39 1)⟩,⟨(R u84 Z1011 84),(R (R Z4819 u90 90) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1931,(R (R Z5570 u90 90) u106 106),Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z6579,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z269,Z3793,Z7444,Z269⟩,⟨(R Z1285 u90 90),Z4963,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2151 44),Z5747,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2990,Z6814,Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4138 u78 78),Z7731,(R (R Z507 u78 78) u106 106)⟩,⟨(R u84 Z1437 84),Z5056,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2355,Z5970,Z2355,Z2355⟩,⟨Z3201,Z6935,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z737 15),Z4552,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1628 u24 24),(R Z5429 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6175,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),Z7058,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7244,(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),Z4853,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5601 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6706,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7588,(R u79 Z340 79)⟩,⟨Z1302,Z4983,Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R (R Z5800 u102 102) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3051 127),Z6839,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,Z7764,(R u79 Z557 79)⟩,⟨Z1483,(R Z5116 u78 78),Z1483,Z1483⟩,⟨Z2372,Z6031,Z2372,Z2372⟩,⟨Z3221,Z6974,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z761 15),(R Z4662 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5478 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),Z6255,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,Z7107,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7280,Z139⟩,⟨Z1129,(R Z4884 u106 106),Z1129,Z1129⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5654 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2897 104),Z6735,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z392 104),(R Z3903 u78 78),Z7643,(R u104 Z392 104)⟩,⟨Z1366,Z5009,Z1366,Z1366⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5818 u106 106),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3106,Z6878,Z3106,Z3106⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4393 u90 90) u106 106),Z7840,(R Z613 u108 108)⟩,⟨Z1506,(R Z5147 u78 78),Z1506,Z1506⟩,⟨(R Z2478 u40 40),Z6070,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),Z6995,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4726,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,(R (R Z5512 u90 90) u102 102),Z1791,Z1791⟩,⟨Z2684,Z6411,Z2684,Z2684⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7186,(R u65 Z25 65)⟩,⟨Z969,(R Z4767 u78 78),Z969,Z969⟩,⟨Z1893,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1893,Z1893⟩,⟨(R u22 Z2762 22),Z6538,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7424,(R u65 Z233 65)⟩,⟨Z1241,(R Z4917 u78 78),Z1241,Z1241⟩,⟨(R u44 Z2139 44),(R Z5724 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z465,(R Z4086 u102 102),Z7689,Z465⟩,⟨Z1404,(R Z5041 u106 106),Z1404,Z1404⟩,⟨Z2342,Z5860,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6905,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4524,Z694,Z694⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5184 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7036,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,Z7225,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4824 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1941,(R Z5579 u90 90),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6595,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3827,Z7459,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1290,(R Z4967 u90 90),Z1290,Z1290⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨(R Z3012 u106 106),Z6819,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z4154 u78 78) u102 102),Z7738,(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨(R Z1443 u90 90),(R (R Z5095 u78 78) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2359,Z5994,Z2359,Z2359⟩,⟨Z3209,Z6942,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),(R Z4600 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1643 88),(R Z5436 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2570 113),Z6194,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3316,Z7070,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z7248,(R u1 Z100 1)⟩,⟨(R u22 Z1082 22),Z4858,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2009 104),Z5607,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z6714,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,Z7604,(R u79 Z346 79)⟩,⟨Z1306,Z4988,Z1306,Z1306⟩,⟨(R u44 Z2245 44),(R Z5804 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3062 127),Z6845,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4334 u102 102),Z7768,(R u44 Z580 44)⟩,⟨Z1493,(R Z5127 u78 78),Z1493,Z1493⟩,⟨(R (R Z2398 u78 78) u102 102),Z6039,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3225,Z6980,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z765 15),Z4680,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1723 36),(R Z5488 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2623 113),Z6282,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3697,Z7291,(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4888 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,Z5662,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6739,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3990,Z7649,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1371,(R (R Z5022 u102 102) u106 106),Z1371,Z1371⟩,⟨(R u44 Z2261 44),Z5827,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3118 u108 108),Z6882,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4418 u90 90),Z7850,(R Z617 u108 108)⟩,⟨Z1510,(R (R Z5161 u78 78) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6086,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7000,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4738,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5518 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6454,Z2700,Z2700⟩,⟨Z3465,Z7148,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,Z7192,(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4806 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1911,(R (R Z5557 u90 90) u102 102),Z1911,Z1911⟩,⟨(R u22 Z2769 22),Z6554,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z244,Z3762,Z7431,Z244⟩,⟨Z1256,(R Z4952 u90 90),Z1256,Z1256⟩,⟨Z2143,(R Z5733 u106 106),Z2143,Z2143⟩,⟨Z2977,Z6783,Z2977,Z2977⟩⟩,⟨⟨Z476,Z4100,Z7695,Z476⟩,⟨Z1413,Z5047,Z1413,Z1413⟩,⟨Z2347,Z5870,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6909,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4534,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6154,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z7042,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7229,(R u65 Z63 65)⟩,⟨(R u22 Z1025 22),(R Z4831 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1945 u40 40),(R Z5584 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2834 127),Z6622,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3832,Z7568,(R u15 Z302 15)⟩,⟨Z1294,(R Z4973 u90 90),Z1294,Z1294⟩,⟨Z2215,(R Z5791 u102 102),Z2215,Z2215⟩,⟨(R (R Z3016 u90 90) u106 106),Z6827,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4168 u78 78),Z7744,(R u79 Z539 79)⟩,⟨Z1469,(R (R Z5103 u78 78) u90 90),Z1469,Z1469⟩,⟨Z2363,Z6015,Z2363,Z2363⟩,⟨Z3213,Z6959,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z748 79),(R Z4614 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),(R Z5455 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2575 113),Z6219,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7254,(R u65 Z116 65)⟩,⟨(R u22 Z1086 22),(R Z4872 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R Z5632 u106 106),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z6721,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3878,Z7631,(R Z375 u40 40)⟩,⟨Z1311,(R Z4995 u106 106),Z1311,Z1311⟩,⟨(R u44 Z2249 44),(R Z5809 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3085 44),Z6853,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z593,Z4354,Z7792,Z593⟩,⟨Z1497,(R Z5136 u78 78),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6053,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,Z6984,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z789 79),Z4693,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5492 u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z7126,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3706,Z7343,(R u84 Z184 84)⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨Z2107,(R Z5678 u102 102),Z2107,Z2107⟩,⟨Z2912,Z6747,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z4006,Z7658,(R u1 Z426 1)⟩,⟨Z1387,(R Z5026 u102 102),Z1387,Z1387⟩,⟨Z2300,(R Z5840 u106 106),Z2300,Z2300⟩,⟨(R Z3122 u108 108),Z6888,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4454,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1514 22),(R (R Z5165 u78 78) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),Z6094,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z7007,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u84 Z906 84),Z4745,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1822 36),(R (R Z5525 u90 90) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2727 113),Z6490,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z7160,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7169,(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z4754 u78 78) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5535 u90 90) u106 106),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2739 113),Z6510,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,Z7387,(R u1 Z206 1)⟩,⟨(R u88 Z1216 88),(R Z4906 u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),(R Z5717 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6754,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4030,Z7682,(R u65 Z446 65)⟩,⟨Z1393,Z5033,Z1393,Z1393⟩,⟨Z2328,(R Z5847 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6895,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4478 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R (R Z5174 u78 78) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z6106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z7015,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7201,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4814 u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1922 u102 102),(R (R Z5567 u90 90) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),Z6563,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u22 Z263 22),Z3771,Z7441,(R u22 Z263 22)⟩,⟨Z1274,Z4958,Z1274,Z1274⟩,⟨(R u44 Z2148 44),Z5739,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2987,Z6807,Z2987,Z2987⟩⟩,⟨⟨Z484,Z4118,Z7710,Z484⟩,⟨(R u84 Z1428 84),Z5053,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2352,Z5962,Z2352,Z2352⟩,⟨Z3198,Z6921,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),Z4544,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5420 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),Z7051,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7237,(R u65 Z68 65)⟩,⟨Z1069,(R Z4850 u102 102),Z1069,Z1069⟩,⟨Z1977,Z5596,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6695,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,Z7579,(R u79 Z328 79)⟩,⟨Z1299,(R Z4978 u90 90),Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R (R Z5797 u102 102) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3045 127),Z6836,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4182 u78 78),Z7757,(R u79 Z551 79)⟩,⟨Z1480,(R (R Z5112 u78 78) u90 90),Z1480,Z1480⟩,⟨Z2368,Z6026,Z2368,Z2368⟩,⟨Z3218,Z6971,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z757 79),(R Z4654 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6246,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z7104,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7264,(R u65 Z128 65)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4879,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5648,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u104 Z2891 104),Z6729,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,Z7640,(R u88 Z382 88)⟩,⟨Z1355,(R Z5005 u106 106),Z1355,Z1355⟩,⟨(R u44 Z2254 44),(R Z5815 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3093,Z6861,Z3093,Z3093⟩⟩,⟨⟨Z605,(R Z4374 u90 90),Z7815,Z605⟩,⟨Z1503,(R Z5143 u78 78),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z6991,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4710,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1771 36),Z5508,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2669 u20 20),Z6347,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,Z7133,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7173,(R u65 Z22 65)⟩,⟨(R u84 Z949 84),(R (R Z4761 u78 78) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1873,(R Z5539 u90 90),Z1873,Z1873⟩,⟨Z2750,Z6530,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7421,(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4912 u78 78) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,(R Z5721 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6761,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4062,Z7686,(R u65 Z452 65)⟩,⟨Z1398,(R Z5038 u106 106),Z1398,Z1398⟩,⟨Z2338,Z5853,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6901,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4518 u102 102),Z691,Z691⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5178 u78 78),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6126,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z7032,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,Z7218,(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),(R Z4821 u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1932,(R (R Z5571 u90 90) u106 106),Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6587,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3794,Z7450,(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1286 u90 90),Z4964,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2152 44),Z5748,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2991,Z6815,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4142 u78 78),Z7732,(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u84 Z1438 84),(R (R Z5088 u78 78) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2356,Z5986,Z2356,Z2356⟩,⟨Z3202,Z6936,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z739 15),(R Z4590 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1629,(R Z5430 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z6182,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3298 127),Z7062,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z7245,Z87⟩,⟨(R Z1074 u86 86),Z4855,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2004 104),Z5604,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6707,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3864,Z7593,(R u79 Z341 79)⟩,⟨Z1303,(R Z4984 u106 106),Z1303,Z1303⟩,⟨Z2241,(R (R Z5801 u102 102) u106 106),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6840,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,Z4322,Z7765,Z562⟩,⟨Z1490,(R (R Z5118 u78 78) u102 102),Z1490,Z1490⟩,⟨Z2377,Z6034,Z2377,Z2377⟩,⟨Z3222,Z6976,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z762 15),(R Z4668 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5479 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6258,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,Z7108,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7282,Z141⟩,⟨Z1141,(R Z4885 u106 106),Z1141,Z1141⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5656 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2898 88),Z6736,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3930,Z7644,(R u88 Z393 88)⟩,⟨Z1367,Z5010,Z1367,Z1367⟩,⟨(R u44 Z2258 44),(R Z5819 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3108,Z6879,Z3108,Z3108⟩⟩,⟨⟨(R Z614 u108 108),(R Z4402 u90 90),Z7841,(R Z614 u108 108)⟩,⟨Z1507,(R (R (R Z5158 u78 78) u102 102) u106 106),Z1507,Z1507⟩,⟨(R u104 Z2494 104),Z6071,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3244 63),Z6997,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4730,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R (R Z5514 u90 90) u106 106),Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6438,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3460,Z7142,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7189,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4799 u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1894,(R (R Z5553 u90 90) u102 102),Z1894,Z1894⟩,⟨Z2765,Z6539,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z237 65),Z3758,Z7426,(R u65 Z237 65)⟩,⟨Z1247,(R Z4918 u78 78),Z1247,Z1247⟩,⟨(R u44 Z2140 44),(R Z5725 u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2958 113),Z6777,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R Z4088 u102 102),Z7691,Z471⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨Z2343,Z5863,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6906,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4526 u106 106),Z695,Z695⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R Z5185 u78 78),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2538 113),Z6138,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),Z7038,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7226,(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),(R Z4825 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1942,(R Z5581 u90 90),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6607,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3829,Z7486,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1291,(R Z4968 u90 90),Z1291,Z1291⟩,⟨Z2156,Z5752,Z2156,Z2156⟩,⟨(R Z3013 u90 90),Z6820,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z512,(R Z4158 u78 78),Z7739,Z512⟩,⟨Z1447,(R Z5098 u78 78),Z1447,Z1447⟩,⟨Z2360,Z5995,Z2360,Z2360⟩,⟨Z3210,Z6943,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4605 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1645,Z5441,Z1645,Z1645⟩,⟨(R u113 Z2572 113),Z6195,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7249,(R u1 Z102 1)⟩,⟨(R u22 Z1083 22),(R Z4868 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2010 104),(R (R Z5618 u102 102) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u24 24),Z6716,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3874,Z7609,Z349⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨(R u44 Z2246 44),(R Z5805 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3063 127),Z6846,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4342 u106 106),Z7774,(R u44 Z581 44)⟩,⟨Z1494,(R (R Z5129 u78 78) u102 102),Z1494,Z1494⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6042,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3226,Z6981,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),Z4682,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1737,(R Z5489 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2632 113),Z6286,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z7117,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3699,Z7292,Z172⟩,⟨(R u88 Z1156 88),Z4889,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2089,(R (R Z5673 u102 102) u106 106),Z2089,Z2089⟩,⟨(R u88 Z2903 88),Z6742,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z406,(R Z3994 u90 90),Z7650,Z406⟩,⟨Z1376,(R Z5023 u102 102),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5833,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3119,Z6883,Z3119,Z3119⟩⟩,⟨⟨Z618,Z4423,Z7852,Z618⟩,⟨(R u22 Z1511 22),(R (R Z5162 u78 78) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2515 49),Z6087,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z7001,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4740,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5519 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z7149,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,Z7193,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4809,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1912,(R (R Z5558 u90 90) u102 102),Z1912,Z1912⟩,⟨(R u22 Z2771 22),Z6555,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z247,Z3763,Z7432,Z247⟩,⟨Z1257,Z4953,Z1257,Z1257⟩,⟨Z2144,(R Z5734 u106 106),Z2144,Z2144⟩,⟨Z2978,Z6784,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4106,Z7696,Z478⟩,⟨(R Z1420 u20 20),Z5048,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨Z3175,Z6913,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),Z4536,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5190 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z7043,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7230,(R u65 Z64 65)⟩,⟨Z1037,Z4834,Z1037,Z1037⟩,⟨(R Z1946 u40 40),(R Z5585 u90 90),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7575,(R u15 Z308 15)⟩,⟨Z1295,(R Z4974 u90 90),Z1295,Z1295⟩,⟨Z2229,(R Z5792 u102 102),Z2229,Z2229⟩,⟨(R (R Z3017 u90 90) u106 106),Z6828,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4170 u78 78),Z7745,(R u79 Z543 79)⟩,⟨Z1470,(R (R Z5104 u78 78) u90 90),Z1470,Z1470⟩,⟨Z2364,Z6018,Z2364,Z2364⟩,⟨Z3214,Z6960,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z749 79),(R Z4622 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5457 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2576 113),Z6222,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7255,(R u65 Z117 65)⟩,⟨(R u22 Z1093 22),(R Z4874 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2064 104),(R Z5633 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6722,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,Z7632,(R (R Z376 u24 24) u40 40)⟩,⟨Z1314,Z4998,Z1314,Z1314⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5811 u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3086,Z6854,Z3086,Z3086⟩⟩,⟨⟨Z594,Z4358,Z7794,Z594⟩,⟨Z1499,(R Z5137 u78 78),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6054,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6986,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4694,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5493 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6306,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7127,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3719,Z7344,(R Z189 u100 100)⟩,⟨Z1181,Z4899,Z1181,Z1181⟩,⟨Z2108,Z5681,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6749,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,Z7663,(R u65 Z434 65)⟩,⟨Z1388,(R Z5027 u102 102),Z1388,Z1388⟩,⟨Z2318,(R Z5841 u106 106),Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z6889,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4462,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1515 22),(R Z5166 u78 78),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2526 113),Z6095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z7010,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4747,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5530 u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2731 113),Z6494,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,Z7161,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32510 ok32510)
