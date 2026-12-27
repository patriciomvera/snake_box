import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s19535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786448) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1004413780866187334) (lf 1400875) (lf 1400875)) (lf 2072795) (lf 3277077)) (node (node (lf 1138699) (lf 102266661453876) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 7453331357280361742344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6912794663) (lf 3342663)) (node (node (lf 10182728842672787832836) (lf 138546787516512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 565315) (lf 909830483788398612) (lf 565315) (lf 565315)) (lf 7986913395) (lf 3219847)) (node (node (lf 188431) (lf 129757338238996) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 8560136028093227171896) (lf 42336231399437) (lf 42336231399437)) (lf 68727329366077) (lf 13825065027))) (node (node (node (lf 1597575) (lf 119856968712216) (lf 1597575) (lf 1597575)) (node (lf 32439284441139) (lf 1062977070374420584) (lf 32439284441139) (lf 32439284441139)) (lf 193522637217886) (lf 3522847)) (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 846753699786293260) (lf 12416639129) (lf 12416639129)) (lf 16712016101) (lf 3342675)) (node (node (lf 12282159239) (lf 1004400582565707784) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 127551134302228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13724936103172250566708) (lf 107212852920336)) (node (node (lf 2214830097) (lf 122606553301028) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 103361878196284) (lf 1695823) (lf 1695823)) (lf 2105595) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 1116976278525444120) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 1044909887320129544) (lf 64325255864371) (lf 64325255864371)) (lf 1876131) (lf 3326251)) (node (node (lf 112160656171140) (lf 14630649946) (lf 112160656171140) (lf 112160656171140)) (node (lf 94905178124558541550665754) (lf 76973599129612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15772246187) (lf 3514795)) (node (node (lf 1946378259) (lf 122604674252808) (lf 1946378259) (lf 1946378259)) (node (lf 15638012103) (lf 846766897684250660) (lf 15638012103) (lf 15638012103)) (lf 9150697582724241866934) (lf 10469531676)) (node (node (lf 1466531) (lf 93466273767466) (lf 1466531) (lf 1466531)) (node (lf 1671368) (lf 129750157590596) (lf 1671368) (lf 1671368)) (lf 8657969249) (lf 981891933365026870))) (node (node (node (lf 13355835527) (lf 9150503880653881835548) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 765686708007419912) (lf 64324987297813) (lf 64324987297813)) (lf 7315693637) (lf 3506491)) (node (node (lf 1204243) (lf 918844281589432392) (lf 1204243) (lf 1204243)) (node (lf 139100906021045) (lf 828755793682972692) (lf 139100906021045) (lf 139100906021045)) (lf 7584211051) (lf 3441009)) (node (node (lf 18143888187405) (lf 122606552645652) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385855918146) (lf 1044928579018194986) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8389615731) (lf 12080930868)) (node (node (lf 1368229) (lf 1004411581171810364) (lf 1368229) (lf 1368229)) (lf 2040023) (lf 3383707) (lf 13087146080)))) (node (node (node (node (lf 155655) (lf 98962489376784) (lf 155655) (lf 155655)) (node (lf 102266058326154) (lf 1062958370959122502) (lf 102266058326154) (lf 102266058326154)) (lf 1679517) (lf 3490073)) (node (node (lf 2885804043) (lf 119858847760436) (lf 2885804043) (lf 2885804043)) (node (lf 1107986675685277846) (lf 846751504521461768) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16577781927) (lf 3260747)) (node (node (lf 1677910035) (lf 122607895044152) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 108856349327380) (lf 1630403) (lf 1630403)) (lf 7986896947) (lf 3359103)) (node (node (lf 1319067) (lf 1004400584444756004) (lf 1319067) (lf 1319067)) (node (lf 1495237412451287052) (lf 101160573239352) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 14020102025499227553852) (lf 786467))) (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 6124949611188743929864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1585337444088922144) (lf 3260709)) (node (node (lf 42332338626565) (lf 13422690376) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416622745) (lf 738667309266403340) (lf 12416622745) (lf 12416622745)) (lf 8255283307) (lf 3473751)) (node (node (lf 13745439023113) (lf 74773166587912) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393167559) (lf 6789203550022498926628) (lf 118211393167559) (lf 118211393167559)) (lf 8121147447) (lf 107214597963792)) (node (node (lf 6509830161) (lf 1004406082137194534) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 8707908141265799938108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2056439) (lf 107214866432046))) (node (node (node (lf 90169349832837) (lf 10469359644) (lf 90169349832837) (lf 90169349832837)) (node (lf 29140480991253) (lf 6936714436824497684488) (lf 29140480991253) (lf 29140480991253)) (lf 1892515) (lf 3457327)) (node (node (lf 3154255887) (lf 16912449632) (lf 3154255887) (lf 3154255887)) (node (lf 1126003273486450858) (lf 801730896981164052) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 62129722712141) (lf 3260771)) (node (node (lf 3959644171) (lf 1004392886252634124) (lf 3959644171) (lf 3959644171)) (node (lf 1908937) (lf 8707908128071660404772) (lf 1908937) (lf 1908937)) (lf 70926621122665) (lf 878301993364799516)) (node (node (lf 1315106069256880132) (lf 1004406083345154104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512453668972421186) (lf 1044946172009840714) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3162371) (lf 981894683016511560))) (node (node (node (lf 13745036271623) (lf 12214255662) (lf 13745036271623) (lf 13745036271623)) (node (lf 103366442524850) (lf 8560090965708674318344) (lf 103366442524850) (lf 103366442524850)) (lf 6778560549) (lf 3547567)) (node (node (lf 5570207763) (lf 9298086866831360507980) (lf 5570207763) (lf 5570207763)) (node (lf 139100905971869) (lf 846774590507466772) (lf 139100905971869) (lf 139100905971869)) (lf 7449960527) (lf 3539313)) (node (node (lf 10478020867438799962124) (lf 101159298072596) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99740291233317385788735498) (lf 828760195756130354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8255332411) (lf 13087719478)) (node (node (lf 1515687) (lf 122608834625604) (lf 1515687) (lf 1515687)) (lf 1646745) (lf 3293449) (lf 702645106632753168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297861658262689251352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 111057050419274) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1826911) (lf 3473693)) (node (node (lf 9597722763) (lf 138550545711156) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 1044909887320522760) (lf 66524279136309) (lf 66524279136309)) (lf 66528037642343) (lf 3359055)) (node (node (lf 3691175955) (lf 1004379691844468744) (lf 3691175955) (lf 3691175955)) (node (lf 11953940559313576148996) (lf 129749620391956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577880243) (lf 3506559)) (node (node (lf 1269911) (lf 122606552907812) (lf 1269911) (lf 1269911)) (node (lf 15906480331) (lf 8560181064089500958776) (lf 15906480331) (lf 15906480331)) (lf 1056887) (lf 917539))) (node (node (node (lf 1409359877) (lf 819738702581776408) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 8559919828922833928200) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 843811) (lf 3211559)) (node (node (lf 9887797112474035109892) (lf 13690994764) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1515673) (lf 801717707270930444) (lf 1515673) (lf 1515673)) (lf 8255266891) (lf 3440987)) (node (node (lf 10330320810210796666888) (lf 1004413776705437704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466154191170060422) (lf 6936804524210208047140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986667575) (lf 10201096216)) (node (node (lf 1335331) (lf 1004413778718703654) (lf 1335331) (lf 1335331)) (node (lf 13893165199) (lf 108859436351556) (lf 13893165199) (lf 13893165199)) (lf 2023647) (lf 7516741678))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286613) (lf 8560027915313891016712) (lf 33538930286613) (lf 33538930286613)) (lf 1990851) (lf 3359031)) (node (node (lf 5301985295) (lf 98962489376814) (lf 5301985295) (lf 5301985295)) (node (lf 33539064504349) (lf 891802890870751252) (lf 33539064504349) (lf 33539064504349)) (lf 110016824881924623630630988) (lf 3211625)) (node (node (lf 10537361547) (lf 76972189843468) (lf 10537361547) (lf 10537361547)) (node (lf 50033081294923) (lf 801732000922091558) (lf 50033081294923) (lf 50033081294923)) (lf 13872496543863466164280) (lf 107212853477404)) (node (node (lf 1026919682161262724) (lf 1004411580903374904) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 65426781003847) (lf 3227907) (lf 963882483530252364))) (node (node (node (lf 40133315338245) (lf 13825065006) (lf 40133315338245) (lf 40133315338245)) (node (lf 1499191) (lf 7305739390291907379208) (lf 1499191) (lf 1499191)) (lf 129757943210148) (lf 3260741)) (node (node (lf 12013723795) (lf 1135019264605683788) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 101159633616916) (lf 516143) (lf 516143)) (lf 16040943823) (lf 3309941)) (node (node (lf 103914654638221) (lf 14965833748) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410416439435) (lf 1044932977064706098) (lf 120410416439435) (lf 120410416439435)) (lf 16980598971) (lf 13422362659)) (node (node (lf 1515685) (lf 6376013892) (lf 1515685) (lf 1515685)) (lf 50033349713947) (lf 3293453) (lf 85768349646864)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 127550328922194) (lf 61026049777679) (lf 61026049777679)) (lf 778319) (lf 3408159)) (node (node (lf 11476787339) (lf 12214730806) (lf 11476787339) (lf 11476787339)) (node (lf 12416639157) (lf 891787500795248648) (lf 12416639157) (lf 12416639157)) (lf 13282160193960349040712) (lf 3162451)) (node (node (lf 12282175639) (lf 1004392885984198664) (lf 12282175639) (lf 12282175639)) (node (lf 47833655336967) (lf 108859436351508) (lf 47833655336967) (lf 47833655336967)) (lf 68727597867061) (lf 107214597963811)) (node (node (lf 1826967) (lf 1004413778584485924) (lf 1826967) (lf 1826967)) (node (lf 1941709) (lf 1062950674914705464) (lf 1941709) (lf 1941709)) (lf 1007727) (lf 16643981347))) (node (node (node (lf 2483134469) (lf 9150503878454858579992) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 828737101985120264) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3162411)) (node (node (lf 918820095354028164) (lf 13825343566) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064487979) (lf 8707691942095406694412) (lf 33539064487979) (lf 33539064487979)) (lf 15906726091) (lf 3408225)) (node (node (lf 10805780617) (lf 1044957718224109576) (lf 10805780617) (lf 10805780617)) (node (lf 40136939708425) (lf 8707691955289546227748) (lf 40136939708425) (lf 40136939708425)) (lf 16712130743) (lf 918817891967852568)) (node (node (lf 417827) (lf 122606687518758) (lf 417827) (lf 417827)) (node (lf 13826097352) (lf 127550328815684) (lf 13826097352) (lf 13826097352)) (lf 8658067569) (lf 107214464090164))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 747672309497905160) (lf 64325255864341) (lf 64325255864341)) (lf 7852597349) (lf 3359035)) (node (node (lf 1224988445433233416) (lf 98963563479092) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1423171021246464028) (lf 828753594659684372) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 130307833233612) (lf 3260781)) (node (node (lf 12550627467) (lf 76972189958156) (lf 12550627467) (lf 12550627467)) (node (lf 58829040082955) (lf 6789203553321033809962) (lf 58829040082955) (lf 58829040082955)) (lf 17249018089) (lf 1335342)) (node (node (lf 10847144907794593103878) (lf 1062972119954849848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430036119) (lf 3318163) (lf 981902379597906006))) (node (node (node (lf 9740205143287027277828) (lf 917550) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 30239992635415) (lf 8707691939896383438856) (lf 30239992635415) (lf 30239992635415)) (lf 7047274567) (lf 3211591)) (node (node (lf 29139004465171) (lf 981902372954128470) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515681) (lf 1062950674377408532) (lf 1515681) (lf 1515681)) (lf 1657395039200723052) (lf 3424633)) (node (node (lf 270351) (lf 122609103093780) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 909824989048946738) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727732084845) (lf 13690830883)) (node (node (lf 1515657) (lf 129749620613188) (lf 1515657) (lf 1515657)) (lf 12765696389844702937114) (lf 3457297) (lf 12482723856))))) (node (node (node (node (node (lf 90117) (lf 917520) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 108858027163718) (lf 58827831894059) (lf 58827831894059)) (lf 1794205) (lf 3293461)) (node (node (lf 1812045835) (lf 109963242962996) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957927) (lf 846751502239760392) (lf 101717107957927) (lf 101717107957927)) (lf 15638257863) (lf 3162443)) (node (node (lf 10182836929063844724740) (lf 14965792788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 581699) (lf 1044938474622779412) (lf 581699) (lf 581699)) (lf 7852679251) (lf 3375485)) (node (node (lf 516119) (lf 14966226964) (lf 516119) (lf 516119)) (node (lf 59928551710733) (lf 846777892800528440) (lf 59928551710733) (lf 59928551710733)) (lf 14020102025499227619436) (lf 13826023502))) (node (node (node (lf 1204363) (lf 10201333784) (lf 1204363) (lf 1204363)) (node (lf 63225878454323) (lf 127551134302303) (lf 63225878454323) (lf 63225878454323)) (lf 193520556818464) (lf 3178789)) (node (node (lf 15944059559947) (lf 112163608428616) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622839) (lf 76970377510924) (lf 16711622839) (lf 16711622839)) (lf 16712016073) (lf 3359063)) (node (node (lf 14429642887) (lf 828737102455177224) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 129750157590548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023543) (lf 1335312)) (node (node (lf 6509830173) (lf 1004396186532397094) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 8560181066288524214332) (lf 61028197556295) (lf 61028197556295)) (lf 2105591) (lf 16913031292))) (node (node (node (lf 9463472261) (lf 1134990677303361560) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834789) (lf 74774575480840) (lf 33538661834789) (lf 33538661834789)) (lf 1925351) (lf 3359023)) (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 8560199054298754662412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9224444023324234301610) (lf 3539297)) (node (node (lf 3959660571) (lf 76972189450252) (lf 3959660571) (lf 3959660571)) (node (lf 13490512009) (lf 1044925280483311652) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 13087506460)) (node (node (lf 1351717) (lf 1004403883919212594) (lf 1351717) (lf 1351717)) (node (lf 63228026216531) (lf 1044943972986585158) (lf 63228026216531) (lf 63228026216531)) (lf 17249050873) (lf 107214598307894))) (node (node (node (lf 13355901063) (lf 9298086840443081441308) (lf 13355901063) (lf 13355901063)) (node (lf 103915996995749) (lf 6789203534629336137736) (lf 103915996995749) (lf 103915996995749)) (lf 7315693605) (lf 3522875)) (node (node (lf 1543675923) (lf 9150503904843137646664) (lf 1543675923) (lf 1543675923)) (node (lf 12685058205) (lf 93463052107796) (lf 12685058205) (lf 12685058205)) (lf 7584211047) (lf 3457393)) (node (node (lf 33537050976269) (lf 122606686879764) (lf 33537050976269) (lf 33537050976269)) (node (lf 99739700883462732043010058) (lf 93466273546282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389615707) (lf 12080144436)) (node (node (lf 12416508069) (lf 1044957721713770556) (lf 12416508069) (lf 12416508069)) (lf 1761433) (lf 3178761) (lf 136352529055840)))) (node (node (node (node (lf 286727) (lf 85772107743256) (lf 286727) (lf 286727)) (node (lf 128655344099490) (lf 1062972120894373958) (lf 128655344099490) (lf 128655344099490)) (lf 2072733) (lf 3375389)) (node (node (lf 5033287691) (lf 12080382004) (lf 5033287691) (lf 5033287691)) (node (lf 1107986675685179542) (lf 891787497708224520) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15503777959) (lf 3293515)) (node (node (lf 1677910023) (lf 122608834625599) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 111055641018388) (lf 1663171) (lf 1663171)) (lf 8255332435) (lf 3383707)) (node (node (lf 1319063) (lf 1004403882979688484) (lf 1319063) (lf 1319063)) (node (lf 1495254455082893324) (lf 1044936275599589432) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 14020102025498824900668) (lf 1335392))) (node (node (node (lf 7158066364012550996100) (lf 810731502253277208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 6789032397843495747592) (lf 102816619602099) (lf 102816619602099)) (lf 843877) (lf 3309861)) (node (node (lf 42333143965709) (lf 136352864600136) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 6936723446222775697420) (lf 16711622837) (lf 16711622837)) (lf 7315742795) (lf 3539287)) (node (node (lf 31337759301641) (lf 122604673859592) (lf 31337759301641) (lf 31337759301641)) (node (lf 8486466157489772093634) (lf 6936777502612443775012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7986896983) (lf 13087014928)) (node (node (lf 10805813401) (lf 91265841004582) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 1044938475428446268) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2056431) (lf 112163272884270))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 738665110243147784) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 3506479)) (node (node (lf 5301739535) (lf 16643981424) (lf 5301739535) (lf 5301739535)) (node (lf 1126003273486450842) (lf 828752495148040212) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 68726792478797) (lf 3309923)) (node (node (lf 6107127819) (lf 747674510333100044) (lf 6107127819) (lf 6107127819)) (node (lf 1646729) (lf 1062939679798427684) (lf 1646729) (lf 1646729)) (lf 66528306077753) (lf 878304192388087836)) (node (node (lf 10773348927598900822020) (lf 101159633674296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470512451469747699730) (lf 1062977063193772136) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3187075) (lf 109957605818403))) (node (node (node (lf 40133315338247) (lf 12482723886) (lf 40133315338247) (lf 40133315338247)) (node (lf 101167217918116) (lf 801715508247674888) (lf 101167217918116) (lf 101167217918116)) (lf 15906709733) (lf 3178821)) (node (node (lf 3422773267) (lf 963882476886474828) (lf 3422773267) (lf 3422773267)) (node (lf 1135011022429913244) (lf 97861098684436) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7449960495) (lf 3178869)) (node (node (lf 10478020867438799912972) (lf 122607894986772) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129206509478091) (lf 846774594265645106) (lf 129206509478091) (lf 129206509478091)) (lf 8255135803) (lf 12483584058)) (node (node (lf 1368201) (lf 111055641018431) (lf 1368201) (lf 1368201)) (lf 2039961) (lf 3326217) (lf 10200743952)))) (node (node (node (node (lf 1106053) (lf 10200924184) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 1044946171204460618) (lf 25841409253391) (lf 25841409253391)) (lf 794719) (lf 3490077)) (node (node (lf 10403029131) (lf 109963377180726) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136281) (lf 1062924286098440200) (lf 66524279136281) (lf 66524279136281)) (lf 66527500755017) (lf 3457359)) (node (node (lf 5838921751) (lf 74773166194696) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 7785185300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16846315699) (lf 3539327)) (node (node (lf 1269903) (lf 891802892548751396) (lf 1269903) (lf 1269903)) (node (lf 13758980237) (lf 8707755016679445807160) (lf 13758980237) (lf 13758980237)) (lf 1056879) (lf 1335408))) (node (node (node (lf 2483101701) (lf 7527109335172172431384) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 630578722407284744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 942187) (lf 3227943)) (node (node (lf 112710479093899) (lf 13691125836) (lf 112710479093899) (lf 112710479093899)) (node (lf 2039993) (lf 828739301813977100) (lf 2039993) (lf 2039993)) (lf 7181262891) (lf 3490139)) (node (node (lf 10330428900450345598996) (lf 74773166702600) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 828752495953510436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130803) (lf 13087473688)) (node (node (lf 303139) (lf 122606687240230) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 111056177938500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153058960071049438) (lf 138551552344110))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 64325524332597) (lf 738665113464373256) (lf 64325524332597) (lf 64325524332597)) (lf 1990819) (lf 3424567)) (node (node (lf 13892706443) (lf 102262098051118) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860085) (lf 1044925280483049492) (lf 68723570860085) (lf 68723570860085)) (lf 13429734148749317144652) (lf 3309929)) (node (node (lf 12550643867) (lf 122604942295052) (lf 12550643867) (lf 12550643867)) (node (lf 58829174317131) (lf 828753595465138214) (lf 58829174317131) (lf 58829174317131)) (lf 13872528070710259417144) (lf 1116982328255512604)) (node (node (lf 1368103) (lf 1004413779926663224) (lf 1368103) (lf 1368103)) (lf 47834326425623) (lf 3260675) (lf 112156629106723))) (node (node (node (lf 40133852274697) (lf 14362001454) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796967) (lf 7453313342881852227592) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3293509)) (node (node (lf 12013756563) (lf 9298276018015710412876) (lf 12013756563) (lf 12013756563)) (node (lf 1548473) (lf 891813885987192852) (lf 1548473) (lf 1548473)) (lf 62129856946281) (lf 3342709)) (node (node (lf 10805813389) (lf 108858027065364) (lf 10805813389) (lf 10805813389)) (node (lf 8634058124478226456770) (lf 97864320057394) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846250203) (lf 13423108168)) (node (node (lf 1351817) (lf 14965948484) (lf 1351817) (lf 1351817)) (lf 67626072694811) (lf 3326221) (lf 376848)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 127558314950738) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827035) (lf 3440927)) (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (node (lf 12416639157) (lf 1044909888126124040) (lf 12416639157) (lf 12416639157)) (lf 13282196222757368004680) (lf 3195219)) (node (node (lf 14429659287) (lf 747672311309844488) (lf 14429659287) (lf 14429659287)) (node (lf 47834057990151) (lf 1044946171204288532) (lf 47834057990151) (lf 47834057990151)) (lf 13724936103172250681444) (lf 112163272884259)) (node (node (lf 999887088542466190) (lf 122606553022500) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1679501) (lf 891816085010546748) (lf 1679501) (lf 1679501)) (lf 974959) (lf 16644333688))) (node (node (node (lf 4630618117) (lf 9298077831044803428376) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 846751500763037704) (lf 33538930286643) (lf 33538930286643)) (lf 1925349) (lf 3195179)) (node (node (lf 112159649513604) (lf 14362083414) (lf 112159649513604) (lf 112159649513604)) (node (lf 67624059232299) (lf 828739305035202572) (lf 67624059232299) (lf 67624059232299)) (lf 15906726059) (lf 3440993)) (node (node (lf 12416393353) (lf 1062924286098661384) (lf 12416393353) (lf 12416393353)) (node (lf 57729259986953) (lf 828752499174735908) (lf 57729259986953) (lf 57729259986953)) (lf 16577880279) (lf 1116982327987077144)) (node (node (lf 1351843) (lf 1004403883382341674) (lf 1351843) (lf 1351843)) (node (lf 13826097352) (lf 129749620506692) (lf 13826097352) (lf 13826097352)) (lf 8658067553) (lf 900827140072210486))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (node (lf 33538661720085) (lf 747672310437429256) (lf 33538661720085) (lf 33538661720085)) (lf 7047258181) (lf 3391803)) (node (node (lf 1224996691971784716) (lf 918834385984782390) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685107381) (lf 846767993437601812) (lf 12685107381) (lf 12685107381)) (lf 138554371817676) (lf 3342701)) (node (node (lf 14698373275) (lf 1044957718492545036) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 801734199945347114) (lf 58829979639883) (lf 58829979639883)) (lf 16712016057) (lf 548910)) (node (node (lf 10847144912192639614982) (lf 122607895478328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 135804116066455) (lf 3326211) (lf 117660831187030))) (node (node (node (lf 10268778631) (lf 16643981358) (lf 10268778631) (lf 10268778631)) (node (lf 65424633258023) (lf 828737106011947016) (lf 65424633258023) (lf 65424633258023)) (lf 7047274535) (lf 3227975)) (node (node (lf 15944596496389) (lf 117655261151318) (lf 15944596496389) (lf 15944596496389)) (node (lf 2105529) (lf 101162854842388) (lf 2105529) (lf 2105529)) (lf 1657395039200723048) (lf 3449251)) (node (node (lf 221207) (lf 6376013844) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 1044932977870307378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727732019261) (lf 13691543628)) (node (node (lf 1908921) (lf 129757338239044) (lf 1908921) (lf 1908921)) (lf 14698504347) (lf 3490065) (lf 13422362640))))) (node (node (node (node (node (lf 286725) (lf 16643981328) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 122608834723910) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 16980336797) (lf 3326229)) (node (node (lf 2885787659) (lf 112162266251316) (lf 2885787659) (lf 2885787659)) (node (lf 828762948696850582) (lf 8560136001704948105224) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638257831) (lf 3195211)) (node (node (lf 10182836931262867980292) (lf 122606552866852) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 614467) (lf 1062952873400696852) (lf 614467) (lf 614467)) (lf 7852679219) (lf 3391869)) (node (node (lf 778263) (lf 1004393987374891044) (lf 778263) (lf 778263)) (node (lf 59928551661581) (lf 891813885987291192) (lf 59928551661581) (lf 59928551661581)) (lf 114852675792889672658419772) (lf 14362894422))) (node (node (node (lf 1335435) (lf 10201464856) (lf 1335435) (lf 1335435)) (node (lf 63225878437907) (lf 127558315049064) (lf 63225878437907) (lf 63225878437907)) (lf 1585337444088922144) (lf 3195173)) (node (node (lf 42333143932939) (lf 113263120072776) (lf 42333143932939) (lf 42333143932939)) (node (lf 16711622839) (lf 1044912086343385100) (lf 16711622839) (lf 16711622839)) (lf 1117020816129425608) (lf 3408215)) (node (node (lf 14429905047) (lf 1004403881100640264) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 6936723459416915230756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121147507) (lf 1597456)) (node (node (lf 2214797329) (lf 1004400584578973734) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 8560199080687033729084) (lf 43435743043599) (lf 43435743043599)) (lf 2105583) (lf 107214463729710))) (node (node (node (lf 11074084997) (lf 1116976278525575192) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834773) (lf 6125057697579801018376) (lf 33538661834773) (lf 33538661834773)) (lf 1990887) (lf 3408175)) (node (node (lf 1140973579) (lf 917600) (lf 1140973579) (lf 1140973579)) (node (lf 103916399648939) (lf 1044912086343893004) (lf 103916399648939) (lf 103916399648939)) (lf 1941613) (lf 3162467)) (node (node (lf 6107144219) (lf 122604941901836) (lf 6107144219) (lf 6107144219)) (node (lf 15638012103) (lf 1062939679261229092) (lf 15638012103) (lf 15638012103)) (lf 66528440393833) (lf 107212853067804)) (node (node (lf 1315079680977813508) (lf 1044957721042681906) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 50033618214931) (lf 1044946171204354122) (lf 50033618214931) (lf 50033618214931)) (lf 2105597) (lf 1135014320695902262))) (node (node (node (lf 13356032135) (lf 1134992876326617116) (lf 13356032135) (lf 13356032135)) (node (lf 846777897163571364) (lf 801715505026449416) (lf 846777897163571364) (lf 846777897163571364)) (lf 7852564549) (lf 3309885)) (node (node (lf 1812111379) (lf 963880277863219272) (lf 1812111379) (lf 1812111379)) (node (lf 16980091061) (lf 93466273333268) (lf 16980091061) (lf 16980091061)) (lf 7584211023) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 122606955347988) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 6936804531906789441586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615675) (lf 13087703092)) (node (node (lf 11208532105) (lf 122608163913788) (lf 11208532105) (lf 11208532105)) (lf 14430052505) (lf 3211529) (lf 136352529055856)))) (node (node (node (node (lf 155659) (lf 702645107840745496) (lf 155659) (lf 155659)) (node (lf 128654337392778) (lf 108859436556358) (lf 128654337392778) (lf 128654337392778)) (lf 16980222109) (lf 3391773)) (node (node (lf 2885902347) (lf 12080513076) (lf 2885902347) (lf 2885902347)) (node (lf 1515577) (lf 909801896486141960) (lf 1515577) (lf 1515577)) (lf 9076870068535266164902) (lf 3342667)) (node (node (lf 3691192343) (lf 127558314950719) (lf 3691192343) (lf 3691192343)) (node (lf 11953940561512800755778) (lf 5503483924) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 8255332403) (lf 3441023)) (node (node (lf 1319055) (lf 1004406082002976804) (lf 1319055) (lf 1319055)) (node (lf 1495254455082844172) (lf 1062950674377506872) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 16980484285) (lf 786499))) (node (node (node (lf 1089541) (lf 810731503327019032) (lf 1089541) (lf 1089541)) (node (lf 100617462112403) (lf 6936606350433440595976) (lf 100617462112403) (lf 100617462112403)) (lf 942183) (lf 3326245)) (node (node (lf 81000833945388945089052676) (lf 138551887888456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622745) (lf 6789203536828359393292) (lf 12416622745) (lf 12416622745)) (lf 7315742763) (lf 3359067)) (node (node (lf 18143619751945) (lf 1004411577682149384) (lf 18143619751945) (lf 18143619751945)) (node (lf 7896134315035445444742) (lf 801730898189238308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7986896951) (lf 10200834072)) (node (node (lf 1319069) (lf 122606687125542) (lf 1319069) (lf 1319069)) (node (lf 13893198023) (lf 108857154650180) (lf 13893198023) (lf 13893198023)) (lf 2056415) (lf 13087014958))) (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 7305649318299359805448) (lf 64324987412501) (lf 64324987412501)) (lf 1925315) (lf 3162419)) (node (node (lf 5301723147) (lf 16912449648) (lf 5301723147) (lf 5301723147)) (node (lf 1126003273486385306) (lf 846766893925957652) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 68727060930661) (lf 3342691)) (node (node (lf 6107389979) (lf 1004393985764278284) (lf 6107389979) (lf 6107389979)) (node (lf 15638012041) (lf 6789203551122010554406) (lf 15638012041) (lf 15638012041)) (lf 13872528070710259515496) (lf 918820090991108124)) (node (node (lf 10773348927598900822020) (lf 101161445654584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12470512453668770955282) (lf 3195139) (lf 1117002666804314147))) (node (node (node (lf 40133852209159) (lf 13422362670) (lf 40133852209159) (lf 40133852209159)) (node (lf 103366241173668) (lf 6936804508817045258248) (lf 103366241173668) (lf 103366241173668)) (lf 15638241445) (lf 3195205)) (node (node (lf 5570256915) (lf 9150548943038434689100) (lf 5570256915) (lf 5570256915)) (node (lf 516155) (lf 97864319909908) (lf 516155) (lf 516155)) (lf 7449927727) (lf 3195253)) (node (node (lf 103914386186381) (lf 122608163454996) (lf 103914386186381) (lf 103914386186381)) (node (lf 113813212455051) (lf 891810587452407858) (lf 113813212455051) (lf 113813212455051)) (lf 16980599027) (lf 12482797626)) (node (node (lf 1908903) (lf 111057050353732) (lf 1908903) (lf 1908903)) (lf 136353804779672) (lf 3178765) (lf 83569326358544)))) (node (node (node (node (lf 1138821) (lf 98966247473176) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 1044957722653294666) (lf 61026049810471) (lf 61026049810471)) (lf 778331) (lf 3522845)) (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (node (lf 66524279119897) (lf 74774575874056) (lf 66524279119897) (lf 66524279119897)) (lf 66528037642341) (lf 3490127)) (node (node (lf 10268893331) (lf 122604673466376) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 108857154650132) (lf 1630279) (lf 1630279)) (lf 68727597867123) (lf 107212852977692)) (node (node (lf 1826971) (lf 1004411579561197604) (lf 1826971) (lf 1826971)) (node (lf 15906480331) (lf 8707773031077955321912) (lf 15906480331) (lf 15906480331)) (lf 1056863) (lf 917571))) (node (node (node (lf 4630585349) (lf 8043699234030272217112) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 738665108095533064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 876579) (lf 3309863)) (node (node (lf 112710479093893) (lf 136353133035596) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622809) (lf 7453313345080875483148) (lf 16711622809) (lf 16711622809)) (lf 16040960235) (lf 3318163)) (node (node (lf 10330428900450345598984) (lf 122604673974280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1646665) (lf 7305739405685070168100) (lf 1646665) (lf 1646665)) (lf 16712130791) (lf 837753097467224088)) (node (node (lf 319523) (lf 1044957720237375526) (lf 319523) (lf 319523)) (node (lf 13893214409) (lf 1044946171204288580) (lf 13893214409) (lf 13893214409)) (lf 2105473) (lf 878301994975412276))) (node (node (node (lf 4764852231) (lf 10469769244) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 6789149491433807593480) (lf 31339638464533) (lf 31339638464533)) (lf 8929278100447367282850) (lf 3522871)) (node (node (lf 9346855575561) (lf 819754095744565300) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860061) (lf 1062939679260966932) (lf 68723570860061) (lf 68723570860061)) (lf 13429788191944845590604) (lf 3178861)) (node (node (lf 14698127515) (lf 891789698409218060) (lf 14698127515) (lf 14698127515)) (node (lf 58829979623499) (lf 8560136018197622521894) (lf 58829979623499) (lf 58829979623499)) (lf 13872528070710125199416) (lf 1134992876326117404)) (node (node (lf 56628540203047) (lf 122607895199800) (lf 56628540203047) (lf 56628540203047)) (lf 12618104422856248672278) (lf 3285391) (lf 1117004865827602467))) (node (node (node (lf 9740205138888510980100) (lf 14630469678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 828737103730245640) (lf 31339772698647) (lf 31339772698647)) (lf 7449944167) (lf 3342661)) (node (node (lf 15944596496403) (lf 981897974907617358) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548449) (lf 909828284765110292) (lf 1548449) (lf 1548449)) (lf 70926084186217) (lf 3252619)) (node (node (lf 12684861581) (lf 122608834625556) (lf 12684861581) (lf 12684861581)) (node (lf 8043708269824413548682) (lf 8560181060790966075442) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846119099) (lf 13422362691)) (node (node (lf 1908901) (lf 127550328922180) (lf 1908901) (lf 1908901)) (lf 12765696389844703002698) (lf 3375377) (lf 12080021520)))) (node (node (node (node (lf 1138823) (lf 112160387203096) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 129749620613202) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1827031) (lf 3473695)) (node (node (lf 13624369291) (lf 12483035194) (lf 13624369291) (lf 13624369291)) (node (lf 101717107974297) (lf 738667307118788620) (lf 101717107974297) (lf 101717107974297)) (lf 13282196226605860028488) (lf 3227987)) (node (node (lf 12282159251) (lf 1004393985495842824) (lf 12282159251) (lf 12282159251)) (node (lf 56630687883271) (lf 111058459639828) (lf 56630687883271) (lf 56630687883271)) (lf 13724918087124272316468) (lf 117660831105059)) (node (node (lf 1318945) (lf 1044957720103157796) (lf 1318945) (lf 1318945)) (node (lf 15906480269) (lf 1044938474622844988) (lf 15906480269) (lf 15906480269)) (lf 974943) (lf 16643981379))) (node (node (node (lf 2483200005) (lf 9298086838244058185752) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 74771354255368) (lf 31339638579237) (lf 31339638579237)) (lf 1990885) (lf 3244331)) (node (node (lf 112160656171146) (lf 14362214486) (lf 112160656171146) (lf 112160656171146)) (node (lf 32439015923739) (lf 8560136003903971360780) (lf 32439015923739) (lf 32439015923739)) (lf 16040943787) (lf 3473761)) (node (node (lf 828750302635278472) (lf 1062972116733624328) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729259970569) (lf 846766894463025188) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975) (lf 10469269532)) (node (node (lf 1368227) (lf 93464864260138) (lf 1368227) (lf 1368227)) (node (lf 1687756) (lf 1062977062656868420) (lf 1687756) (lf 1687756)) (lf 8658034801) (lf 918841538581725238))) (node (node (node (lf 10134560903) (lf 810733701276532764) (lf 10134560903) (lf 10134560903)) (node (lf 64325524299813) (lf 747672312719130632) (lf 64325524299813) (lf 64325524299813)) (lf 7047258149) (lf 3440955)) (node (node (lf 1224996691971784712) (lf 963870382258569270) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12685107357) (lf 91264028819476) (lf 12685107357) (lf 12685107357)) (lf 1135037413930598604) (lf 3285391)) (node (node (lf 1286173) (lf 1062926485121916940) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 828755794488393770) (lf 50033081278475) (lf 50033081278475)) (lf 1153058410315186360) (lf 1597486)) (node (node (lf 12282290311) (lf 103360468910140) (lf 12282290311) (lf 12282290311)) (lf 1108007568553853078) (lf 3350935) (lf 119853210615843))) (node (node (node (lf 10268778629) (lf 16912449582) (lf 10268778629) (lf 10268778629)) (node (lf 65424633159703) (lf 846751501300236296) (lf 65424633159703) (lf 65424633159703)) (lf 7449927751) (lf 3260743)) (node (node (lf 29139004497941) (lf 1135024762163822678) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750106329248) (lf 103358656905236) (lf 140750106329248) (lf 140750106329248)) (lf 1657395039200706664) (lf 3506553)) (node (node (lf 221199) (lf 14965948436) (lf 221199) (lf 221199)) (node (lf 1679437) (lf 1062947376379822130) (lf 1679437) (lf 1679437)) (lf 70926889558125) (lf 13690830915)) (node (node (lf 1908873) (lf 7785406532) (lf 1908873) (lf 1908873)) (lf 1126021967331803290) (lf 3522833) (lf 13690830864))))) (node (node (node (node (node (lf 548869) (lf 16912449552) (lf 548869) (lf 548869)) (node (lf 10994736881380117200906) (lf 1044957722384859206) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2072781) (lf 3424537)) (node (node (lf 5033271307) (lf 117659824472116) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675685277862) (lf 8707709954294892953608) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16577781959) (lf 3244363)) (node (node (lf 1237015) (lf 122606687084582) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 103361878130708) (lf 680003) (lf 680003)) (lf 7986896979) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 1004396186398179364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254455082893380) (lf 909828284765208632) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 14020102025499227619388) (lf 14631329882))) (node (node (node (lf 1597579) (lf 136349643374616) (lf 1597579) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 129750157590623) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1585337444088922144) (lf 3227941)) (node (node (lf 15944059559941) (lf 13422559304) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515701) (lf 76973598736396) (lf 1515701) (lf 1515701)) (lf 1925227) (lf 3424599)) (node (node (lf 1253401) (lf 1004406080123928584) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768159698950) (lf 6789167521225479897124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147479) (lf 107214463729680)) (node (node (lf 6509830169) (lf 1004403883113906214) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556239) (lf 1044938474622959676) (lf 61028197556239) (lf 61028197556239)) (lf 2105567) (lf 107214597963822))) (node (node (node (lf 11074117765) (lf 9298275989428408090648) (lf 11074117765) (lf 11074117765)) (node (lf 64325524299827) (lf 6789140484234552836104) (lf 64325524299827) (lf 64325524299827)) (lf 1892547) (lf 3440943)) (node (node (lf 1140973575) (lf 16643981408) (lf 1140973575) (lf 1140973575)) (node (lf 846779546229620890) (lf 1044912087149379596) (lf 846779546229620890) (lf 846779546229620890)) (lf 68727060930667) (lf 3228003)) (node (node (lf 3959644179) (lf 738667311078342668) (lf 3959644179) (lf 3959644179)) (node (lf 13490512009) (lf 90167738662948) (lf 13490512009) (lf 13490512009)) (lf 66528440295481) (lf 878300893853155356)) (node (node (lf 1315106070263537698) (lf 122607492825138) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 63227757748243) (lf 8707908148962381332554) (lf 63227757748243) (lf 63227757748243)) (lf 2105593) (lf 918844280247222307))) (node (node (node (lf 1122313) (lf 12080021550) (lf 1122313) (lf 1122313)) (node (lf 846777897163571364) (lf 7305712368694143107080) (lf 846777897163571364) (lf 846777897163571364)) (lf 7852564517) (lf 3350935)) (node (node (lf 3422724115) (lf 927853679867445324) (lf 3422724115) (lf 3422724115)) (node (lf 16980091037) (lf 828760191729549332) (lf 16980091037) (lf 16980091037)) (lf 7584210991) (lf 3506545)) (node (node (lf 10478020867438799962132) (lf 122607492284436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99740291233316286277107722) (lf 828760192534904882) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8255332443) (lf 12215148598)) (node (node (lf 15637733541) (lf 108858027065412) (lf 15637733541) (lf 15637733541)) (lf 2040009) (lf 3227913) (lf 138551552344176)))) (node (node (node (node (lf 286739) (lf 7526974227183351070744) (lf 286739) (lf 286739)) (node (lf 1053944578863022218) (lf 122608835002438) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 138553096503452) (lf 3440925)) (node (node (lf 5033517067) (lf 136351522422836) (lf 5033517067) (lf 5033517067)) (node (lf 31339772813337) (lf 74772294172680) (lf 31339772813337) (lf 31339772813337)) (lf 1908841) (lf 3391821)) (node (node (lf 5838675991) (lf 630578720997998600) (lf 5838675991) (lf 5838675991)) (node (lf 97926681079912863791333380) (lf 127550328700948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7718199347) (lf 3473791)) (node (node (lf 1826977) (lf 90166329376804) (lf 1826977) (lf 1826977)) (node (lf 1679563) (lf 101162854940728) (lf 1679563) (lf 1679563)) (lf 1153060609606910140) (lf 1597536))) (node (node (node (lf 872488965) (lf 819738701508034584) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 630578719186059272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 843843) (lf 3162407)) (node (node (lf 9887797105876965343236) (lf 113263388508236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711622837) (lf 6936777489418304241676) (lf 16711622837) (lf 16711622837)) (lf 7449960523) (lf 3391835)) (node (node (lf 31337759285257) (lf 909801897895477256) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486430125394151096454) (lf 801730901410463780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986798647) (lf 10939990040)) (node (node (lf 1319065) (lf 1004411579695415334) (lf 1319065) (lf 1319065)) (node (lf 13893197967) (lf 1044943972181000260) (lf 13893197967) (lf 13893197967)) (lf 2023663) (lf 7516569635))) (node (node (node (lf 1543577607) (lf 102265050841116) (lf 1543577607) (lf 1543577607)) (node (lf 33538930286629) (lf 738665111182671880) (lf 33538930286629) (lf 33538930286629)) (lf 1925283) (lf 3277107)) (node (node (lf 5301723143) (lf 138555109113976) (lf 5301723143) (lf 5301723143)) (node (lf 1548349) (lf 90164517175316) (lf 1548349) (lf 1548349)) (lf 68727060930637) (lf 3178857)) (node (node (lf 10537361555) (lf 1004403881369075724) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 6936777503711955402790) (lf 1663051) (lf 1663051)) (lf 13872528070710259515448) (lf 963877533110681628)) (node (node (lf 12148056197) (lf 122607895085112) (lf 12148056197) (lf 12148056197)) (lf 1761367) (lf 3219847) (lf 927853678659469347))) (node (node (node (lf 13745036271621) (lf 13690830894) (lf 13745036271621) (lf 13745036271621)) (node (lf 103366442524836) (lf 828737102790721544) (lf 103366442524836) (lf 103366442524836)) (lf 15906676901) (lf 3227973)) (node (node (lf 5570453523) (lf 1117004865827766348) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 846777889042399252) (lf 516151) (lf 516151)) (lf 7449731119) (lf 3277173)) (node (node (lf 10537361549) (lf 6375899156) (lf 10537361549) (lf 10537361549)) (node (lf 129207314800843) (lf 909824986230325298) (lf 129207314800843) (lf 129207314800843)) (lf 16980599019) (lf 13087752250)) (node (node (lf 12416508041) (lf 122609103093828) (lf 12416508041) (lf 12416508041)) (lf 67626072694859) (lf 3244301) (lf 10469212176)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 111058459811914) (lf 61026049810447) (lf 61026049810447)) (lf 778327) (lf 3359007)) (node (node (lf 13624254603) (lf 12214599734) (lf 13624254603) (lf 13624254603)) (node (lf 1405189058262892568) (lf 891787498513547272) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 66528037642313) (lf 3539279)) (node (node (lf 10268893319) (lf 738665112055087112) (lf 10268893319) (lf 10268893319)) (node (lf 47834058006599) (lf 1044943972181000212) (lf 47834058006599) (lf 47834058006599)) (lf 68727597867109) (lf 1335363)) (node (node (lf 1237135) (lf 909817291058266148) (lf 1237135) (lf 1237135)) (node (lf 13758980237) (lf 8707908139066776682552) (lf 13758980237) (lf 13758980237)) (lf 1007735) (lf 1597552))) (node (node (node (lf 1409392645) (lf 918817893310365720) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 747672307484491784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106994141370981130044981282) (lf 3326247)) (node (node (lf 85771370446980) (lf 13825212494) (lf 85771370446980) (lf 85771370446980)) (node (lf 1531963) (lf 8560117989505461846028) (lf 1531963) (lf 1531963)) (lf 16846266603) (lf 3375457)) (node (node (lf 10268893321) (lf 1044909887320743944) (lf 10268893321) (lf 10268893321)) (node (lf 57729259987013) (lf 8560118002699601379364) (lf 57729259987013) (lf 57729259987013)) (lf 16712130775) (lf 837753098071392280)) (node (node (lf 352291) (lf 1062972118746890278) (lf 352291) (lf 352291)) (node (lf 13826097352) (lf 111058459639876) (lf 13826097352) (lf 13826097352)) (lf 8658067577) (lf 981891933230809140))) (node (node (node (lf 4764917767) (lf 10469900316) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 6936723444023752441864) (lf 64325255864357) (lf 64325255864357)) (lf 7315726437) (lf 3211577)) (node (node (lf 18143082815497) (lf 918833286473154612) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723570810909) (lf 90167738400788) (lf 68723570810909) (lf 68723570810909)) (lf 138554371817700) (lf 3244397)) (node (node (lf 12550627475) (lf 909804096918732812) (lf 12550627475) (lf 12550627475)) (node (lf 50032947060747) (lf 909818389160558630) (lf 50032947060747) (lf 50032947060747)) (lf 16712130793) (lf 376867)) (node (node (lf 56628540137479) (lf 1044957721445335096) (lf 56628540137479) (lf 56628540137479)) (lf 12618104422856248573974) (lf 3293443) (lf 1135019264605519907))) (node (node (node (lf 9740205143286557491204) (lf 786478) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424767508519) (lf 8560117987306438590472) (lf 65424767508519) (lf 65424767508519)) (lf 7986815079) (lf 3162439)) (node (node (lf 29138736029715) (lf 9298276019115222040654) (lf 29138736029715) (lf 29138736029715)) (node (lf 2105533) (lf 1044936275599491092) (lf 2105533) (lf 2105533)) (lf 1657386792662171752) (lf 3375481)) (node (node (lf 846764701413228684) (lf 111057050353684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634004080183119200394) (lf 891810590539431986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072701) (lf 13423370312)) (node (node (lf 12416491657) (lf 127558314950724) (lf 12416491657) (lf 12416491657)) (lf 12765696389844703002650) (lf 3440913) (lf 12214255632)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1062977062656868447) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3490079)) (node (node (lf 13624500363) (lf 12483166266) (lf 13624500363) (lf 13624500363)) (node (lf 1515703) (lf 828739301008375820) (lf 1515703) (lf 1515703)) (lf 16712016103) (lf 3277139)) (node (node (lf 14429642899) (lf 801715506838388744) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 1062977062656868372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13724936101522781798452) (lf 119859854393379)) (node (node (lf 2214830105) (lf 90167738884132) (lf 2214830105) (lf 2214830105)) (node (lf 15906480269) (lf 1062952873400762428) (lf 15906480269) (lf 15906480269)) (lf 115457138689183988937637950) (lf 16644595832))) (node (node (node (lf 4630683653) (lf 9298140881439586730008) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 891787497707831304) (lf 31339638579221) (lf 31339638579221)) (lf 1876163) (lf 3309867)) (node (node (lf 918820095354028164) (lf 14630518874) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 67623924949035) (lf 1044912086343778316) (lf 67623924949035) (lf 67623924949035)) (lf 16846250155) (lf 3490145)) (node (node (lf 1269787) (lf 74774576095240) (lf 1269787) (lf 1269787)) (node (lf 1646791) (lf 8560136017098110894116) (lf 1646791) (lf 1646791)) (lf 16577650871) (lf 10940022812)) (node (node (lf 1400995) (lf 1044957720505810986) (lf 1400995) (lf 1400995)) (node (lf 1687752) (lf 127551134302276) (lf 1687752) (lf 1687752)) (lf 8658034785) (lf 963877534855512118))) (node (node (node (lf 13355786375) (lf 918820092333621276) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299797) (lf 6789167505832317108232) (lf 64325524299797) (lf 64325524299797)) (lf 7852630117) (lf 3473723)) (node (node (lf 1224996691971768328) (lf 1116992771199991862) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16980091067) (lf 91267250044948) (lf 16980091067) (lf 16980091067)) (lf 138554371768524) (lf 3375473)) (node (node (lf 15944730714125) (lf 76973599350796) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979607051) (lf 828755797709619242) (lf 58829979607051) (lf 58829979607051)) (lf 2056315) (lf 12080021539)) (node (node (lf 1035927981061849222) (lf 891816086688284732) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1761481) (lf 3482023) (lf 1135026965952036954))) (node (node (node (lf 900803497552822404) (lf 100067638165556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123407855638) (lf 7305757404690416893960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986798631) (lf 3293511)) (node (node (lf 29139004465157) (lf 9298276025712291807322) (lf 29139004465157) (lf 29139004465157)) (node (lf 1597507) (lf 891816085010481172) (lf 1597507) (lf 1597507)) (lf 1990771) (lf 3187075)) (node (node (lf 516123) (lf 127558314950676) (lf 516123) (lf 516123)) (node (lf 59928551710789) (lf 846777889579302968) (lf 59928551710789) (lf 59928551710789)) (lf 70926889492541) (lf 13825761358)) (node (node (lf 1044936279761125512) (lf 14966227012) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1794253) (lf 3178773) (lf 14362001424))))))
set_option maxRecDepth 524288 in
private def p19535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe38387048d5f1c1c357468f8e0e1a3a32dc7070cb51b1638586c48bb71c2c2ed46ad8e161ab2351c70b0d451a4638586908cb31c2c32c46518e16194236ec6dd0ddd1a1e37a86868bdf1bd42f746578e02195a310c6ff0c41172637f85c88d331bfc34c459f8e1e167a366c7130b3d1b2e388859e8d931c342cf46c58e12167a21bc6c9086d188636284368c3f1b3421b461d8d9610da0c3c61f030d186e30e81868c2f18840c3460d8c36061a2edc617030d00462ed80108baf175c00845d38ba600422e8c5d1002117362e680108b93172400844278346104c21386b90e0e18340a181670e0a15942c386b70e16196412682c097fb06cc22f8bfc85830bb416042c385da0b0a1fbc41507ed0f5620b83d487af105c1eb43ab88320eaa1b1c30506c50d9e182836686c30c141b043cd860e0f32210c4130841108e2098422988f06fc6234beb85522faa62dc1a9184d19ce259867298370c2c60d4bdd86022f72601c463180530461768c10981f0c0c60743b3883e0eca104c1bf041108360df820c841706fc105437b86160dea1bac30b06e90dce185837283bf06f40ef422f838208ba119c1c104650cc6184833087bb10741ee4237838208da118c1c1046108d60e08234842306fc108432f86120cba195c30906550cb6184832c86ef0c2c1bb437986160de21fec41b07f90cce1848332841f06fc1074c598266315e35d86078df6181a30cc619030d315601f831098a704142fc831098a303a452b46538df6194a627cc490a39313628e8c4b8622312631e86f0988f026410644898c061bc2242c489090a1572199c06509160cca188c301062131160a181668c2b068c36181670cd21852164c571059110a62098428988704641424c418d761be637d86f894af0c0401f81030bf20c4251bc189032204f2320c4ad010a10dc10286cd0cce1902514ca57146e058c5144c3f831e066409e42278372089a61ec1ab027930ee2b882ca9873171417e45e98d6a17a25f5c1af05ca0bf2321cbeb0c8530de064821c88ff11fc284827b086e076c2ee86cc986b15c4166420f8982027c107440d881a0f02619c5b70a32161a618c45b093530be0db8085040d30b619e845b062130ae2dc85868d8f00ec1894673836e023c10341d183760742189c4610625172e1c28461095a0c040db80850076172a31ec6b50ce51816074803d04c22b7431d81028c071ad430141d1808e07422fcc6750abf199c302452d8352170420984e705e2032415b86b70d7a1c2c37286170c861c242fc86e31852087406d80dd09f213ec100847b00a2021401784ad08ae081c31f863d0d6a1bd42eb86c70c66004421b81db022214b40c3859f027e157c1664c2989ce0bc4064821a984f104c2e08426984b2f943114c238612107c20e83328c9b1bfc3264c219842119c2318bc098432d1422f8b4684ff0bbc13f4c1f8bca19b260ec035061d306e04b837498331c2c32141658826109c0b2856f8d7215b6383860c818315bc2b68454817b02f400a80c0982f05141fc4c1589ce13ea609c4b909b11afe36086be982315ac0a682c0980b10dc60284d4839711740e54c0f890201641924c0d80ea1b4631285e58e0217922e7c66b0621001e33685cf0da2001a605c175017d302636b8626980f19dc335430d86020c32602c6d50dfe1b12601c1b300720732600c4ab09a52ffe0ae810497fb09740e64bfb86020c4a5fcc4ad09a52fde1878bf589aa2fce33786d78dea1b5a0b8c171016d2fc612e8bed8b02147a2ecc6730bb218e6315823c8bab1754377851e8b97081c31c85cb0cd60c4a5f1c441087a098c16282348d071a0c37f866a839300ec0db846903912f76232803f06252b8e074810495bb119c13081cc8ddb068c212c187084a185c38586b68da70c1c28180e907991a16082863b8c52180636e86008c13182436086fc8c6f0bbc08685290502154c328870b0ded156604a80b68aaf0d2425285570ab216ca016c4590bca17a42e785d90dda1b4c28e8007885a126a000c00117ba00b400342e98816136a016c035006200b41ce8b10805b00b401a80c1037600c4588846f03a2136c0f882e90b8a18c60d682fc800303240658bdd0002001e01a803300622b3a000cbed006a00c400380030c6e0df41c98b0b09560d9434285cf0c62000456e4637806a00c401680bb012a2b8c31b8adc853b046414e813c8c6f000431885cf0c762f8a2eec5dd0c6d2fbe31a867f8d6a19fa5f6c035006207d45874beb8e161b7a5f4c6ff0d0519de2e5867680030014000847b03b12f9e33b86ff0d9d2f9637f863897c7001400184ad04092b760f08adc8d3f175434f4be188f20c8a5efc5cf0da1193e2ea864e8cf3173c33c4bdd806a00bc0188aa297b713545ecc6830dfe1b525ebc5b909f52f5638086308d171764345462f8dfe18ba5e9c6f50c792f460dd81d0979f037c26fc6bd02471b942fc411f823e048c01544db89be10ec26d411d824204740154bcd822e045401545e1819203722efc4e70b82105406481a9084e1adc35e85e10bbe1ab42fc86e307f2036c1c184f8972b2f345ca8385170d2f361c18381171908f60d981c8847708ec5e68bd1168208f45b5423b979e094c11d824f165d2f46120825716552f365e68bcf979e091c12e8b28979f2cec1218b68979b2cc45b2824b1705) (ReplayFast.packedGroup 6 0x2fea6b1c39b1a9d1b6636e86d89ac317242ff4d5f875a0eea6aec22f0462005c21e8bd09ab704bc19e8a569ab3005c01180ba9a0f010c03f801d01752ff600b80230171134e5fd8bf309a51bee37d8d0717f9355e31e8bfa9aab05d405e4bed8a062fb2387c4cf0e1d354e2a5851c9aa3005c00f807e9a9f0d2c1e04c099812134a6a6c33b1a6d352e04383649a93118c019823c9a8f11e424c4d458c7e17c468c4d438a8614726a0c0350622307c03a4d3f8cfe187269ec6b30cee19ac188467d8baa19f269dc0350cea19b42f58bdf00ee0a4c61846a98ca61832349c6930d5134e621c844309b1182630481329a6f014c03b4d35807a04bc67944cb89961882264c4c90c4134ce029812f00ed34be697861e9a630104657823c993700d419d862b0c7a1b041c2837f193534be316823c993711e419d80530c4618ac31286770bd22f7c359807700ea12640d280cb09e6326a696c4ad0c4134ae25983649943117465081ca9a5300cc0e546d18da208f2693c3a1077534962eb862a8c7700f412a812f0c75348e00e80b8991f323c5fd4d21810e18ac2f880b09a3f32bc0e6431f88f20c7a68ec08f09660d9a68dc46f03a1346604280b09a2f12b4617463b820618ec0e54d15867611e402983249a2700f4688c1030c760732687c33708f230c232ac0410ca9343624183309a171b7428e4d09839a1474683c6dd0c513416282851c9a07139c27c4d0185da15943624cff8082176418645118a26144267ec5650b11071601e81c499f7149c2a644ef81a213ba67cc69f086d33de65a8582998b06a40658cc50851164e06586a90d461a4c35b83ab0b26329a67ac03308ce095c679c0770da20732678c5bf034e33be099860719db1aec2144c618b763182675c14319d315941604ce7821e149c1ea4ce5873a136a671c21f04d9195623483108b17305c2c5422d8caa1b0a08ec11d005608b41444ce189ca13e2140c293021a14a41404cdf824a0f7266ec1a70269336e293854e912b04340878894829f053c0bb4cd9899e233a648c5bf034e324266bc153059933560d682a71871146e624851a8a63044c2984c79897608322b5c56b18f1311e0c98c47059932b60d085b9015632b2654c6c5195133460558cd099a7032c668c1a10e0e137e26f80da999f32ac06d4ccd8352322c06e44258826043c2124ccb80a2076a664c0fd033e059a663c1a30e0d184e3098166998b0ea4661c6930d7931862148c170b0d30762dd8c1c8a6314c413f465b98c20372308c0dd0c22059a309c6130cc1191632d86449983139c0e986e4997f051c1604cbd815e32ee2f986749973081c0288c7f8bae18fa07cc0f918fd32de5ef866c996b305c2144487890e0cc2659c6a70d75326e64d83a899631abc35c4caf991a0c42656c4cf1939193e35186b70851174e0858109044e193c2e94c978286325a0a8c14f02a200aa64bc2d5192d32ae091861a99531b7c27c4ca7835210a22efc14d0ad6177a36dc5f30db514ee29d85b2994b0d44277c4ef0751144628885b2994713bc10d4ca189362f7c3124c9f8b92188c0e64c9d8192139c3874c9b98c2036a276c2d509d9326606480db02461af462d4c978aca0b0a64ac6950d95324e03980dc98cb319427c4c918852315c09a45f78c0e17da647c1cd191b18b433a405d80e60172645c4df085132266148c190be9321e0cb813c990b15ac1a883f8990704741454c818aea0ff263fc14102cd31f6033813c98f70c5c297c53102260f5a276c56502860bb42dd81a308261adc35c86590ada1bbc16182c102ce05a42c485870e020214256850501ce02ac26986d517ca19343108205044e14bc27686c498df139463746198ada186263cc14d07f131de08781348917122c1984c758ac60fe2639c46309fb300c60484d489ef13f42c984f698e3068c2144c6f81960ea2636c12301b931ae63284fa98d3025c05f4c6782d215bc2144c658852318e35f86e68dd31ba406e4c618d2217d262fc55f0c3d1846091861098bb1a7c3384c378ac60fda616c39b017930762148589182f1bbc35c4bf798b62fc626f80dc97c318f430e4bcf8bb61ada02ecbcf0851016e02d805d03352b762eb861c8e272f3c62d4711830e1b2a387c0db09f21ba62fe86e88e1b1194626470b8ac61ad2384c0cb01b91c1e2dd84288e0b198c36147018b0e117c2c445cf88ca173a320c1b70c811bb620986ec8dff0c045fb447f836a11fa0b2c1a302c918de14986368df7119c5f846c7870a1b1a37ac03518591b961788c368c0b06cc302431386020c4a360c30118391ad620a8c168d670c0c5f04669807a2b720e5c1b3039505c60218170838b06cc0e2421b85e2086a103c1b7040d08160db820486d30c141b4431f86060c7a192c30306490a06177828083b706d40ed41d9836a076210ec2f104390d961828364838f06cc0e341cd83660732114c1b904510c3e180830e87970c1c1e5432186060c82191c30306450c9e181832687930c1c1e443f9882a0fe21d4c41907510fd620a83f48c2f19a430b46638cd2198a32ac6690ca917f633485fc830f1b040c346138d82184a34ac6c10d29199e36086b28bf71b042fd40118cce0042316c6670c5917ce33385f28bd7199c2f545d78d6a175a2f8c6b50be11b8e37286e28d271b9434946498dca1922353c6fb0d4d)) (q (ReplayFast.packedGroup 6 0x239c47481a918391ad635a80028dfb0e6420746b5883e10744ba833312c6199c4818411068e24544b8838113061164028802f010e0cf4187866b0cda18bc5f48bdf03b607641b383630936126429480d109ce12c42a48c950755199e20e841f08f611e44b1833312e90f1620e841f08f611e44d8833314010c6e1e2831b0b910d1e20e841f068d122622d84888c1b107420f847b08f215f64d6833313d1146e20e841f13720ccc5074489867a126a1e9c41f07790e9e15c867286eb346465d831286af106c20f857c8277069c1d185c10b761342045c05909020c8a025c50309122b8a001c9f701160df46cd8a150702256c28d8a21144a11940018127083a106c09d8939006a25fc4088a1b0a0603a4025851f0a3a15dc2a1840f07da057419a8c52809725fc4fb808b06fa366c50a813b1272286c0748a250a0600d423283010dd61bc437986990c7a0f341888357066a0ce4025413b81160df420f834b0771022e4fb881f144a11945fd86710dba286c281897f011614741308259133a07c44eb404b8096281a045c003144a286c281846517f619ac34c897f01d20f2c087813b0cea17cc180890d0a4e022c12c851901fa0dd450a83f1074e0f4c257c1a7094f16fc221c4291882154a1e9c8f10816217a1d3c411083e101c204886510c61d540d385bf085203345e7437586f60dd41cb89bf1a32256a045c41d0006049c2a1850308ca2fec335869901d20f2c1f68527021e19c436e86750abe2fa4486841115c6147c0cf85630b6e022c2a9812f069624e2045c1450dfa1bdc33381870d8a1ad404583a7095e0d9209dc13b14350586353860c827728942328bfb0cd61a6428183cd01d225fa07fc10f034e16ec677400392fe058450a80ff011e26fc043895b01020034001882b0cea157c0818239144a093412f8261138a278c4ce82c503a210ec10840ff905619d42af89f712fe00fc2538161142a110c255837f0cd62fa41b38a1b078a04041f88365060a03fc4868a2507d20fac09d89390096281c1e9831700a60e9400887cb0f9a16fc376404b883a107c199832d136a012c0da8010905f017c611482b888627dc0b08a1506fe0c4c40fc03f12fd1ac602885c888872884358895b073e03fc20f8442902308e4130881e901f0e045fd46b1944a25fc358803701fe27dc5ee86750abe04ec1588c3e827703fc09d8a1b13ae03a412c81028d63058450a838113ed05860b08a1a8bf335bc33a41618836107c0b0895b0afb0e4c60d416182c225fa1bdc41b083e027c260837a82c3058451083d1872236520b0c16113ee00dc07483070bf21b1a0b0c15d02c20e3c1ba89f682c3106c2bb838f081d03fe25380ff0aee203c1be881112fe27dc50d8a2501d200fc2818bdd0cd619d434c855f079a040c2b1823904b209344eb83d1142a1ad41ca83970d621ab4510895b0ca61adc2be81610a6210a441782a310550f46407837d1022286c512850312fe03a44fb8bdd0cd61a641e6814501fe158c5f4803f0602129c486841d0822107c1cd839912b628840b080870afa35c41d18a0706660cfc4da832d036a012c2e443a387a60f441d283a30e21203e07f85770836103c0ae880f102325fc4fb8a1b144a00fc5ee80e90bf1203e20d80ff0aee103c0ae841d12fe27dc50d8a25007e366c23280e90a06040450a86010c060e0433886f112b60c440ba833513c60fb412f8d4281ff20f451080ff101e146c4fb480f81fe20f42d685a71076163c07f88371076102c40781a3083620d40a2883d14420b3c512842312fe27dc35b86b9007e2fd418986590ada09343358169138a30445f288331a2e0b144df451b9b360dfc50a40cd819a033c2e440ff880e210c20488110346106c41f897f06fa20f451084a7144a117c4238543108227dc50d80ff06260f0c28d48479086129c42385270b7e10a442086bb04b21be42a9483d8836107c1cc8d95142a364441f883d06a220ea6c8c97f0b1a28944f1825f144a21064fb8a1b007e1194074850310812fd651289f7007e2f7433a855f020603a450d45d980821762420c1030913122428f482b908620ac28c8840903f346c4ce44a79b22207c4eb85a7083a16c44fb897f143628942ae80e908ca09641f6833514ad110e1f483b886eb106c20f8c1b06e60dd46ca895b094e110c00e8a211846281c18184611b362fd43634d91883e0fa41df4ca381a2328a1a3c3471b21367e0f0828a9b3b068c63545f98bf204026cdc41b083e306c6ca895b070a28826ccc5c118b6365e63184fa8ba317bc2e8481f8562107440f4d958836107c6c9c4b906e5364602f832c9b1f15d40ad82cc89a712ac23084d29877153c245cc4108510196032848a85c30b8461d4d8d996e12626c5c05903b118e62f886389b1308d422582108d0b1a146014d8784be058c57144bb897613626c2c45d04790de626083789b07349c6b84d81810e0e0c0574d7f856e08da6bec47b00a207626b8c087095635c26bdc4790676014c1914d7989560d926bbc5710b1d35d623d8cca8bbb177430f4d7388f20cec24d4d7187060d926b7c55f020535b61c2830e99bf16a42d1858e813b027404f82cc887314fc66f4377887610e41d6832f003a0dda5edc08709560e0c5ed836497ab2f543124d6b88d235a602081cc9acf0d1c03f4d6588d2010411e45d98bb2) (ReplayFast.packedGroup 6 0x201a2e7c3010b9d1a1601c8684884b069c212405d834a017237fc4610dfd204622c8d52901f097c5f647cd88c2326a213c2d3084d1f2e0d48c988f8f00e411e47398076203a1d2c45b07491c4e0688ca48c77053464241dd88d218ea090c12103b91bd616a8cea8d8f0b8c66a46a386021b1a334c3010de9199e0d986688c9f17145f5400b801626d231dc041061d12c622d84b08c1f11a424e4205810a12b4102460d8a5209fa2d6c25504b2294a030c061033507760ee828a8afb11ec0ec451b8a2208d21d5c0cb09ca0eaa24ec041191d124e2728d9888e72f3409e442b828a10aa218c1a302cd10be0d487068857068c0b443f38b7e336a1a9c3030cee18841a98d7a844f141411343f18b7e069c3278ce6878b09841268988874b0cdc62a4347883e0efa09dc0e91a25040635186f68017123c02b8079135a0cdc247810108b60c4433886dd0cea157c4d989b9001626dc09d834704be26a42c684da868f140c20d8ae303df147c0b0c15d0aee103a09dc00b073226da005c9b300f226b419b848f0202116c188866b0d3205844dc8503079a07bc4d883ef07e20f2c33786d70cea157c33b8907060600b41bf84ab0c2218844d1800b036606e43598985134a04ec1cd8407081225346c389a904c60cce16282ea827712ac20887c70fa60fa409d873883df01e4181802d06f60f444d18611136d058607489b2820300fc02080bf130903de0188d3280f301e422c851a80f3146c03c80ad020216b424780bf01ee04bc0f8850081ef078c08085ad067a123c03c80ad017e03dc52b825904be14041798160815b107420f80ac80f3123c03c805683c7107420f857c80f303dc08085ad03c618ec03c81e90a0101e608085ad006611740e686290dba18ac31e841d1a22049c0f7833507da150c28d80790a3907be18889ac83c7098428d4195806636120b0c41d083e1c4a004c45d04aa18ec0048d3482030d1c30740f781d2199a03cc5030ccd00b6247847308f611e403c85ad105e015c23d847900f216b401689af01ee07940ca40f784aa07bc2804079891e015c23c847b0c1a0cf401a833308ee10ac2168411062219ac33a86990abe17ac33380f701d20f2c08083cd028a01e207bc47b08f200b4333860d067a00d421583110cd61a6421680f7079a04b423c847b0c1a146c01680f702c20ccc094841108ee10b419e803508560c4433586990cce0f2c1eb86ab0c2e1a9c3368bdf08ea0fc41f983c50d920f442a483a509ea12720b0c33d006a10ac188866b085e10c402685c9018a350203cc07900ee0684027804d02c20f5a016c60d08f211ec28d87cb007e124c0ca847908f600b4239841d083e078c4d7833f06550cce20e841f12160ccc48344938856124a3e5c48f00ad124e68f842b085a124c684471393c20ccc4d44667883a107c4d98333140900b6247805708f611e4280851b0a96169c2d8848f0aba199c2d6841d006204bc61f83ed0e260cd4004802d00ed199e23d84790a0210ac21685a7083a16c424786670f961f3428d855d0a960fb419a8c4d0c191f3623c8347140a199c3e580e908f6140409381030c061bc428d842b085a354a3e5c7cb007a06523e5c47b08f20d1c0f289ae8e2710ac6ad860c8c1f07ac4d745ad883a107c49683331239140620e841f13a20ccc4d343d38a3e01046254195883a107c0ca432d812a08320b5c05119e5015e02b894502d62604186c39d07a505ae02b8945061a000c0b5832d12e105ae05f8961036614044c1816b0006199c22e83050c3a18f44b8804106fe0c3a280c4ab095a25e41bd8964861b0d5c4bc40bf83e202fa0b5c50312f902fe001871300ae169c2d8855d0736260c4b5854b08b2199c023841d0836107c60d8979060a1f2c4c085ad059e05d405f809512ca25c4196837f11da218447188ef061a068c0b583e90cd6183c41c86110d4e043c281850107a916b64c089830b5a169c20d841f12da163c2c088f711fe0d4447947cb85d2169c0c7841b081e163417e475587360ee2389c05712891bf60d487128c2306dc22b8d2c80af015c1e8805706f6000c4c084570cce25940db84ad12fa260c4b883070c211ad665b8c308c23140c5f086c68aff140c28e43a5883a107c23d847907490cb6196833712e9134e0d0861089630cf436043a594160ccc4db4325867a34ea18dc42d0a39065623d8479015b2614199899480af25e4056897107a60e644be803b0006116c1c08337061e19ac5f48087130212ac1b383f10cce19d42f98d71060a240c0578057063606cc0da896103c2258a02bc03b0006116c1c08337061e19ac5f48d71074a19d42f98677010e1044192805300ae02c40d080cf99560372056c971015a101c1e940ad92f20e0401d800308b62fec3358be90c7a25d419686b5083e10741998963036a0c143338903082202b44b68195130212ac6b8861d0dfe134c2b3857f09e6033a0cac41b031e065405081770df902b64bc83810076000c22d8bfb0cda2f7c3358be90c7a25d419686b5083e10741998963036a021c182866712061044056861d06ca159c24d84990b7a1394067432d883a107c19a833d065a017c48a40cf8cda2f7c335862f0936149436586950756033c06881d8815b0e0401d800308b62fec33a85f30d6a021c20d84ab09620d6c4c086fd059e107c0ae8409015a))) (q (q (ReplayFast.packedGroup 6 0x2db2575c3850c5a237c59685eb12fa299460b833503e22d9c07b8aea92fb0d2c60b43c780a60c1c33b85c9078e3452260c97d0ff5027e04f84c10419305e1be83c0876f0df41db44cb88be140c2658c16865f0eb41974aed849609741308ae88487090c124825b16d5090e583824315d91aa608686a90bc932760d080ab193905a60a182d502d10ad62e382b48e1f068c6138cb107ed089e0f8826883af19340da850501ce18842e481d7044d14ee20e853a82f3144411b40df8b721c3a06cc0d902f2037a67fc2ef021a185a67dc517099a160a1fcc35107f1196e065865b07550fe62148cb107f1288619f83b2936716fc4d9460d9442316a04dc2d30c1902661048099013533ce14c853e99df139c6cc41c788ba071a675c46908ba2e2a5e5c46108b611945e54cd999b2232a65dc539051132060a881769813118c60488de893311ec24c4c67895a135236dc6db1a312b760db80850b911c0e0da8adc8ca3140c1e6460d8a3215942db822105221c0c32886590c1931860d18c608d5f032466746a58d5e1a9262ec1a318cd0cae241832a87fb010c65d42b5856a06bc17e419383260ff20adc15b190123e62328c5c91eb18b446f408f8832105404784b306d10ca620c8415082e104c47c832911e9204612c881099ab025c05d45cf863e19dc2e74363883210541b14c5d862231741e4c503082a105c1e44cbb812e00aa65bc415082e140c1898c5d079132d620c841509560d8218fc419082e0c7a1b1c08706c502365f2808d040e051c2e4436789560d9a659c02f00e932be340862d03290c9623d80510cd60c943178cca87af309c65983d6995714e42d94379813e0de229bc5370ab9329635f8ca6993711ac2524c998a6a14cc22a45858b32161264ac5c705563212647c5270aa52476087891c990b0b8c318454d8b7a329c35d86bd0df21b8c2a6859b09f50dd61c283748d2b07a434a4551892e154454d4c6b89ce2a6a370c49709ce1b8467d464389ce08743218a9a98d3139c27c864304392a6e2de8a9a9897125c6254c65823204f2631c7730eee00aa625cc4b09f51b8637084fa956b16f455a469583d604f2277cca309de1a54325413b88d204ea62cc5c11b39312e370854c901f117c4074b4988d22d225e7c4c5179d179614985e491bf118c3e3453f8a7e237a1d1c41907450d4e23c8352987716dc61d45d3821a174a098c1a702610e5e1cb8c688a43119401f8c4b0a412376086810f11b9303622e833b00a6303237fc3850dfd25e60d3897898af28ac19e8ab297870cf419c8bc298a7023c6954add80b22b72626cd6b186711a40208cae986303a42328a56984735ac64681dc9693118422d8b48983f11742318c1d88d22ef260dc0350e19305e281851e981b00cc60681cc97eb00fc3864bed807a28f25f5c46303992f3e2308c20972f17046354ab98376073c0154609852618222d5c5ab0b4a163a55acc27092e365a54dc49709f510c60a28430944b11a467f4a2198c613da50dc5c118c928562b1814507ed1c166638705192d23b62df88ec941716fc245c48b07e51836306817b058128060d48a00940f305c6194a018156319a4fbc05903b502e602180b8888716fc2938442864f016419349e3808601fa368c6d100ed27860098d2293af0cdc6a349c5972e2adc1c28b8a934b0a544d2411d824204723e6c7cd032926fe1228b6893732e0c577824d16c926de0498091033526d611085308137026c0cd49b3822626ba4d8c5b7085126be0a286ec8aa31b842a844bd897a082a432c10d0a522192304c10d0a5218224d6c30908721e12422c5bb01fa21124d2c5b7034626924d4c1bd03820a1a4d3c4bd0659269616b89a4908b067c21486bb0d72181c2b688450265269628c89890851268e680856505aa1c0e38185868c271bd416a81430c25267625a84d88263315c098479f86121e1421c87688f1f1cbc39984548b231e6c3cf84548aab1e2c3c784548aa315542c88550884316ec21049898d761ae437c86ef0a9e165c6194985834e04344bc4981996a33f22e8c5d101611826304854e92ff16fc214497d815621424bccc590845259607e82d7198e1aec35c86070ada04c40bd84308b1716fc28c8cc705ae162a4b1c8c70526225a4adc5a50b5e0aac2ae46158c2a10a24a6c2a30ab9251616d823704d524e62d285af05661572496c22b05c11796086860c8b9b17942e6491d8a4e0f5a486c4791941242e0208bfa920f14a4149855292072e5455c8ab306fe2ad22bcc5790d890c9e240832691ff0dfc18948f781d20f2a46fc125051523562408d8a908b05ec0b3483184c2183a213c5bb084d20b6418888f11aa0a4c4164831908a0a541488830908b237c147884491e72e5c53c833d171905b6049816c91e3014441d48ed8a3230ea474c51919b5239e54c8a9b066e2a520aac15b02aa0baa1ecc06307b20cc2471c1a70a5204342df84290d76219630386530df21834099824d0a9d218e294810d0e2121862df885f834e10a2423c5e90c7d05b60b680b68d830dfc36048438ac61b1200ec015003921060188a4a907f22442678884907b10241de43f187e2221a319c5ef0c6520ee01a80751073307c36046e18df21b8241ac0950175007600e807e90673634187482f820a0034058482b81ce089a37bc6f70a9d207e3f787f905aa) (ReplayFast.packedGroup 6 0x1420583f288eb16f437043f387e60a540878cf102f50fce07e8742800b00143d1406d85ba35da002c00500da114421f844d088e0fcc3b287330b221d0c4d2855487e7009c226820d000a10fc00d8bd108a200a40d683f308ea0bf42d08cd7046a08ec3b2447587e60014013844d041a0574036817508ea114421f844d088e1d943998591052a14645c78b5f17320dd455d43f3851a0fca23ac43f089a102426e43f3800a0fcc0368451087e113422387650e6616442db8519131215541fac1a713610dd601d837487e71d94013844d041a0b3c228802905ae0b4c3a1876f02a6335c16383878b4208cc14f863080db01b403387e102f61c941c380c90eb90e1e666872480db001421f801b17a20fa403682b10042111c57581df03fd034620483c080db10fc22384a4800b1e8c00282ad02f606bc1c383f305fa1c942d085a5004e113410685bb06120c2c0368ca7188e0b3435e83b3146e048c03380d101b90fce1c382db00db1e5c2dd841308a210fc2268447184e1afc2c8876f0aca01b21c3c1a90e490d4e2738ab4800b00140bd4283882e10543ec422b81921eb20bdc451087e11342238554800b1ccc3d180050b761f8c0bd41d985b60a64115826882ff0b54622417b8e4a052e0d184290d86104c3ae82f101921bb467f810f0f3d01b63ae82f109ce368c36540058e660014007c451087e11342238590800b001430386bb10c100163d18239061201b421c814b03b2102420180050a4e26b2002c1a70b7610a435d86f90d4e0c2421c830b0aa605ec002800f036a06e438f871d0e36043c07f891d19ba04142ff86010cee19c46bd866906a22dbc5ab8283170d05ee2dd81a708521aec37c854f0a2e14542a986b70d5a1a9c17f817f0b3211d40bd8cdd026600c41a98ce70fa21f6461b83f501ca0d5462f810486a700c423a80e915c617fc33b86990c420f2c27481839af624720bdc2ff02f6043c08487d10fb230dc63a83cb06aa33e20bfc5bb034e10a435d86f90aa6153c35b86ad0d4e1afc209817f07e60d4c09a8183021e0e1a1f9c1a70b7610a435b8413026603fc0c1838790861f620bfcce70fb2158c61b817f0d950d4e01885150d761a9c35f82ff061603a457185ff0c0219dc34c86710ca20f2c3348563123a1b2c0298d7b13d60d742e441d9834e16ec17f871518f61d3c0878cdd026600c41f6833508521aec35b86a70df21a4448e8ce703b2153c2a9847900a603a428b8ae30bfe19dc34c86210b921acc328835f019a13a41d4414b851a1d0c171826f081232142d182e3035a009c00d81e101760a2c0c8817680db01b4149876880db069c2dd841305fe0c2421486bb0d6e1be403686ad183e04d43a48719020e05ec0c1810f0212102420187bf0f7a1f041ee856318ea30dc29186c506aa07642a7855308ea0f2c28b8cf880db069c2dd841304720bfc329806d03b2052c08685290bca241c14081330a9e06e4073845908f601440188ae30bfe18bc3268621085215f45d686b709d634020a5c5bb00da076435381a704720bfc3a48719081210a43de86b90d1e052c0748031020a17fc30086030d3219c437883cb123a0fcc6478479074a145c2658353070d076628385150a9d052e07f87bf07be1eec039872880db194c35381a704720c24673806d026604343df83df161a2c5419c87ba80db069c2dd841305fe00c421486b70d86076407281050bfe193435887c9029a052c5d687190f7e17241ef806d0f752eb629485e51a3e153a358c2ff0616056c201874b0e2a1d240a486b1050107663568031061630dc3e4815b08061d2c63d87491a02154c2f28cff0502086423a80e7009a076408286030c691f2618487d90f820f7c48387c906760cf45d64da38a4e14a43cf4c7b8612149c2948c7a9b430bc43d64d9b8b8213946cd47ab81921eaa6cdcd9b0d9536762e381ad05660bf26cdc6bf18e1365e05587ca9b2b19ac6b74d9186a21c2a3d2c2f10f49363629c82869b172fa46c3c66b0e7135de0a982c69adf11a439c4c9f836600e40438c9e8bb311a42ec47278e4e1e926adc5bb135d1c9e06487269aa70e841df4d45864a12c2631c0290042009c00d8c628d8311843604839907201da4fbc48113ed1e0e2ae85a90b1d03463c180d10eb9350e17782f10f4d34ee0648d358352036a26fc1a909be10a2699c4e7143534c657682428fcb06a450d4619821a0bbc30c8cc88fc70c2c0a281430f0e056c3b747db8612043408787c308721f6a3f0c7e10fc617043f247e18b7a16fc3f04cfd835a0b9c61c4c7b8e9210e43a74c1189ca286a5fbc2d519f9164e0d48bf6862f0c5c2c98c7a82cf050c0d185bf18e21aec35b86b90df219642b68c1102ce08fc66dc24d19b534b62678a1a968f2d1c5c7825516250916122825d048509161228ad7048e2b22122c24504be2cba695c89d0136225a30ac1a30c2912d625a84b70b65307e086829319b92d262348d30968b307c5a48b4508ae2d0a691c5c51aed32f6351803b197902be04380ae861f00fc1874d1f8a0a08a2419c45b08f620ca387c1450e1d330e6618c5a980f301c0ee4d11835225fa349c527021e139406583a90d260f5235ac33d0d6a12c2658cd451a2d2bae0d78c6492fb2bac1c2897d14ca305c1be868106920cfc5b88b6d1af62cb61d083bc95d70e1460b8aeb067e)) (q (ReplayFast.packedGroup 6 0x139c0d48a1b0efe10bc0d485c1198e1af403682f3061110be3bf87590192139c0d48d2d085e192c10e8c29098e13342e084130dc21a5c2fe80dd01b6014438b867c8dc31d6406484e7035234b4217864b043a30a426384cd0b82104c63783ab060a0164370867d0f951b863ac86b18192164a33ec66100da0b3c3ac82f1036200bc6588d190aca17b4365808d058510be35f842e80c3018c0304657835628dc0bb46019682093459543239a7e0c8a2ffc0e9079917762b186c50d6e1c1a2e9c5af0b4a157227ec1a500e611fe3748a9a87fb2fbc46a4005800a0ff2239c00519010546002815088ab001464c4451800a320a1cfc00515710476002811c872b001423940c1800a0302185c0051799047e002811e8057001401542c9800a1152163c3951b250aee17287a0850f068c1434245859e0912150c2a115d50ae61cf8d5485330bbc43142878b76260213ac29110c9099e0d1896484cb069c61d41b98372174a11dc2d71089085e14a88e280db085c205806c842f11443c5823b08261cfc0d181c1037e01b4164876b02861d6417881bb06160ae415d864f04ce1cbc3cd85bf04ca0a643b38529058e1aa410b86c884771e2c209873f034607040df806d05921dac0a184510eb20bc40dd81bd04ea2c94595821504261e4c2e0827b047509d639f8451004a006405b87590e4603243c58413034607040df806d05921dac0a182030aee06f43c985c1050e28043b3847f04ea31a45a78463044213f213ac2870ece01b42e0875909ce032420981c1037e0b243b582f108a61104227844904f6177408682750f1e0ac45b245dd8826176c35b8c5a88ff1d6406482f1038206f45558aaf04f2333a228c7590e461e2c3c9844d9852192c223c6bf18b50e1e6928d2884fb09f40c342c385820e1c1614265838206ec132443f898e1882152c1c1037a0a946c6424380763462036c06d04770a1c3b3406d80da06ec0e082650ec201b40e081bb047501b61538761038206ec12287a105620acc0e081bf048601b43cd809b0ed5090e0e081bb0486146457687530e7603f45664287838206f414f8287050a168c216c18b05f90e1e101847e855706bc61c4267838206ec155826686171d843b582d10e7d0c263718123037606f4272870909f6019c17fc48f03fd09ee15f827904f61c42170c1c103762b9c1258aca848707040dd824316810b2e14c8c84858f194c67185e484e70b2c16384bf065908ae0a9806d059a144c1c34101991e040448e420d89021c0a0bdc17b14fa0cec5ce417b86720cdc542407f88ca0c4200dc1a3184d0016228843f089a111c2aa800507ce1ddc3cb801b000a0c243ae8725019233bc62d81a9091e1af409182b301ba01fc0a5c33b1709033e538833714ed01fe00d830900530ce419e8b90804f030c1d9401b803600141f587328037083400d402189ce05ea00dc2730612033c13880270296113410880210036049c03f828d000a0bfc185822b03da07d46c6802914b22a3c5458a8d14c2292c54a81b500b212040ed85030966119c2ee402988a2052c014823504720c241708a9914a629742ff89f685c311440a58029046a08e4002854306121194170851d085a140c52d8a97149e01640ed85ff97aa35aa170c6eb0de618bc3168d69148a27dc526422b800a033c29c828d04560012141c6570c4909ce63180730e4908ae2e3855c819f1c943ae81a502961da4147810d0042111c0ef802908a208dc00d812700fe033c0398776819f00142e382e1051a033c6428764819f1dbc0648743028608ac48d80ce84570324139891f019d08361f3800482f7074c10e414b851a00142e3820d0ae205ec3a185ff05061c940be80c904561ecc2dd814a8bff00142e382fd031614e42e681ed0ab90a0e146820d000a171c2b8830b02b61d0c228843f089a111c6a18283021a1554185815b0bfe1f7c4d785c10fcd17fe6ad878685070a0c3e145cd8a720a2a141c0050f8a1f046ad83e1021e1efa0bdc28d000a171c2b887430616056c184828d041a00142e3857105b6173421c8283059e17fc3c387a3033e0514664860b0ada1ae438387db02f517fe16d87648b9b0b3c2e685ff033e350c00287c10f6a1e9c1f08415028a1efc664810f0c16176c06487288bff0a3c3b245cd8e8e0a3c3a4457185ba18c2106c0050b8e009c226857105be0bf40c4820d059915f60d785c505be0bf2283c035107113ae24b8cee89bb069430440558b9a01da007cbe71ae500160078055000a132e20383c080ab0f7c02a8784894b16641d44443856233f202ac05508860cd41e040558eee0fa402a416785a2059a02ac0550949110e203800487e716fc6384055800a0154200878682f71d446d0872b028a08ac2ed405582f6137426583f3079e001402a833507d90b8617682f10f5101560d3810f082e25fc02a86bb0ca61adc390844305c2176c064874485c304fc0a6874b05c224b410f85e50e91110e178874480ab069c4bf86bb0d4e339c1e186c30b7e043c20b814500aa26bc67f82ed05e21ea40ec87a680ab101c39281a712fe1aec353891d00aa1af409185bf0aee1eac06580ab02ca13ac50584e9088513ae09780d889d3116433e86b289bb043c26583f3000a10043d287470f6e1ee42df8727135d132e205800487e70fcc252c451087e1134223878e87e7) (q (ReplayFast.packedGroup 6 0x35bc351893107a224f202bc057073624d44a085031256002c48c8015083e04040ad830d866a0ee2080c39b083615dc2078175124e1604186893c80af002c1ab8373000606fc016801507360f1c02b81610366117469481010c4618ac3168699060a27fc4f981bd01d20f3430f835f0bad058600a841b1322116c33489a1133619d433883c501d2157c36e851f02c204121d2c0151322116c19e8c5113350d5e1ab800b126227bc4cc810100060dce1a4834682030cf408043338c4a2f7c6a3432d989a24aa114c50f045105ae0198ca0817f06640c78925027a05ac19a80be82d7002c4c589cf0203005462640e7806605aa005c1f1001627540f8800b13b6140c1968925017e0cd400a8411139e25ac1e384650e1a01fc074866b0cea19c452b862f0d32157c36e812d0bfe23dc082851f028a16dc07383150a02040448e80511afa35d43558d41019233fa073c41b002a07c400589db0a06273c232832d124a02fc19a83c700fe19c436e851f0aee25ac07486750abe04140ae840f0cd61a642ff85630e1a16dc0a288f714ae04b433b890913a20d240018d7b071e0e8c4e940bf93b600542d3841d0b620fb44ea896b0a86157428189cf06562fd419c89d080170ccc19681f1002a169c0c785b108360bf464282e504c607d40f0840f0006157405f800b06fa0dcc41383d3025e2484073892a86e7152c4a08d4513fd0cce19681f1002a06642d385b103ea0784001855d0516002c447882d078e152c24b8495128227fc1928310865b07c461f4079865a10ec0e8401580f20bcc00a4211870a28920eac0430ab2102441a407983aa01e44d089e504b6260a0eac1d500f22634130896c83ab01e412e825f12c101e60f8801580f2276c00a89c904ba097c1d2401580f2276c21681f500f2106c0ea89c313aa276c28183070472107c001802d08b20844199898b03a2253c00a89bb036e0dcc4ec82c713a612cc4e786211b0d0dce03c89db005a275428183070c2219ac35189ce866701e421089da802b0b145e88015002e3622108c5b10b4e157403c89db03aa270c199858d08e216344ec85770876000c01689d50a060c1c05f89cf08160dcc1be8bdd0cd618444dd82c517c6008c108437381d211640168503060e2424208841b083e0dcc4e984ab06fe2f74335866f0d32188436b86510f9e1d343ea87d309a20fbc2a28d9a866710ec0018079085e02fc23789d9139e0ccc0ba840900f2253c4e789d913b6000c22c802d0b62169c2ae841b13aa140c183841f06e6240c4e98739095618f430e87d70a321f52199c02d00f2106c0ea89c313aa276c28183070472103c1be8bdd0cd6184419989ba885f01e44ed842d93161086130896a874b262c0fa80be83ab0e94126807913b6087c0f881d4874b01e44b581fb00ad08864a089ff0672283a03cc42103ea108400180bf04b210b4005807913fe0cdc1d286750bd6079414683d304422502216c421017e096400189ff03e625041928668884310844d0825912c1108612a825713050886018807701ee08821e9c9db0842260a160c1270581039e5ee866b0c9a039c1e94421825e25021e9c505105611945ee82e10ce20a4c68543c7878e00fc01a8914878f25c4018892a868b11a412a849c8657107420f834506550f16281899a86bb18b46b24309991a35aa170cbdd007e17e2160c34907d90aee0278054854b1194627890a8443014403c4203834e0a5450541d583aa260c4b0824b12cd07561e289c7049226820e0c44b087a13620dfc05100a601e20dec50313e506c631d86ad0d6e10820c2c5c7085a32ea007c00f1a29056e23483d2804b363c04f815a80330064012806d05761d82012c309004a0ed43918793003201b40c2873f05c61d820c2c759195a1dea012c723004a06a43c540258f2616e43ac84e70192006403682f108a6110422784490ec21dcc2aa8ab5082616441528767194a192c3308c29043a0b8c16d873f0ed6050c13d86f480331e4c1ae844700da0bdc17980190ae210bc22383c6803301b4179875909ce0d742238723004a006405b82c105c20b7c217876b037e1d640e081bb036206f4101878b0ece1c5c39f81a90442050c5948aad169a061401c846703aa15a4697442f83822da43b382210ed50b860128019016e111c0df823900da06ec220844f09ae0bac15b82e116762e6455d8d17184a237a170c447085e1cfc07e82e0858317043c5427d84c22b9a0c2c759019201b416782f105821974330865f0cc6194c32486e504fa06142ce827e84fb09f436645fd8b72133c68145ed8bda34621aec35d08a611042278449054a1642223c35d08a60704220844f037a112414684471b1a1642223c42f051e1d9a217c35d0f360fac397435d86ba0a341488295038206f43b38c430e5d0d7603682f306ba0f1e1e3826105c10f1e1ae81c103762ca412682e086bb07040dd8b691676092457d41bf838206ec0df8b59164e092c5af435b828a3322184c7930f161c8c661879306121c8c3bf878b03521d642738c6f075610bc3898a1b0eb211341ad835d060a03240d88c5b0b261f2c24986b7005e014c22b84790d5a135460286d50ace02341e383f6885f1c8c3c983090efe31bc3c587590b82139c223864b0dce30a468184fb08ae10bc1c187ca885f319c5ec8d1c86131c8c3c9878b0eb2) (ReplayFast.packedGroup 6 0x75a142c4150bb9093e1818322844316fc11042319122070641488cf1136085c464418d84660b1c11841898732005e00b82a7002e09bc23784d90972136c4ce8c39031a0ef20bcc2b10555005e1f4801682cb05940be84de802f005c17484c5111e10d42df80f308521af444688670dc6340a079c1a70909005e26d85c51a720704079846f17a2136425d801702f206241ef854083130a7c61c81890316078414240f389b607040f78235053e08cc118802301e631e461a4235846a056e127841102b62b32208c25304a22b5a11ac23508222cec12f8aca8593168c164424f84aa093c12b8b068297052c4dc454986fa17622a2cafd04c22e82002c01917fa001229ec33714cd14ee2cc8a1a8a7306b41bd4435911e234442e88d911ae10d4404452b806a00fc51a43bd94420ef228dc6331a31144e27386ca8a232de41c08ab08a03144c66b44f185e21aba26bc0ab01b1134655083811601130e1cc83c089832fbc4fb415782c6055a164c5a90b5e0b2225fc381070a2f1a25ac2590967239c5e18bb106762efa0a5c14b04b20904574414b960e08fc5b540c18182163a05ac0b501660c2a067c4c1114500a60a58029019d127603981a917e2217a1fec3fd01150f561ea8a2a82972e2c0a58a6e82ef0a2c0c881770515091e123825f15cd12362d4848c890f06843f644858352068c3f44481808e3352239ca7b04c228e214bcb671666092c5c74283852e0a0c0e6406380c60eca233c4830005114e2768cc688a30e4c05d444f88de12ea225c035007e28e2224c1751859111e1ce80bc858f03cc1664235858e2cc2078c0f10469110605e82d98b8e18c20abc1570cca0b62122c855028622720f7c24503dd0f6e0c8817681e303c41ed443b96922bf2217c041085d10d62de8c9c878b00ec1e2442f807200f4551415782c6055a216c84b11220b544404177831605da1bdc06d08e502b601b80ac854716f41bd419389e2064a0c2c2a3030910860cf8618883f0bbc354408d836e0232115c2dd045510762de8cfa88370bbc4d9441184b6097457d440f8a0a19021f8c14319910fbe4d4845087b703cc07343d594de0e1453c43d38b7633da164c2c902010a1e16a828687a3206c4558893114e085c44143cd9116223c1f88814878f14fc44b43c5807e2a721e1c175072d082e25f820a841b0c0c1064395973e2a1c19e8ba8855b06ec15681cf07290ede0d287f086d70dac26143a588d613621c3c5bd0aa50dee2df85b712010dce2328469179e2d2a09dc12f027504e609c801c8663152c5b041df890a157429c81de837b171c0de400380060cc21b7cb3b1652093456542c98a7614f4164435f835214a414888ec86af011c41a400f8a96003a184cac10a962afa152c2a5161e290419c8b16854b0a9419e8337147d0a9651e833b161104c6098885e80c7018c152417b82f60c245cd434798ae2ada142cc35046a0a12196c5a90b4215720b7c17302de039a195c2551a250c265d1833d14fd0b1e5c1826115dd0b0659f833d149104e609b813901cd056e12c8b4082b3056c05d415182a2039a0abc0370c0617c441740af807218e401c80ae820b0414119401589560c1422f8503002900ae0ac815700550a961ed84868537063464340d381a60efa110cc1f0676241a0f7cd310c022b320c9c36f0ae6064c1d941e388d2242a0dfc46518a906f629c894c8337159416a8c60833306b40a982dd02ed063e45488a3099e22b208ec2611899018614d811c8007000c0304179800612d204cc00301310586001817882bf000c28d415b800626da096c00319550416001851080b7000c02d41038006155a080c0030b65039e001819a817f163401640ad81ca057c0824057878614ac1ea402d8732136a00ac6210daa3002001c00306960d1a005c4810c41000e016800b00060054196402d801624ac0018941066a00b41468015033210740c7841f027a0fb42a189350a060edc152400b800600b414680150332169c20e818f0b6200cc0058335027a0fb42a1855d065608842338d09037a140c19c8a04801700b40018015189a25c44ff812f005a000c00a8c4d08ce33d4073805303c5000e0058919005a015c056812f0a8600544c883a500060cac4ca89a106720f145fa40ad8016258202bc00b12c2002c48c802d051a00540cc841d031e04bc09e83ed13420cd44c88c31133500b6005802d1322002c0168919017e005402b85430ab6000c4d0833d078a306a02bc00b005a246402b8949015a000c19589950672258400a841d1342266c23282c118a102b64b08301005e241400a81bf067a116c1d2812d02c20df418889a1133619ac33a8671078a03a45f486990abe1b745fa88f7079a147c0828add0a9205142b1898706f6266404385c9086a06d41b283a3015900b605f80150202040c0168c4d002a107419a833d06720fb400181270656281409d8974805b00cc00a85430ab6000c016833d1941040e4b88101006606cc02b800b002a106c20f8103058e254c4f78305010e27fc4f9846701d2056c00181bf070d056e20f841b058e27bc1828015065627a40298c9e8207056c4a989fb002a300c31585f10c06118c01989f3060e03a41c789ef193e3604034810282b7005420d895313f627fc61089f3180606f407486290d0a1b740f741019256015c48880150612))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc27a81a50c1235d21ddc39b078109a62ec8b12819f033c13483e5154d09a6067826903ea2c82134c2691626033c0f98a4309620f3c1d4c1e115bd09a6067846f16260df41c084d909722c72067c0cf08822a9a067c40d14862b5c1cc8b1308d20104067846b09762b9411e86230cee2fa41a48b13077607b41d0848915be2c6419c808a819f2b5c2068a4316422c4c19e83a9051a0e6426d80cf19fa2c4c590833d032a2894054833f0c5602ac58c85e904d10ea62068a4315f607ec1d48b2089330cf4512448996260e841d68b1d0702314a1d4cafb03e207a41d48ad688a32c4c0f985d915ad001604b801900860014683830b02dd109647a868c879f0c941e743e599ca111c0f88cfc8177011c05d43cf83e22bea1d4cadf162611ec02880331b0a188c31781db0c4a2f7c31585e908ba0cf4244807509320f3c2de84dc819f0ea40674333812e1142099c0db0bee04ca197c335169108962b48225197d03b6447888b01da221a09dc2550275058e0b180a883bb096417040bf9ae6351c6bd8d150d2634da009c0bf165e0ccc315863d16e60f9405f8b2f16e610945be83330c462fa40098ab104220cd46c18b7903ba29ac1978b77066e07f45bd432f8666188c5f48013156202fc5978b73084a2df410883351b06357c5bc41dd866a0ce46af8b76802702fc5978b73008210945be83330c5618f40ee8013008629ac19788ff16f10cbe05f8b2f16e601042128b7d08c60ccc315863d06220cf419c8b7b065e2dda0eecb73017e2cbc2128b7d066618ac31e862317d220d45ad8cd516f20dfc0ee8c53066a349a220c39d005a0f02212cb73084a2dec1a48b73066618ac05f8b2f0c7a305c0f14425866618ac31e866914d610361a584c287cb0df40f14333817e2cbc6b28b7284d3014c19c8cb283a311740ca833b0665061619d8d46817f0f940c2826916e602fc55880471a362df421281d116f607c42068b68884b0dfc1e18b78817f07d45bd81f314d607840f88b6916e606145a88d45070a02fc5be440d9a8a10920c2c1f1081a0b640548b6904d2061415a8481088207cc2548a6a88830df40558441156112063fa87eb051e1fda206c1f116d207cc5358b7303ea07845bd8b511a8a0df41e0801716fa25f41bf8ab109022de2134c1f516f607c45b481f314d610345be8269156225f40f084a084d313f40f882e304d113f60f98a6b017a0df40f88b69095307d40f08b7b09432d446a28b72881b07c42068268893f017c6b3442583c22d42206c40d05722ac2206c0a108de07c45b481f303ea07845358b7b16a22dcc6a2837d182614421f2c1f314d50f5e0428bd30bde1b5c68b80b105aa319a123c247137e2bea060c06d0b86127c25080c0879f01442bc43cd807234843e3420d856633f2076c88d0a86205443384e705e2043c29383cf034e16fc2098861079a0f5c35b86bd18321b1409186e30fea142c27382f1034e340c0648cef1852037469a821d0952109422b808500de03b41064063832e018a1d4c40d09b5060e1a183c08153215442b818310b202a440587ef0352309c35e86e3075231ac42443a987d221420c1c3a9015321540d388570fde309c35e86e302461adc60c86c3015213f442d85bb0e821cf442484e7030502a642a885709fa216c2dd841310c21aec35b86bd0df21b8c054884d05de0a4c29489070a9e104468188488153215442b87ef10c202a435e81230d6e30640d3827110920f942738c290dca0324677806f1aea146c06d459189ce2e5a2c7c6bd030231b227ec4fd0b1e216227ec855034e1fbc42b83e718b6214435e807309f9163e2bb8855034e02a443086b70d7a3064091885710921fbc6778c291a6603241f2849518ce34d403786da89fb048c1f2449b8192139c27e43e58bc221221d4c3eb1015060e27d8d0308ae069c20982f101921b946148d3501ba014423d84ad005e0214039849b0d9e18bc2e4808d1996044430b40a990ae060c405858f0152216a0c1c3a910c21aec3298183042e1794425821f0b1e09a4172885a83070ea442481830fdd0ea6158829f054e202c42682171095060e43086bd0246069c06480dd00d234d442686e30d6e1a4460c86bb0d4e16fc68184e719de0e0c1d4821d0922074c0ed853f0c6a214c33f8182815316fc2098741024e06bc3f781a908521adc35e8c190dc60ac442b8c3910920b7c17880c90f9630a468184e718d6213c2c980a9043a3664428847b00a20f9403b88530bc6149c30885690d89163e3f785bb035210a435e86e30bfa21222c1c4ad040d0f1621783c48683258c41140659a1a0192197c48306820cba0e8c46d03a115e601986d08ae70e741e0455995122e8419e8baa8aaf16fc2ab455189ce15422abc5c11195129e2cd84a68a8b151459e41738b5605ca2aac09f07650e1e62083868aa7021c1b34541895a121a278c94504dd0dce1b98c2089a32f2c22b845f177d12fe4628497118d0f7616483dc891b2f2c2468bbf08be2ef2246c45708b22f02243c45f09aa2fcc5ee4485897e0e0c5da406580ca07fa21ac1cd17d63072208c4f30af10ef60cf84868313069427841738b1e12340604159817a05cc0ac402d805a0f9c0c443239a56231a0c4c58d03110ba62db8582858f134457e400593c20012161c2df1a4509ee2cb82c2849b0bb413d41d7849a) (ReplayFast.packedGroup 6 0x3e0448595082e104c186845f001e00ec1c28cb717f601fc335867714220e3c1e788eb140610e41f083e303060c3c46d88ef0c6e20da007c31f01120c3422f800f082a104c4f6832113e20c1c28183c90d361a7c33c838f07720eb44f3830f1356047c1bc87dd137a12b421b847903ce27d208fc31f13da003c044830d071e0ee41d683af06420fec0c983710802105c209811f11d623f426788fa823f279c4f883c90d321bac34d86790a0606ec20b811f03160f74236896f13ea204468a89cd03ee24a208fc30f135606ec20b80e703ce047c4fa80451a2a24a2190c089131e27c41e486a10c5a199c4b7431f81120c3420c8d710d121a7c1e489f0861f106420b8326861b00b44fc803b01121194007802d143a0f2434f86710417305c5fd400f866a00b4044841704160d2419f834b13ce12344fa8929063e003c34089cd0c5a06540f8898e84170cd4044803b11f200b450e830d0cd619dc105833f1405082e19a831f084a28641a68932805b00b426141c991f22842081c39908d60e9469c899d096e040a03fc3811b160d8a003c46500fe001c3864183866e173a044c089144e0c3c0c1857312bd060e0c1899f0392285c044821d144d060e0e48a170652060c49f830f0112289c105846b06ee288c25983211419082e0e48a170112082c51341c993fa0ca40c1893f0112289c1c083630d1a2fa4316866b0962288c23581f50976267c0e489c08653060c49f8089144e0df41ce839112be27f450b836317d219ac2588a2309fa0224513837d13fa0e441948a168307022451389fd03e6267c1b08a1703060df4194c39d12be0d8c5f48d948307060c1944361879e0ca61b083f1141a27f419b831f0cee19ac32a430f861e267c19a8b4913f90c86657831e861f104c18783b511620224513846f0416285c1f2895f070227f2187c419082622da044c321086a02241ff832881130c841878a1713fa02244cf83a912be0e141d68419115d10d6190830f142e0eb421a841911490c3e21a89fd08c20dfc20886870cde0c3c06744358112267c0fa8a23086a24fc19e89fc86432834190850714460cdc4fe4507811213f60fa899e88ef00ec1864321864224fc21ac08906c307cc4cf435d88c20c42190c089133e106420b8053064219ec343835d12be27f420883a9142d0d7620c841700a60c8433b866b005e27f4186c4611ad9022604489fd061a257c1c2835d141a0ce4603842486bb0c344af8419079e0d72186c9fd01120d84311867717d2104450b8393084a28341d6830d13fa30cc1b044258832105c0298339064110461bf8cb486c33524044435d86c2285a044c93f13fa0d744af808906ba237c4af43f183fa288a1b0c4251ae10d764fe835d142e0cce021833286bb106420a84ab06fe0d841ae868c86df20fc44642d189ea184c0bf85050c16188423b841082a3006403e807b02a109f600c83b100be054209ac073034a1aec35e8607024604d40c0843a84970b441f841cb839610d2124c36f0496033c12480128497092c13e44dd81fa02f226cc1a3198e15bc0b444a78bb22bc2244c827092e2092220c257019d10ee0d28c92864b2ad424b84a6858f1794136c21f044d05460d5815084bf06ac1bd410184be0e142c08100844f089c13640bd95fa02f451d81f3159a2d2405e8a3b058e07f458142c7959a0cdc57f84dd0bb102f621d8acd091211041638b05017a2a841c2843b09fa2b3205ec43b159a0b1c58280bd08762b340fa8b0303c22b6c19284d8817b1b0405e4441960610ec0fa8acc8877110421d8b028883141c0e181fb0881141e1be83490781137657e82c7160a0dfc1e78b0089b307c45774489867a07d458142c789860b1c1a58a3a88832bf42448acc858f0b1c2208aa0858f13645818afd09ba2b3423780a104160b1c27ec1f103c22bbc6a28ada89bb13645818afd08770cf421d44d988d6082c0fe81f509b215cc1ce84a3002d136657e82c714762b3426c833506722bfc2418c9b0ab6122226ccacd184607ec11a44d180f604f2260c29511d112e61788512805701ec03e802a8953152c0674489846a183a243c469008208f4044c62b0c7a1a8a026c04d01121722242c33d10650ef62e084de820304042198486843b11bc105c4b907221362080c45f0a3e312435140bd87522c02005c303001502660d38b9680c7027c04c820b097a018c080409589ce0872018c48506fe0e0c55f848506fe2efc242837f00622c3c04a85031771025601e8c2d02ea1bec5ce404b812a302a018c48506fe2d0c587848506fe0e0c55f8449173a0df40f88b8b04a22efc1de8581006207cc5484031817a0574018804b177112162448ac3098a1212244cc2d09122f22250c34b1a0d12265da8175174a057458d803f08c2097c2c0804b1789115636986a10c5a199a228c45b13ad0f3e1c783ce80c716bc03143bd898a134215ec1a30779093615e824c850b16ec142440d8982022a1fbc3f70d4a339a164c17d140109a62c78c9081cb0b2422a83ec815b03946b080ac819f2c4c0678b2304d20df41c2837f154e2c746b18a43079e2c642068b2106920eea206c0cf16462c4c1d487cd15ad0f3e19f8d5e8753011c199426984d22b5c1d48b13019e2c8c2288a43079e2c8413481f515ad0f3e028803508c212c419e847b0cd620cc41d85070d6a)) (q (ReplayFast.packedGroup 6 0x64444c82a100ce0b420c8c291001e336c298415b88162332015c2cf035e056c44682a905fa16942d0864f119a231417f88bd056a155c40181a90f261e543c883e91152329c35d86bd0d4e048c16984ed113e076444c83170a5e22e418a802b0322065c2aa82cc85a70fa406880a882b7231416782b50aae232c0d7880303520bfc45e82b118720bf446685a105ae0b4c28c80a9113e066466b840906ae056c245430d9916135a17fc2ff07c6209217fc3df100623141f08557034e22a40398ca70d7a048c168c0dd019221e2106c20d11990ae61f388a884af1aec1f942498f2a1e44446845305b6227a116c531045a25fa073c3eb119500ae09e80670056037406180e6843b0b5c10e424184a622ca0a5c2b91109004e124801304ae0902056c0ad02950b2666c88b482fb05f467442478dca32e410d421d8b760b2466841398df204e20b9c2d706b5012e1c1804a800b0e4c0024117822e1342005c1b5001502b610e8246806701040194083810602b2036c06d02e5090612082591591004e0678013047e092215cc2530fe90a6640282910fed099e12c825715a900860648cef18b6123c35b8c19004207fa128c4e70bea17ec60c86e7012a13ec0e982fe842f0b5c1184209842e21a20c0c3c5085e2aa401b8ace82670824310407f8b76069c0c0829900fe04cc401848f092e06f4402407f830216ec14c812700fe1fdc40285bb03020a642e3823b0152217c35d8653056615c41f087f9136a1ffa0c0c5bb0472049c14781810902329c35e8123087603244344181852a06040d388050266123c0de41818b7601cc653805d04ce1adc35e80a101521964091843b02fa06040648131047e09440cc8ce910d50a6609a8ca684ff0efc1e0836d076509f612b854b121909762a5800684b704dc324821a84ab0cc45b14253815602a200bc4070b1a130c1f3801684870cd4261421d84a6094406742098a4a158428a85b701121bda103c0410a55062601f803d108105d60a2818282e3219c44587f519de2232099c7f310021644401411f904a1fac4098cef1045040e0a1818881d708bc280823281af096c12e80ce80eb136c2c680168097118c1e6400f95e2003c57c810300962a7c0078af9041228e41cc8af700ea2bd41c084b10cd62fa406b8acb089e2b845968c5281af082451c804b153e01d457a8381093101d622d804b153e003c57c8209147219a433a862d043a1f1c565404b801e2be415c83990ae6111c16c8016801f012c2258a3901ae2bdc19e835d0cea18b42f5866b0c5e003c54f807515ee361456540d7801e2a7c1dd81f5065e2b2a025c04b03fa2bda025c48f02e2003c54f839b03e604cc0258af2801f0e140078a3903e609f2007c29915ee0e1401d8461060225a419e84b1042219ac33a8acb0c5e17ac12a81e101ae035456c81b508f612140288d751afa1ad403b810d0a52003c100809f18522bd4323864b010e194c08f85c901d609fa007c29915ee0e1419e82111596078456c847b0d6a12c4335862f1aea14a401d848509e613d40da846104aa035c33786d70cea17cc5f2830112d22b842568085040e090c633800f02e900d61a1803485331a8c33a862d11be07d4565427d8bb22b2a099caf7066e04ca12ac1e111e22b62104cd4f06fa07cc2538aca82e32bc419a81f302672d245654075814207d40f08af715b201446be8d7500ea01dc0d280c9021a04ca0b6c16d02be11ca0b6ca470b5a28d203fc07f0fed016e40287f700fe2002021c62908661752019c03317d9007600e804313c605b40b8805a82bf09542204023897a057c0118208801f003c1684275801e12e20c4c00f03110936007824c83cf003c38841c9801e32a20ddc00f0841064e007841e830f003c67f4183801e0a620bac00f134505660078d008273003c3644137801e186a08fc00f030d02e600785da8127003c30b408f801e167a044c00f0d8901fe2df87eb034e33b400785290b7e069c32982750bca1fd410f822705ca0b8c16d880701521fe440187f3198e159435f84b880bf22b440380731051012e025801900be0d0c021830b017209f41dc405f8686017c4f1404b8122024c09c4035871e357a007c02d006a27e40078089009605d44ee8581082a104c45f84051191012e0258035001e25bc0448047131e105422a89f0809700d403f800f12de00b44fc8089082a27c4369869d0d321a1c375880f13ba012c4de808f072e27b201ac00f00fe060c09b8035079e047c489833912e5047e0448415023e0cdc19c893712661b4c22a869b122e19e418781e71235047e1e7802d011210545048a030da6115434c89930dd6011c40783c313bd00d603f800f026e060c044841502b200d44978977067a284c508845503ea265a01ac035023d056609b8183066a1d54016893b06720cf45048a1f0762120c1ec816f185904de0c183350086341c09b81588307105c2098183069612841f188e4830700b40448413006a23e40c18a03067e0f3c47081c906fe28720c1c089006a23e44bd81bf0cd619dc2128932806b00d401f8912800b00141d783b8801f003c4a88943001e00b44ae803f0112047c4ab8415079e25544ac86d311f21a6c22a83390cf2251c487830f03ca252a08fc4110d0623fa03fc00f005a02241be839b071e25744a8895708222fa43358bdd1285) (ReplayFast.packedGroup 6 0xce10380330225018644587cb10cd006600c806081cb006407240b5803202d205ec0190615025e5998261171d01d629f85cd07d9010653e804100ea07c45244041826608e408e8a2d017a29b4020800508b62a242a5813b150e1a8c33886dd012d04ee1cc84db0aee090c0b94133823a28b405e8a6d02662a1c1cc84db1512102c12c814a8267047451680bd0082001422d86a30ce21b745368041000a2a242a58259012d02de19f83be80eb152408e8041000a02dc3168a2d005a2a1c1088075066a04cc0bd411d8276292408e80bd04c22a2208ec19b023a0f020cdc13b14920df43078a7c823b0cd453e813b149202f408e8a888277066c09d83a915020dfc53e413b8736010400281f114da04ec544854b1169067e08e83350775066e1f28a8682770f9c1dd4041869201040fd8a6c808307d41468a4914fa11a402082351ad618ac31e820a8267357c54040bb86022f8423b40b788ba06543e38a2c812f15fc541405780ae2dc45b6833b14c902061348860808b281c383403f898e04ca018c5d9166d0016002802d175200fc05b8b3e800b2af401880bd173a0f3c0028081175500c65ce8045170207c459f802d175200c405e8831175501d633a868d08ee0cd40c74045808a00fe05e8bab007e2e9a022c04500ea2e7405e837d070a00c455e809701762cfc1998ba702762a1203acba9073201d2022cb9d008a02f203acb9d017a0f0419a84db0aee01d45d5854304b21482022c345167d00fe0cd8a85173a00fc0fb8b81008a0df40e24045833e066c5428b9d17ba19c436e866b0c5e0114074825903ba15fc093829303ca2d544fb849f1745067e2328b9c83372e7401f819b033e06c45ce81c5870a0e045d48ba508de304a0cdc12f033506c65ce80e906fa06ac0cd419f81d22e740cf82e0835704bc0ee40b7890e2e72040c03f023a2cfa01fcabd010200fa002c335000a05ea040c3e5075200c45d4403f957a02f401f804717ba19ac33a8be90abe0f941d48ba9174a12ac0cf808106ca0e8441e8c2c810300340408bff016d067e12c819b83e22e020cbc1590d6d06461628022824b0bc412d410b8a7e04940d5869480c3073c03041098212042c2eb418f9aa635c20c4c53b07a50266247809882fb148c0ac40ff94f229bc07f8a2a82e729f42908a8881e701cc07940ef81de08a20b8c08518fe08120b5c18f092e0b220adc3851979053622e831b02d504de15981f504de08d42478170826b133c30641318dbe2f5a089c189159d040e27385bd09f503fe1ba8a5e81f303e412340f38352217c2c7813081cf0b5c26e40cd857a03cc1db40c18356045c32b807d06f502962e180c10f05015e02b853d14d1015e19c833d16e9013606e8123026d00ae27285c11989009e0e38d6b038a2c3a012c1430aca079a00ac5c70a6d0046013815d002a0bfc45e802b104a043c00888030482009446582950526223444c81d9113e040c43c4025804e0054401802b104a067c45983e7115201cc26b81230d7a108c462401180562094013819f002a22cc17f88bd021e1e543c888c501ce015c4668cc70b7603fc35d86b70d7203ec07a86070cb21bbc63b801111960094176856503361bd464b814305aa1bb43808d05009a1baa008c19f198e1aec3038c770d721a3c35b86ad0df21a9c07f80f501f616ec29382650a2a145c673891d191e014c19d8479019a17fc350869f002219c421b80a506220d641c440cd8e1636441aa824e80af039c4628027002a22cc17f88bd005620940cf810f0f2a1e442bb84011182051408988cb0aae149c245897f12f2095c25786b701f603d430386a708b21a4463b891d00ae147c029833b09d21bac1a883f9019a1292089c8c5004e00ac412819f1006108c1f381351151039e462802705fe22f40158825021e03f44bc40278152009c465820d0152009c4658c95111a039c4624027815223140ad85bf005620940d382ff117a0fd435d86f909822234171802711320a4c136822c804f00ac412801511660fd417f88bd0b7e1aec37c84c1111a1a9c48e83150d6e1ab40d3810f03b20b2c44f85a505da100c46081b10ad6053445c834f004e02e200ac407119a231408985bf05fe22f4293802b104a069c1be879108120ffc4bf80a911821aec35b89a50ac605141fb86070d4e194c37c86ad111a247438581731132076444f819b050e056423e801482e705142b185bf0a4e069c177841b0502088414283a304320ff2096c1a7085215bc12541138226101c466411391961024054802b104a23141be85bb198e1adc35c86590ada1bbc012824b05aa159437a819b050e325c38085050a3a1b645fc40258b76227c089888d05b6076444c880305de0bfc45e802b104a043c43c80c9135e00944604113913e00ac4128cc70d7215b42e3817300fe08ec46088a9051e15d444c812d094624e2073c02b104a01fc15c402b81ce0644446864f119a0aa40d7802b100623140d48d110d6e1af432c8123032e0bf42d181131132046415081d90512019c44f821f02fa0372089c191111a200c462864f119a0bfc45e8197005602f468886bd02461aec35386b703521e543c882ef022614bc1f488a9063221e40648d35017203740178082832f223417182490151064615888c505fe22f41f588cb0aae200c0d48ca70d761af432986f90246))) (q (q (ReplayFast.packedGroup 6 0xda078c227006d02ee2e3895b01750246030881c80f312d41524047835a00dc07d86310b46168407a804717a2078421e80ad00f203c40c6809107dd03ee07d82dd185903ee616815301f60a7c15382fb04e610246ac8105134e08aa07dcc2d02a615c42d082cd01ea10241ab40f5846a03be137803681db076401b40e180c2102440e4093867a1bf2030c0610021020e363803680c3208c3f5872d0e6201840d485c11026139c696882905ce101441085df03462062030c7eb04a61f2c409403d814200f2027c04f01ea1852027cc5b0d7215b40d4816901f605fa01bc011009e20544458037111e03b443f8293130a04343fa80e100d2316c36181a90ebe1d8c43380610106024a076c01111161fd4027803701da316c35b8c19053e14fc660886681c3004444587f50d62219a01bc88b0fea00440d4875f0ec61704070814b006e0b3c21681a310cd00de0a5889102120dbc07080a90a86013c40a888b0fea00443af8763006e0ffc4444037899e131c2668c5b0d721bbc2b686b70d5a1a44218842b0ac62854385803701ea028c615857f0a061bac5f486990c4217246bc83cb063a0eaa070c7f502ba0384433404f87d6013c444888f0212049c44587f50022316c35e86e30d6e196460c875f0ec6219c03084e70d6230a4372810318d611ec02884950806094c02a404f911e222c3fa801118b61af4371875f0ec603bc054886718d6013a084c88b0fea004462d86bd0dc61704681886681ff133c26380cb0b82187c30e85eb0d1603fc66984df018a35e207fcc5b0d7a048c35b86910352029c6a584930756353438440ef888622442b1888f11161fd40088c5b0d7e17041f188870a4e09d443340e18022139c44581a918b61f2c35886b70d7a366450d86e308ae00442738c190dca014461484ad036e196401780dd0b8e222c2e080a90ec622442fe82b3196202143188159059e09ea06ec01705ce02a2065c49109c63162046c34b03d60fb40fc853e810b1b940288085005e0232061c34b007502fe0d08024817706f40b040b784f60562058c503017d02be0d88094809f170463886bd0dc6048c35b865918321b0c0a281a905e2139c6cb80c9012602546148d3b0d62340c6cc804f08f60214053845702120152045c1b308f2115c0ca81d10992188a043c5810009016606481a50325012e00888b110de1ff43bc8141103900f606184de8073057c1338b4a806b0cf4002400b801607f401d400b8076002c6b18ab2801700d401d80b7005a2e545c68b87095600f45998ceb171607ac3e3804b181202bc5a98623034211ec3178be91ae2196c384800b1912235201ac03d007602dc04f8b5d005a2e34256833315662ccc6758b8b006a2e1423c800b860600e40f587c716a6188c02c800b17ca18bc56e81db09fe30bc07082711afd00f601d80b7007a0ccc5598b67005a2e345c580870c460a5c05d8b890c9a0c1c28780ef0c220adc1078b5c810f00b407f8b8c807b2d9c01d80b7166633ac5c38087156607545ae808b047a00f4007408b9566188c6168b8b007602dc0168b8d002213cc27a80bb09560c145998ceb0366272c5f286210ce60e9c286850904462dfc04485f505c603643fa4087816e00b45c68b8709560c145b38b3319d62e2c0d989cb00722e5404380ff0c4618ac3138be90be21b5c6b8808b0162360460084d50196158c0d080dd09ea13cc32d85f5011211e4284862081ff237c59940bb88f607ac5a940b783e600ea047c261001d022e1c18552807700ec0168a788077022c04781f50075023e0f0808b948e29bc04584871455022e5238a7b14de067c007403b94aa29dc23d81b514de118418081ff0076112c1d48a7306fe12ac189866b0c4229ec2818a74807729bc53b8a55145600ec10084c507aa11ec0da846112461a8c335866d0cee18bc5f48bdf016e29c40148c0f0116114468788d50a4e139427a8ca309de192404384ab06ce023c2b380ba816f29bc51586a30cd62fa451580b707420eb46b88a72807729ec0c38a5f14de28ac042803b08c213141ea86a30b9603fc0ad866b0cde050c5f283d7040a03242694187898a0f545378831148e078452a8a2b14be02142568a6f0076118418084c507aa061c0ff81b9040a160c10982b7038a04045ee8541008203fc335857702ba075c175826314c5071652f8a6f1456021401d8461098a0f5435180ff0cde050c1eb84d302b506e62308d570c7d061e0fa8487148d050627380c905e206a461385931a6633bc1de86b70d8601a40378c1918521b9425680850212023604681410bd904260c380b91aea042431a4141819205020d8c05100a905060a18141048d01562568085005e01dc02a85e30bce2f9431083d7044a160a0d5cd99184e166c1c341718186164a0b4cc5b0d721bbc2b686b70cb21b0c2dd82ed17ee1bd40a181690aca1c1405185870a0a06e404980b9018e05c20a5c40b111602a400b82cf05be004444085c102863174203814a814b0f9c26540178566005c05241a38a5a10a20cdc1f3055905ee1608b3c819b049c06640bf867602fa041c037010505be097832a8087118c601804318e502d605a816e81a7034c13f417381d206aa09dc1a303422002018c031171504e60898aa48267218435d8653058d04762db852702721302089c4a9001d024e17880c90125) (ReplayFast.packedGroup 6 0xe0c181808b0162303200ec01d0063070c0af808f168d007600681c3001600cc0078373047a18945ef86290dba188c19a81b3067e00245c68b8f15662e140188043029a0c0c0c284790a2a10fa004c6290dba18ac2f48009161e03dc5d7400f866a002c01d8a95152209f419f8a8a801b070c006815f0986003c01c826100ee025a006c02d07820df40e1800b00660dcc0e6862b0c7a078c1be81c3001600cc1b981cd0c462fa41c783bf0742070c1b9800b00ba00740068ab3031e2e1a02ec00b17822e345888a93025e18145dd40098012033c089814c801b01740b7800d01d235e45d9401d945e063c546400b83f2002c03380c3003a057c01b400b83f2070c07a844903f20074261803700ce070c0af8039001e002c1308077890e2aea00ec1f906960072026c1a50099018e2de84e71895009e293810f017d00761e0801d038609bc1718c2c803b070c13782f705b600740d783bf00c607f411c8026803b01dc0e1826f003a000401681fd0472070c0c081cb0c5618f41be806703c60234005808780b60d04358801080ef07f46a881c304de040c16d80ba80bb2a8c0c78b0a804f049c0e18181004e188c5f4802d168a0efc1d0837d00ce183c0058283071e09546298bb50a962eda026c2f101920132027c33500020fa43f5806100220f9c411872d0e62209c27387e5009e1f2a017c05d05aa00ba02ec5c101920bc4663802f0d62137c35b8143014e028c06a8614805f139c06487e50d621f2c62d84c7005e1adc60c809504360144617884700ed013e06484e718b6366435886b708ae124460c8659015e30a201ec7eb09ce03242638cc7084e1adc35c87cb0d621cd439b8c190ada028c05380f8800f30a43228c968003000402782df10fa00f41f58813009e000416d8037007a024443b4001813621dc043804f0002001c6ce80a91026039c01b4007856e21dc0438001055e08e404d85bb1b3a02a41f380f510da07cc40980110fe601cc079805d000e055c020409b90ee021c15a8000810f013c01e815310f900f601e8876809f013c40983eb10d6013c04d808710ed026e409844302f202a4167887700221fcc0a185c11402101c437404f90ee004401e804f10d6170443e801701ba0b940968036809f013c43b8001192a00dc048c07f07ce21b2027c0a910d6004443b82d50eb61d5c02787f2807b00f443d4087800221f2040c0fd052a003a01ec001007a21f2032c2e3006d01161728c39031600b466f828a807b00f401b82a705ca30e40c5864f005a021c1378cdf1b3d00f601e8295081602a407e800f053e082201ec03d008a03844064045888602a201ec091056215f4200886b10ea059c1f1887280031fcc43d804500ca00441588127035216ec040803d18b6286c60886bb0d721af42cc86a70dde048c37184f7092e026c0508d3501b2031c033800100ee30f42f1811b0cee21a44398d7b0a5d026e06082cf0b11024e0338592807b020408482b10b76133c437886b10d2026c01b82e3018200f405a408182320a84033817102a1019602281a90022019401b851901c20a54101832510e60f7c4364065808a03841538011035216ec01688610d7a1b8c04983250356020424a806900de21b40328ce1067e2e3469e8b928127004443086b705c616ec04980ab0b02021c2a681d909e6151c0ac886a8157218435e86e30d721bbc2dd84f709f2152c2cc82e88127004443086bd0dc61ae437785bb00ca13dc27c854b0b09019600884cf081221ba022c0a9008a00dc049887b00221d6c62d80cb0d6e1ae432c86ef015621ac16d83e9002221b424b800503fa0192055c5bb0aca0b5426c8705050e1bd42c3841d081d024e0228037012602ac409875b0eae21ac16a804e81571ebc3d8845311a5024e16d81d910f6021e0438812808b024c008887b03520b5c0228599156a21b42b0858b099a2694437875b0eae03fc01583b510e1024e00880078b76038c6688001018e03140558cd302ca08740d487070d721a3c35d86a7099e04d43f28189071a0e2c049859909c206fc3358675000e19dc5f486990bd61454359836900ee247447b870e817b325401b409f8352069c3f5409d913620a44648133119d021e099886880cb1834043854c80971df402540498022233c464880709d621f2002c057066a0efc15881af053604f417e85a5066a00141d983c101a60e4c0cd8049017900161d081af056204f408a8117146e0a7419a83e304720bf42d085b508ce0f640328445073e089c11b810901f602741e0837d056e00b404f8129000a0d1c09c854b061228c40b98ac4800b1234078800502c62c7c58d858117b503c62a58113007603c4479810102d104a646388050f321e7443d8129034600420b4cb7f02ae003a04fc0cf0ab2058c5638a33067a2b0202bc2b1035e0bf42d285a1066a04f4632811502d2015c1ec8445046602b202bca37053600dc19a83b30782034c04f8393017a0b340248d5d03ea015a0b4c335077d058628c84748253231c0d4880481c706a418640d581aa02e409480e30575013e0a185b9084e013a0adc2a7006d054e16f801682970a7c29f414585ca00da078c005067a2dfa048c407012101e616d8036805301e401440ad815a03c202bc2a5005208fc02b410981f6066201cc0391672023c5cc410584c600da081c26b0026)) (q (ReplayFast.packedGroup 6 0x1dc43ba881b013e00da006c00500020bcc17b8013017e0f041df800d091e07f408f800f00e605b2006c02d0ba60cb42ae847106d60392002c15b0009002e00880c11829001e1f587ea800b001c0fa800d00020044273800703fa123c00a88010032006c3f5804f0ff62e5c00580048037004440084e701310066008848f017a3164054401580020044273800703ea00b41b981fd091e03246cc878d119216e400a88c70032013c411800f000a190c54d82cf00ca01e436f80a9048a227432c8159005e01ac13d40198022001c247800109ce3664464801503da049c1a4801a802b00442dc8007091e00042738d990f1a03240fa802d06e607f42518137017a003c1678079015213ec128889d048a04ec36f85e1183219640ac806b04f61b92004c011114e208c24d88c6800f00240f080010022139c00a8007009e049c00c8801100a016c2e0809f016203b402287ff0ff2201c29380308033013c0938015002203240d28019077a34cc050801f099e094c057808300ca168c0bb809c803f004462d86b70d2211340db81270096050418183ab076a1e0200cc015118e1e243c6804f034a0324093801109ce07cc178801f02ba020c46480190682225c01d806f00d20094084889c804b14a400885bd034a15940ac8183039217d40a48147099e174406d4019815e168c03280c90022139c0488019024214e405080b301be012a00fc011118e16f402781a50192139c016801f008a0b0c44b8245113a043402c8183057e049200fc0a90022231c2de804f034a032409384e705e22324656804b003e225c1ff88bf0ac605d200fc0110b7a02c407688bb004e2272003c0010022139c0f081f30036001c40088050ff6001455a800b80ca04ec0544007814e049c000801109ce07840f980c9000e17040d48c5b19de11342c98d33077a1adc0db84ad08ae05ac60c865906fa1b9423d805100161dd402a400b800200442738c190dca014432c81b7014e001424b8049059e01e43ce88a1010a02da003c0c9014e004427381f3114e231c464800505462a6c3218065020a01e436f80a91886227432c813b112e1bd400580068037004427383ed0162016c00d88231036209c04f8ab48037004400e88a70ee2006a00ec1a500e6009200ac3eb07ce004400a881b114e1dc43fd801b982e1dd40a04015817a02a409d80a50022139c178801500c21fac398872d104620a406485c1184e11346998593077a1adc25680710146306432c86e5010a1bb40838075102e09e408886f5048d0056052801109ce0054039805f100216e442f86bb0d7a1a9c37181bd0fee2f5c039833b0a5e0f843ff4015817a02a409d80a50022139c0f982f10076005440088070b82217c69986b7003601040de881f0af61fdc07d808904ee28a200dc5c700f215740be87f8802b07cc01d80bd015204ec052801109ce0bc406485e10b2617d42fd88c918321b9c2dc86e51a06005402081bd0af6225c13b8088802b02f403c8015037a22540264009803e00040048127009e029c00884e7006607fc00781d3011a01240028bd700ca007437380a910021afc00d4033824e013c053806700fa01ec01780a900ca0eec12f402f8022013c09d8025114e1dc43fd8775005e22b2012c01109ce00944008ab51009009600884e70192164c23f88c6803f0fac004c01f0002021c004806501dd0026004800d828a03ba004c033005a2d1402e800d006a0234007801109ce0bc40048077012e0cfc180809b062211e4029866b0cda35045ef80211a1e1e2401f88c88013003406680a9011a003c008802d025e04ac047800909ea0cfc01c8053004a008441d84cf100d009600884e705e2200446488c7068203242a380ed004a227202ec00d006a0234019808b0076097402e404d900209140264035812a01b40978034811b004425f849700422012007c00f0021021e0088067011a0d2c043805b012a03242c984bf114d007e062801f03fd00360068010803f171c0ef801f016903161a58d51016b171c0de855d0a6602d2061c1fb004503060398488806f34b40a0401d803a00da02bc23900ad01160228036813b027401b40478472011a05fc2390321006600c8036817708e46ae40b589e200da058ccf3006d02be6428036815708e40aa40a78c9e00da004c009159d026e0048b34812f0024599409580122cda048c1cf006d023e0048ad481170024525407780122ce2036c00914a101760048a528087002459d403980122b4201ac00915a5008e0fc80390046132c02182f302b607c4159829f0562002401a817a8087056c01182b104720acc14f83d080730344011c1f10086056c01c82f305f608e40f7829f081204240118d5901d5010e0ad803905f20bcc11c8199029e07bc14f822e807307c41f3815b04720fa417d82f303d211c414f833f0152013c03680e7046100d611c8217015100c60cb8428803b004400084e701920b943728643183204c4467400b842a0932004c0090062002c0e1803701ae2d242a2400b803a0024018803703f6002c0e180d70a8a00d40204031854e007600481c301e9003e3fd8021114d00363f580211045002622482f300120cbc0064009805a00341a481c306e6002c0198031039a003419a800f003a0cfc00481c306e607343128bdf0c5617a43118677171a2e3c5598b85138a) (q (ReplayFast.packedGroup 5 0x2041a9804f0ff500260018007100a0014008800109ce0bc4004804f010202a408487f907be159408e87fe801300140018007100a1464000880100221fec03f83530aa211d43f5813b05321ffc08580a8800f004400188010b820014004880701ba054c3fc812d000d00261f38005000620043fd807f000d000e00580090002013c0d2812701920044273802d01860cd40018005001a11346998593077a316c256806f0dfe1adc00f8c1904a60e0c19f86e519fa00ac0e088cf04e20a542068b84801b231c464808119fa02a2005c3e70013000c01680c3001a002c00482ab001d002e00482f5001a0004064801109ce0bc401680c30006002c0d4801318b6164c22683bd143607cc35b81b7095a04f460c81070172003c67e82df0152094c0a1876d0109003e02488ac8017032400884e705e2231c46488a7153633f416f86e70dbe02a412285fb027602e42f0810718f900260068001019200b40618003002200140048c5b0b26155c35e805f0dc633f400580a91156020440d400d800203240018011001a005c15a8014801b00b40618001000600340fa83eb001d0056464805f0b25003e2e380c9002206f429b800f0b260ef402f8cfd080e094c025400f9192229c41188dd19fa0b7c039804c8007000c01680c3001e013c00280e7015218c408480470b460f6c11a80ad03c20a2c05d400f8002003c0018005002a00640f980570542008200cc02d0186000c07a4015802a0042007c02d000604dc011800f05b202a400280e7009d003e002801903e60004001802d026e008c16c80a905ae171c17e819d056a00442dc800f01ce0e5441187310e5a068c01e40198002000c016813700460b6405482b50022001400980e71045000e008800109ce0bc400d81e10032013c002800305e60bdc01288c7003a02040a580a90ae20c8a012c1a50022139c696801e803b231c45d8081023a02a42b285711139006e00c8001009e000c1798011000a004c4638519052a010a00cc00500060bd4179801b03e6006415080210002032409e83e30039008645388ab06be224a00ec10705e200442dc83c108120ffc054813b003a0d4c4d788c2803b004400288c702c222ea00dc0010192000c1798011000a004c46388a70a32190c23a806303a622ec29483c68027032400940198006004400080158012003c677801d0911004e049802080070f9c1f580010006003e00884e7001d000e17982f7000a004c0fa855d0a6a148c29b81bd0192004427382f103e60bd416785b90aee00a4001813f01560f0420480a902760054411828510410056002849d0376225a009c3e7001b0fac006400f914e) (ReplayFast.packedGroup 0 0x2d0186000400188010022001400388050012201c67e80a90276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19535 : (runProg 6 (evenMask 217) (s19535,get4 s19535 0) p19535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z6572,Z1023,Z1023⟩,(R u110 (R u106 Z2380 106) 110),Z3417⟩,⟨⟨Z194,(R (R Z5328 u22 22) u86 86),Z194,Z194⟩,⟨Z1366,Z6831,Z1366,Z1366⟩,(R u49 Z2610 49),Z3651⟩,⟨⟨(R Z481 u42 42),(R (R Z5870 u112 112) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7120 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2914 49),Z3868⟩,⟨⟨(R u15 Z735 15),(R Z6164 u74 74),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,Z7640,Z1931,Z1931⟩,Z3195,(R (R Z4283 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4947 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1236,Z6704,Z1236,Z1236⟩,(R (R (R Z2475 u40 40) u44 44) u46 46),Z3467⟩,⟨⟨Z247,(R (R Z5361 u22 22) u86 86),Z247,Z247⟩,⟨(R u96 Z1426 96),(R Z6890 u74 74),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u84 Z2688 84),Z3706⟩,⟨⟨(R u79 Z555 79),Z5980,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,(R (R Z7171 u74 74) u122 122),Z1787,Z1787⟩,(R Z2991 u42 42),(R Z3980 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z6232 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R Z7696 u98 98) u122 122),Z1977,Z1977⟩,(R u127 Z3248 127),(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5052 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R Z6745 u74 74),Z1292,Z1292⟩,(R u113 Z2529 113),Z3525⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R (R Z5409 u22 22) u86 86) u120 120),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1470,(R (R Z7000 u98 98) u122 122),Z1470,Z1470⟩,(R u113 Z2745 113),Z3763⟩,⟨⟨(R u15 Z619 15),(R Z6028 u122 122),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z1850 104),(R Z7247 u122 122),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3068,(R (R Z4127 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6347 u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),(R (R Z7768 u98 98) u122 122),(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120)⟩,(R u63 Z3272 63),Z4452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5163,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1308,(R Z6783 u98 98),Z1308,Z1308⟩,(R u49 Z2547 49),Z3595⟩,⟨⟨Z406,(R Z5757 u112 112),Z406,Z406⟩,⟨Z1533,(R Z7070 u74 74),Z1533,Z1533⟩,(R u63 Z2808 63),Z3828⟩,⟨⟨Z682,(R Z6104 u74 74),Z682,Z682⟩,⟨Z1892,(R Z7450 u98 98),Z1892,Z1892⟩,(R u63 Z3125 63),(R (R Z4258 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z6500,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u108 (R u106 Z2271 106) 108),Z3341,(R (R Z4712 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4822 u72 72) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z6595,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,(R u110 (R u106 Z2392 106) 110),Z3437⟩,⟨⟨(R u1 Z206 1),(R (R Z5335 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1390 u95 95),(R Z6838 u122 122),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2635 113),Z3666⟩,⟨⟨(R u15 Z513 15),Z5906,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7128 u74 74) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2927 49),Z3880⟩,⟨⟨(R u79 Z742 79),Z6184,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z7646 u98 98) u105 105),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R Z3201 u46 46),(R (R (R Z4297 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4951 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1260,Z6715,Z1260,Z1260⟩,(R (R Z2479 u40 40) u44 44),Z3493⟩,⟨⟨Z260,(R (R (R Z5379 u22 22) u86 86) u120 120),Z260,Z260⟩,⟨(R u96 Z1432 96),(R Z6907 u98 98),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u49 Z2705 49),Z3721⟩,⟨⟨Z567,(R Z5991 u98 98),Z567,Z567⟩,⟨Z1796,Z7215,Z1796,Z1796⟩,(R u63 Z3025 63),(R Z4000 u72 72)⟩,⟨⟨(R u15 Z767 15),Z6252,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),Z7730,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3253 127),(R Z4324 u87 87)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R (R Z5073 u22 22) u86 86) u87 87),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1296,Z6753,Z1296,Z1296⟩,(R u113 Z2533 113),Z3540⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1495 u95 95),(R Z7040 u74 74),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2756,Z3771⟩,⟨⟨(R u15 Z632 15),Z6036,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z7290,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,Z3082,Z4140⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6452,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2104 u42 42),(R Z7816 u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3317,Z4572⟩⟩,⟨⟨⟨Z146,(R (R (R Z5314 u22 22) u86 86) u87 87),Z146,Z146⟩,⟨(R (R Z1337 u74 74) u122 122),Z6815,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,(R u49 Z2551 49),Z3620⟩,⟨⟨(R u1 Z415 1),Z5795,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1545,(R Z7096 u74 74),Z1545,Z1545⟩,(R u63 Z2820 63),Z3832⟩,⟨⟨(R Z695 u46 46),(R Z6121 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1897,(R Z7577 u122 122),Z1897,Z1897⟩,(R u63 Z3137 63),(R (R Z4264 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6536 u98 98),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u108 (R u106 Z2283 106) 108),Z3357,(R Z4733 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4920,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u87 87),(R Z6607 u105 105),(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2401,Z3455⟩,⟨⟨(R u65 Z221 65),(R (R Z5339 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1398,(R Z6845 u98 98),Z1398,Z1398⟩,Z2652,Z3680⟩,⟨⟨(R u15 Z524 15),Z5956,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1736 u42 42),(R (R Z7135 u74 74) u98 98),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2953 113),Z3885⟩,⟨⟨(R u79 Z747 79),(R Z6196 u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1953 104),Z7657,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u63 Z3233 63),(R (R (R Z4301 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4988 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1283,Z6728,Z1283,Z1283⟩,(R u49 Z2517 49),Z3500⟩,⟨⟨(R Z272 u22 22),(R (R (R Z5386 u22 22) u86 86) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6970 u122 122),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R u49 Z2717 49),Z3737⟩,⟨⟨(R Z587 u44 44),Z6000,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1815,Z7227,Z1815,Z1815⟩,(R u63 Z3037 63),(R (R Z4059 u22 22) u86 86)⟩,⟨⟨Z811,Z6264,Z811,Z811⟩,⟨(R u104 Z2010 104),(R (R Z7740 u98 98) u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3258 127),(R (R Z4359 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5078 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1300,Z6761,Z1300,Z1300⟩,(R u113 Z2537 113),Z3572⟩,⟨⟨(R u15 Z320 15),(R (R Z5427 u87 87) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1506,(R Z7044 u74 74),Z1506,Z1506⟩,Z2774,Z3794⟩,⟨⟨(R u79 Z646 79),(R Z6063 u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1873,(R Z7331 u122 122),Z1873,Z1873⟩,(R Z3095 u44 44),(R Z4176 u112 112)⟩,⟨⟨(R Z915 u86 86),Z6460,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2203,Z3321,Z4600⟩⟩,⟨⟨⟨Z154,(R (R (R Z5319 u22 22) u86 86) u87 87),Z154,Z154⟩,⟨Z1341,Z6820,Z1341,Z1341⟩,(R (R Z2593 u98 98) u122 122),Z3637⟩,⟨⟨(R u65 Z446 65),(R Z5813 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7108 u74 74) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2846 127),Z3848⟩,⟨⟨Z711,(R (R Z6132 u74 74) u98 98),Z711,Z711⟩,⟨Z1912,(R Z7594 u98 98),Z1912,Z1912⟩,(R u127 Z3154 127),(R (R Z4273 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z6547 u98 98) u105 105),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,Z2313,Z3378,(R (R Z4764 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4940 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R Z6663 u105 105),Z1148,Z1148⟩,(R u63 (R u15 Z2421 15) 63),Z3462⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1421 96),(R Z6855 u122 122),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R Z2670 u20 20),Z3697⟩,⟨⟨(R u79 Z544 79),Z5964,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1774,(R (R Z7144 u74 74) u122 122),Z1774,Z1774⟩,Z2978,Z3922⟩,⟨⟨(R u79 Z753 79),Z6204,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z7687 u122 122),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,(R u63 Z3238 63),(R (R Z4305 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5027,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z6736 u74 74),Z1288,Z1288⟩,(R u113 Z2525 113),Z3517⟩,⟨⟨(R Z295 u72 72),(R (R (R Z5394 u22 22) u86 86) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1452,Z6980,Z1452,Z1452⟩,(R u113 Z2732 113),Z3759⟩,⟨⟨(R u108 Z609 108),Z6020,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1822,Z7236,Z1822,Z1822⟩,(R u127 Z3051 127),Z4085⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6292 u122 122),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2078 u72 72) 104) u112 112),(R (R Z7756 u98 98) u105 105),(R (R u104 (R Z2078 u72 72) 104) u112 112),(R (R u104 (R Z2078 u72 72) 104) u112 112)⟩,(R u63 Z3266 63),(R Z4408 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5086 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R Z6769 u98 98),Z1304,Z1304⟩,(R u49 Z2543 49),Z3589⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5581 u112 112) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z7056 u74 74),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,(R (R Z2802 u86 86) u120 120),Z3814⟩,⟨⟨(R u79 Z658 79),(R Z6079 u105 105),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1881,Z7411,Z1881,Z1881⟩,(R u108 Z3114 108),(R (R (R Z4254 u22 22) u86 86) u87 87)⟩,⟨⟨(R Z940 u20 20),Z6488,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 Z2224 108),Z3326,Z4676⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1355,Z6827,Z1355,Z1355⟩,(R u49 Z2597 49),Z3644⟩,⟨⟨Z465,(R Z5853 u112 112),Z465,Z465⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z7116 u74 74),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R (R Z2883 u24 24) u40 40),Z3860⟩,⟨⟨(R u15 Z728 15),(R Z6140 u74 74),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,(R Z7611 u122 122),Z1922,Z1922⟩,Z3182,(R (R Z4277 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6563 u98 98),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R Z2319 u46 46),Z3395,(R (R (R Z4787 u22 22) u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z6579 u105 105),Z1038,Z1038⟩,(R u110 (R u106 Z2381 106) 110),Z3418⟩,⟨⟨(R u1 Z199 1),(R (R Z5330 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1369,(R Z6833 u105 105),Z1369,Z1369⟩,(R u113 Z2623 113),Z3661⟩,⟨⟨(R Z483 u42 42),(R Z5882 u74 74),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7125 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2920 49),Z3873⟩,⟨⟨(R u15 Z736 15),(R (R Z6168 u74 74) u122 122),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1934,(R Z7642 u122 122),Z1934,Z1934⟩,(R Z3198 u46 46),(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1242,(R Z6707 u122 122),Z1242,Z1242⟩,(R (R (R Z2476 u40 40) u44 44) u46 46),Z3488⟩,⟨⟨Z249,(R (R Z5373 u22 22) u86 86),Z249,Z249⟩,⟨(R u96 Z1427 96),(R (R Z6891 u74 74) u98 98),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u84 Z2693 84),Z3716⟩,⟨⟨(R u79 Z556 79),Z5981,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,(R (R Z7172 u74 74) u122 122),Z1788,Z1788⟩,Z3018,(R (R (R Z3986 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z762 15),Z6236,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,Z7702,Z1989,Z1989⟩,(R u127 Z3249 127),(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5053 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1293,(R (R Z6747 u74 74) u122 122),Z1293,Z1293⟩,(R u113 Z2530 113),Z3536⟩,⟨⟨Z300,(R (R Z5410 u22 22) u86 86),Z300,Z300⟩,⟨Z1471,Z7013,Z1471,Z1471⟩,Z2750,Z3764⟩,⟨⟨(R u15 Z621 15),(R Z6031 u74 74),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1851 104),(R Z7254 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3071,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨Z864,Z6404,Z864,Z864⟩,⟨Z2095,(R Z7795 u122 122),Z2095,Z2095⟩,(R u127 Z3291 127),(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5171,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1319,Z6806,Z1319,Z1319⟩,(R u49 Z2548 49),Z3596⟩,⟨⟨(R u1 Z408 1),Z5759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1538 96),(R (R Z7072 u74 74) u98 98),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u63 Z2811 63),Z3829⟩,⟨⟨Z688,(R Z6108 u74 74),Z688,Z688⟩,⟨Z1893,(R (R Z7452 u98 98) u122 122),Z1893,Z1893⟩,(R u63 Z3127 63),(R (R Z4259 u22 22) u86 86)⟩,⟨⟨(R u84 Z998 84),Z6524,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u108 (R u106 Z2272 106) 108),Z3351,(R Z4716 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4905 u22 22) u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1071 u86 86) u87 87),Z6596,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u110 (R u106 Z2393 106) 110),Z3451⟩,⟨⟨(R u1 Z207 1),(R (R (R Z5336 u22 22) u86 86) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1392 u95 95),(R Z6839 u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2636 113),Z3668⟩,⟨⟨(R u15 Z517 15),Z5918,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7129 u74 74) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2929 49),Z3881⟩,⟨⟨(R u79 Z743 79),Z6188,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7649 u98 98),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R Z3203 u46 46),(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4975 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1262,Z6719,Z1262,Z1262⟩,(R u49 Z2509 49),Z3495⟩,⟨⟨Z262,(R (R Z5380 u22 22) u86 86),Z262,Z262⟩,⟨(R u96 Z1433 96),Z6921,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u49 Z2706 49),Z3724⟩,⟨⟨Z573,(R Z5992 u98 98),Z573,Z573⟩,⟨Z1812,Z7216,Z1812,Z1812⟩,(R u63 Z3030 63),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z785 79),(R Z6255 u98 98),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),(R Z7731 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3254 127),(R Z4336 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5074 u22 22) u86 86),Z88,Z88⟩,⟨Z1297,(R Z6754 u98 98),Z1297,Z1297⟩,(R u113 Z2534 113),Z3542⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1496 u95 95),(R Z7041 u74 74),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2761,Z3773⟩,⟨⟨(R u15 Z633 15),Z6039,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z7292 u122 122),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z3086,Z4144⟩,⟨⟨(R Z888 u20 20),(R Z6453 u98 98),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2107 u42 42),(R Z7852 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3318,(R Z4573 u112 112)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5315 u22 22) u86 86) u87 87),Z148,Z148⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6817 u122 122),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u113 Z2568 113),Z3632⟩,⟨⟨(R u1 Z423 1),(R Z5803 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1551 u86 86),(R (R Z7097 u74 74) u98 98),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u63 Z2821 63),Z3842⟩,⟨⟨(R Z697 u46 46),(R Z6124 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1900,(R Z7587 u122 122),Z1900,Z1900⟩,(R u63 Z3140 63),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z6537 u98 98),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u108 (R u106 Z2284 106) 108),Z3359,(R (R (R Z4735 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,Z6619,Z1141,Z1141⟩,(R u63 (R u15 Z2411 15) 63),Z3456⟩,⟨⟨(R u65 Z225 65),(R (R Z5342 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,(R Z6846 u98 98),Z1404,Z1404⟩,Z2655,Z3684⟩,⟨⟨(R u15 Z531 15),(R Z5959 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u42 42),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2956 113),Z3886⟩,⟨⟨(R u79 Z748 79),Z6199,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1954 104),Z7658,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u63 Z3234 63),(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4993,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1285,(R Z6730 u122 122),Z1285,Z1285⟩,(R u49 Z2518 49),Z3501⟩,⟨⟨Z282,(R (R (R Z5387 u22 22) u86 86) u120 120),Z282,Z282⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z6972 u98 98),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R u49 Z2719 49),Z3739⟩,⟨⟨(R Z588 u44 44),(R Z6007 u105 105),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,(R Z7228 u98 98),Z1817,Z1817⟩,(R u127 Z3045 127),(R (R Z4060 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6272 u105 105),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R (R Z7742 u98 98) u105 105),Z2029,Z2029⟩,(R u127 (R Z3263 u95 95) 127),(R Z4368 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5082 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1301,(R Z6763 u122 122),Z1301,Z1301⟩,(R u113 Z2538 113),Z3575⟩,⟨⟨(R u79 Z341 79),(R (R Z5451 u87 87) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1507,(R Z7050 u74 74),Z1507,Z1507⟩,(R Z2776 u22 22),Z3799⟩,⟨⟨(R u79 Z647 79),(R Z6064 u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1874,(R Z7333 u98 98),Z1874,Z1874⟩,(R Z3096 u44 44),Z4182⟩,⟨⟨Z917,Z6464,Z917,Z917⟩,Z2204,Z3323,(R Z4605 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5321 u22 22) u86 86) u87 87),Z159,Z159⟩,⟨Z1343,Z6821,Z1343,Z1343⟩,Z2594,Z3639⟩,⟨⟨(R u65 Z449 65),Z5816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z7109 u74 74),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2860,Z3849⟩,⟨⟨(R u110 Z712 110),(R Z6135 u74 74),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1918,(R (R Z7596 u98 98) u122 122),Z1918,Z1918⟩,(R u127 Z3164 127),(R (R Z4274 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z6548 u98 98) u105 105),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,Z2314,Z3380,(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4942 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z6664 u105 105),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3463⟩,⟨⟨(R u65 Z237 65),(R (R Z5351 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1422 84),(R Z6882 u122 122),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2671 u20 20),Z3699⟩,⟨⟨(R u79 Z545 79),Z5967,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1783,(R Z7149 u74 74),Z1783,Z1783⟩,(R Z2986 u42 42),Z3938⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6212 u105 105),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z7688 u98 98),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,(R u63 Z3241 63),(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,(R Z6737 u74 74),Z1289,Z1289⟩,(R u113 Z2526 113),Z3519⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z5404 u22 22) u86 86) u112 112),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1456,(R Z6981 u122 122),Z1456,Z1456⟩,(R u113 Z2733 113),Z3760⟩,⟨⟨(R u108 Z611 108),Z6023,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1828,(R Z7237 u122 122),Z1828,Z1828⟩,(R u127 Z3056 127),Z4114⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6304,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R Z7757 u98 98) u105 105),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,(R u63 Z3267 63),Z4432⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5087 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1305,(R Z6773 u105 105),Z1305,Z1305⟩,(R u49 Z2544 49),Z3591⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5621 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 Z1527 96),(R Z7057 u74 74),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R Z2803 u86 86) u120 120),Z3817⟩,⟨⟨(R u79 Z660 79),Z6092,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,(R Z7422 u122 122),Z1885,Z1885⟩,(R u108 Z3117 108),(R (R (R Z4255 u22 22) u86 86) u87 87)⟩,⟨⟨(R Z941 u20 20),(R Z6492 u122 122),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2235,Z3327,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z5325 u22 22) u86 86) u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1356,(R Z6828 u122 122),Z1356,Z1356⟩,(R u49 Z2598 49),Z3645⟩,⟨⟨Z470,(R (R Z5857 u112 112) u120 120),Z470,Z470⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z7117 u74 74) u122 122),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R (R Z2884 u24 24) u40 40),Z3861⟩,⟨⟨(R u15 Z731 15),(R (R Z6147 u74 74) u105 105),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z7631 u122 122),Z1923,Z1923⟩,Z3186,(R (R Z4278 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6564 u98 98),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u110 Z2330 110),Z3397,(R (R (R Z4789 u22 22) u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),(R Z6580 u105 105),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u110 Z2384 110),Z3420⟩,⟨⟨(R u1 Z200 1),(R (R Z5331 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1388 u95 95),Z6836,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2624 113),Z3663⟩,⟨⟨(R Z484 u42 42),Z5886,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7126 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2921 49),Z3874⟩,⟨⟨(R u15 Z737 15),Z6172,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1943,(R Z7643 u98 98),Z1943,Z1943⟩,Z3199,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4949 u22 22) u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z6708 u122 122),Z1254,Z1254⟩,(R (R Z2477 u44 44) u46 46),Z3489⟩,⟨⟨Z256,(R (R Z5374 u22 22) u86 86),Z256,Z256⟩,⟨(R u84 Z1429 84),(R Z6898 u74 74),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2694 u120 120),Z3718⟩,⟨⟨(R u79 Z557 79),Z5984,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,Z7177,Z1789,Z1789⟩,(R u63 Z3019 63),(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z763 15),Z6244,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z7709,Z1990,Z1990⟩,(R u127 Z3250 127),(R Z4316 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5054 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1294,Z6748,Z1294,Z1294⟩,(R u113 Z2531 113),Z3538⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1478,(R Z7024 u105 105),Z1478,Z1478⟩,Z2753,Z3765⟩,⟨⟨(R u15 Z622 15),(R Z6032 u74 74),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 Z1852 108),(R Z7255 u98 98),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3073,(R Z4132 u87 87)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z6440,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2096,(R Z7805 u105 105),Z2096,Z2096⟩,(R u127 (R u96 Z3294 96) 127),Z4468⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5189 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1335 u74 74),(R Z6808 u98 98),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u49 Z2549 49),Z3603⟩,⟨⟨(R u1 Z411 1),(R Z5775 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1539 96),(R (R Z7081 u74 74) u122 122),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u63 Z2814 63),Z3830⟩,⟨⟨(R Z693 u46 46),(R Z6112 u74 74),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1894,Z7567,Z1894,Z1894⟩,(R u63 Z3128 63),(R (R Z4260 u22 22) u86 86)⟩,⟨⟨(R u84 Z999 84),(R Z6532 u122 122),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u108 Z2277 108),Z3352,(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4906 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z6599 u122 122),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R u110 Z2394 110),Z3452⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5337 u22 22) u86 86) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1394,(R Z6840 u98 98),Z1394,Z1394⟩,Z2645,Z3670⟩,⟨⟨(R u15 Z518 15),Z5942,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1733 u42 42),(R (R (R Z7131 u74 74) u98 98) u105 105),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2930 49),Z3883⟩,⟨⟨(R u79 Z744 79),Z6192,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z7650 u98 98),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u110 Z3223 110),(R (R (R Z4299 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4976 u120 120),Z35,Z35⟩,⟨Z1264,Z6720,Z1264,Z1264⟩,(R u49 Z2515 49),Z3496⟩,⟨⟨Z269,(R (R Z5381 u22 22) u86 86),Z269,Z269⟩,⟨(R u84 Z1434 84),Z6959,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u49 Z2707 49),Z3733⟩,⟨⟨Z576,Z5996,Z576,Z576⟩,⟨Z1813,(R Z7217 u98 98),Z1813,Z1813⟩,(R u63 Z3031 63),(R (R Z4057 u22 22) u86 86)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6256 u98 98),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2004 104),(R (R Z7735 u98 98) u105 105),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3255 127),(R (R Z4356 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5075 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1298,Z6755,Z1298,Z1298⟩,(R u113 Z2535 113),Z3553⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1497 u95 95),(R Z7042 u74 74),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2764,Z3774⟩,⟨⟨(R u15 Z634 15),Z6040,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1863 104),Z7320,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z3092 u44 44),Z4153⟩,⟨⟨(R Z889 u22 22),(R Z6455 u98 98),(R Z889 u22 22),(R Z889 u22 22)⟩,(R Z2108 u42 42),Z3319,Z4581⟩⟩,⟨⟨⟨Z150,(R (R (R Z5317 u22 22) u86 86) u87 87),Z150,Z150⟩,⟨(R (R Z1339 u74 74) u122 122),Z6818,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,(R u113 Z2571 113),Z3633⟩,⟨⟨(R u1 Z424 1),Z5805,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7106 u74 74) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2824 63),Z3843⟩,⟨⟨Z705,(R Z6128 u74 74),Z705,Z705⟩,⟨Z1901,(R Z7588 u98 98),Z1901,Z1901⟩,(R u127 Z3151 127),(R (R Z4267 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6539 u98 98),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R (R u108 Z2293 108) u112 112),Z3372,(R (R Z4747 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4938 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z6620,Z1142,Z1142⟩,(R u63 (R u15 Z2417 15) 63),Z3458⟩,⟨⟨(R u65 Z226 65),(R (R Z5346 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1410,(R (R Z6847 u98 98) u122 122),Z1410,Z1410⟩,Z2658,Z3686⟩,⟨⟨(R u79 Z539 79),(R Z5960 u74 74),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R (R Z7139 u74 74) u105 105),Z1765,Z1765⟩,Z2966,Z3902⟩,⟨⟨(R u79 Z750 79),Z6200,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 Z1958 110),Z7665,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u63 Z3235 63),(R (R (R Z4303 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5024,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1286,(R Z6731 u74 74),Z1286,Z1286⟩,(R u49 Z2520 49),Z3505⟩,⟨⟨Z291,(R (R Z5388 u22 22) u86 86),Z291,Z291⟩,⟨(R u96 Z1439 96),Z6974,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u113 Z2727 113),Z3756⟩,⟨⟨(R Z590 u44 44),(R Z6008 u105 105),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1818,Z7229,Z1818,Z1818⟩,(R u127 Z3049 127),Z4073⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6284,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2057 104),(R Z7745 u98 98),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3264,Z4372⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1302,Z6767,Z1302,Z1302⟩,(R u113 Z2540 113),Z3579⟩,⟨⟨Z354,(R Z5518 u120 120),Z354,Z354⟩,⟨Z1510,(R Z7051 u74 74),Z1510,Z1510⟩,(R Z2778 u22 22),Z3810⟩,⟨⟨(R u79 Z648 79),Z6067,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1879,Z7350,Z1879,Z1879⟩,(R Z3097 u44 44),Z4185⟩,⟨⟨Z935,(R Z6472 u105 105),Z935,Z935⟩,(R Z2212 u44 44),Z3324,Z4613⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5322 u22 22) u86 86) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1349,(R Z6823 u105 105),Z1349,Z1349⟩,(R u49 Z2595 49),Z3641⟩,⟨⟨Z460,(R Z5828 u112 112),Z460,Z460⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z7110 u74 74),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,Z2870,Z3854⟩,⟨⟨(R u110 Z717 110),(R Z6136 u74 74),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1919,Z7602,Z1919,Z1919⟩,(R u127 Z3166 127),(R (R Z4275 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z6559 u98 98),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R Z2316 u46 46),Z3392,(R (R (R Z4785 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4943 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z6667 u105 105),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3464⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1423,(R Z6884 u74 74),Z1423,Z1423⟩,(R Z2673 u20 20),Z3701⟩,⟨⟨(R u79 Z550 79),Z5968,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1785,(R (R Z7151 u74 74) u122 122),Z1785,Z1785⟩,(R Z2989 u42 42),Z3950⟩,⟨⟨Z758,Z6224,Z758,Z758⟩,⟨(R u104 Z1966 104),(R Z7694 u98 98),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u63 Z3242 63),(R (R Z4307 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5035,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,(R (R Z6738 u74 74) u98 98),Z1290,Z1290⟩,(R u113 Z2527 113),Z3521⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R (R Z5405 u22 22) u86 86) u120 120),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1464,Z6989,Z1464,Z1464⟩,(R u113 Z2739 113),Z3761⟩,⟨⟨(R Z612 u74 74),Z6024,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1834,(R Z7238 u98 98),Z1834,Z1834⟩,(R u127 Z3061 127),(R (R Z4125 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6311 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120),(R Z7766 u98 98),(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120)⟩,(R u63 Z3269 63),Z4436⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5111 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1306,(R Z6778 u122 122),Z1306,Z1306⟩,(R u49 Z2545 49),Z3593⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5639 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 Z1529 96),(R (R Z7058 u74 74) u98 98),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R Z2804 u86 86),Z3823⟩,⟨⟨Z671,Z6095,Z671,Z671⟩,⟨Z1886,(R Z7424 u98 98),Z1886,Z1886⟩,(R Z3119 u122 122),(R (R (R Z4256 u22 22) u86 86) u87 87)⟩,⟨⟨(R u84 Z951 84),(R Z6495 u98 98),(R u84 Z951 84),(R u84 Z951 84)⟩,(R Z2241 u105 105),Z3328,(R Z4693 u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5326 u22 22) u86 86) u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1361,(R Z6829 u98 98),Z1361,Z1361⟩,(R u49 Z2606 49),Z3647⟩,⟨⟨Z471,(R Z5859 u112 112),Z471,Z471⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z7118 u74 74) u98 98),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R (R Z2885 u24 24) u40 40),Z3863⟩,⟨⟨(R u15 Z732 15),(R (R Z6148 u74 74) u105 105),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1924,(R Z7632 u122 122),Z1924,Z1924⟩,Z3188,(R (R Z4279 u22 22) u86 86)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6567 u98 98) u122 122),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R Z2347 u105 105),Z3399,(R (R (R Z4790 u22 22) u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1048 u22 22),Z6592,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u110 (R u106 Z2391 106) 110),Z3434⟩,⟨⟨(R u1 Z201 1),(R (R Z5334 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1389 u95 95),Z6837,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2634 113),Z3665⟩,⟨⟨Z512,Z5890,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7127 u74 74) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2926 49),Z3875⟩,⟨⟨(R u15 Z741 15),Z6176,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z7644 u98 98),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R Z3200 u46 46),(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4950 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1259,(R Z6711 u122 122),Z1259,Z1259⟩,(R (R Z2478 u40 40) u46 46),Z3491⟩,⟨⟨Z258,(R (R (R Z5378 u22 22) u86 86) u112 112),Z258,Z258⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z6900 u74 74) u122 122),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,Z2700,Z3719⟩,⟨⟨Z565,Z5988,Z565,Z565⟩,⟨Z1791,Z7190,Z1791,Z1791⟩,(R u63 Z3024 63),(R Z3996 u72 72)⟩,⟨⟨(R u15 Z765 15),Z6248,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1993,(R Z7720 u105 105),Z1993,Z1993⟩,(R u127 Z3251 127),(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1295,Z6752,Z1295,Z1295⟩,(R u113 Z2532 113),Z3539⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1494 u95 95),(R Z7035 u122 122),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2755,Z3769⟩,⟨⟨(R u15 Z630 15),Z6035,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 Z1853 108),(R (R Z7256 u98 98) u122 122),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3080,Z4136⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z6448 u122 122),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2099,Z7815,Z2099,Z2099⟩,(R u127 (R u96 Z3297 96) 127),Z4553⟩⟩,⟨⟨⟨Z141,(R (R (R Z5313 u22 22) u86 86) u87 87),Z141,Z141⟩,⟨(R Z1336 u122 122),Z6809,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u49 Z2550 49),Z3613⟩,⟨⟨(R u1 Z414 1),(R Z5792 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1542 96),(R Z7095 u74 74),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u63 Z2815 63),Z3831⟩,⟨⟨(R Z694 u46 46),(R Z6120 u74 74),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1896,(R Z7568 u98 98),Z1896,Z1896⟩,(R u63 Z3136 63),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u84 Z1000 84),(R Z6535 u98 98),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u108 (R u106 Z2282 106) 108),Z3353,(R Z4728 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4912,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u86 86),(R Z6600 u122 122),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R u110 Z2398 110) u112 112),Z3454⟩,⟨⟨(R u1 Z213 1),(R (R Z5338 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1397,(R (R Z6842 u98 98) u105 105),Z1397,Z1397⟩,Z2647,Z3672⟩,⟨⟨(R u15 Z519 15),Z5955,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1735,(R (R Z7134 u74 74) u98 98),Z1735,Z1735⟩,(R u49 Z2932 49),Z3884⟩,⟨⟨(R u79 Z746 79),(R Z6195 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R (R Z7651 u98 98) u122 122),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R Z3225 u122 122),(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4987 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,(R Z6721 u98 98),Z1282,Z1282⟩,(R u49 Z2516 49),Z3498⟩,⟨⟨(R Z270 u22 22),(R (R Z5382 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1435 84),Z6960,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u49 Z2712 49),Z3735⟩,⟨⟨Z579,Z5999,Z579,Z579⟩,⟨Z1814,(R Z7226 u122 122),Z1814,Z1814⟩,(R u63 Z3036 63),(R (R Z4058 u22 22) u86 86)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6260,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2007 104),(R Z7738 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3257 127),(R (R Z4357 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5076 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1299,(R Z6758 u105 105),Z1299,Z1299⟩,(R u113 Z2536 113),Z3559⟩,⟨⟨(R u15 Z318 15),(R (R Z5417 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1500,(R (R Z7043 u74 74) u98 98),Z1500,Z1500⟩,Z2767,Z3793⟩,⟨⟨(R u79 Z645 79),Z6056,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,Z7321,Z1871,Z1871⟩,(R Z3094 u44 44),Z4168⟩,⟨⟨(R u84 Z904 84),(R Z6456 u98 98),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2189,Z3320,Z4589⟩⟩,⟨⟨⟨Z152,(R (R (R Z5318 u22 22) u86 86) u87 87),Z152,Z152⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z6819 u98 98),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,(R u113 Z2574 113),Z3635⟩,⟨⟨(R u1 Z426 1),(R Z5812 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7107 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2826 63),Z3847⟩,⟨⟨(R u110 Z706 110),(R (R Z6131 u74 74) u98 98),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1911,(R Z7589 u98 98),Z1911,Z1911⟩,(R u127 Z3152 127),(R (R Z4268 u22 22) u86 86)⟩,⟨⟨(R u84 Z1004 84),(R Z6540 u98 98),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2312,Z3375,(R (R (R Z4752 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4939 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,(R Z6627 u122 122),Z1145,Z1145⟩,(R u63 (R u15 Z2420 15) 63),Z3460⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z6850 u105 105),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,Z2664,Z3688⟩,⟨⟨(R u79 Z543 79),Z5963,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1770,(R Z7142 u74 74),Z1770,Z1770⟩,Z2976,(R (R Z3911 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),Z6203,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z1959 110),Z7685,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u63 Z3237 63),(R (R (R Z4304 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5025 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,(R Z6732 u74 74),Z1287,Z1287⟩,(R u49 Z2524 49),Z3506⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z5393 u22 22) u86 86) u112 112),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1447,Z6979,Z1447,Z1447⟩,(R u113 Z2731 113),Z3758⟩,⟨⟨(R u108 Z600 108),Z6019,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1821,Z7235,Z1821,Z1821⟩,(R u127 Z3050 127),Z4075⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6288,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R Z7747 u98 98) u122 122),(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120)⟩,(R u63 Z3265 63),Z4404⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1303,Z6768,Z1303,Z1303⟩,(R u49 Z2542 49),Z3582⟩,⟨⟨Z364,(R Z5555 u112 112),Z364,Z364⟩,⟨Z1519,(R (R Z7052 u74 74) u122 122),Z1519,Z1519⟩,(R (R Z2801 u86 86) u120 120),Z3813⟩,⟨⟨(R u79 Z656 79),Z6071,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1880,(R Z7354 u98 98),Z1880,Z1880⟩,(R u108 Z3105 108),(R (R (R Z4253 u22 22) u86 86) u87 87)⟩,⟨⟨Z937,Z6484,Z937,Z937⟩,(R Z2214 u44 44),Z3325,Z4617⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5323 u22 22) u86 86) u87 87) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1350,Z6826,Z1350,Z1350⟩,(R u49 Z2596 49),Z3642⟩,⟨⟨Z462,Z5837,Z462,Z462⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z7115 u74 74),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R (R Z2882 u24 24) u40 40),Z3858⟩,⟨⟨(R Z718 u74 74),(R Z6139 u74 74),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1920,(R Z7604 u122 122),Z1920,Z1920⟩,Z3177,(R (R Z4276 u22 22) u86 86)⟩,⟨⟨(R u84 Z1010 84),(R Z6560 u98 98),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2318 u46 46),Z3394,(R (R (R Z4786 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4946 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z6703,Z1235,Z1235⟩,(R u127 (R u79 Z2447 79) 127),Z3465⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z6889 u74 74),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u84 Z2682 84),Z3703⟩,⟨⟨(R u79 Z551 79),Z5979,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,(R Z7170 u74 74),Z1786,Z1786⟩,(R Z2990 u42 42),Z3954⟩,⟨⟨(R u15 Z759 15),(R Z6231 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z1970 110),(R Z7695 u98 98),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u63 Z3247 63),(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,(R Z6739 u74 74),Z1291,Z1291⟩,(R u113 Z2528 113),Z3524⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1465,(R Z6998 u98 98),Z1465,Z1465⟩,(R u113 Z2744 113),Z3762⟩,⟨⟨Z618,(R Z6027 u122 122),Z618,Z618⟩,⟨(R u108 (R u104 Z1849 104) 108),Z7245,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u127 Z3063 127),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6340,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R (R Z7767 u98 98) u122 122),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120)⟩,(R u63 Z3270 63),Z4448⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5161 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z6781,Z1307,Z1307⟩,(R u49 Z2546 49),Z3594⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5650 u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1530 96),(R (R Z7067 u74 74) u122 122),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2805 u86 86) u120 120),Z3826⟩,⟨⟨Z676,(R Z6099 u122 122),Z676,Z676⟩,⟨Z1891,(R Z7433 u122 122),Z1891,Z1891⟩,Z3124,(R (R Z4257 u22 22) u86 86)⟩,⟨⟨(R Z969 u87 87),Z6499,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u108 (R u106 Z2270 106) 108),Z3335,Z4708⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5327 u22 22) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1364,Z6830,Z1364,Z1364⟩,(R u49 Z2609 49),Z3649⟩,⟨⟨Z476,Z5868,Z476,Z476⟩,⟨Z1659,(R Z7119 u74 74),Z1659,Z1659⟩,Z2912,Z3866⟩,⟨⟨(R u15 Z733 15),(R Z6160 u74 74),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1930,(R Z7633 u98 98),Z1930,Z1930⟩,Z3192,(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R u84 Z1020 84),(R (R Z6568 u98 98) u122 122),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u110 (R u106 Z2379 106) 110),Z3412,(R (R (R Z4793 u22 22) u72 72) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19535 ok19535)
