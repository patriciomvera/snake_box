import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s34040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 6936741473815424745508) (lf 57349)) (node (lf 6509830173) (lf 963877534721294388) (lf 6509830173) (lf 6509830173)) (node (lf 1581247) (lf 136351656640566) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 1044912086343999500) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268778629) (lf 3211591) (lf 1062940779310055462) (lf 10268778629)) (node (lf 1908921) (lf 5756068777307456864272) (lf 1908921) (lf 1908921)) (node (lf 120410416439435) (lf 8265060175009817395246) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 1044957720505810986) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 3178869) (lf 8707755018878469062716) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 7084333434206809341976) (lf 64325255864371) (lf 64325255864371)) (node (lf 63227757748243) (lf 918844288031883328) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306077753) (lf 129757338239044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805780617) (lf 981891931351760920) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 7600842270470639566876) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088922144) (lf 9150666047623862812768) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 1062924286098440200) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3195179) (lf 7453313358275015016484) (lf 1597575)) (node (lf 8265006124671490523280) (lf 918841538850160698) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 565315) (lf 119859653066816) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1004403882979688484) (lf 16712016073) (lf 16712016073))) (node (node (lf 13624254603) (lf 3539279) (lf 828760192534904882) (lf 13624254603)) (node (lf 1053937981793255562) (lf 112159850332176) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480331) (lf 9297996781644673400884) (lf 15906480331) (lf 15906480331)) (node (lf 16175177961) (lf 1044940128856637490) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422773267) (lf 3473789) (lf 111056177938500) (lf 3422773267)) (node (lf 12685090997) (lf 9150404799263056248856) (lf 12685090997) (lf 12685090997)) (node (lf 135254830145686) (lf 9150593972437638709312) (lf 135254830145686) (lf 135254830145686)) (node (lf 8255332443) (lf 111058459811914) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 14698373275) (lf 14698373275)) (node (lf 67623924883483) (lf 918844285615964188) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 860285394489851912) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 747674508521160716) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1155205) (lf 3424565) (lf 90167738662948) (lf 1155205)) (node (lf 12148056197) (lf 927853686511222860) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 131955086458956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 105014367256612) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479126669) (lf 3539291) (lf 97864320057394) (lf 112710479126669)) (node (lf 1433745) (lf 1117002668415320080) (lf 1433745) (lf 1433745)) (node (lf 13893198023) (lf 8265060178308352278580) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 1062954527768805432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147957893) (lf 878300893047848976) (lf 1062977063193772136) (lf 12147957893)) (node (lf 135802102669491) (lf 1117002668952191000) (lf 135802102669491) (lf 135802102669491)) (node (lf 14698504347) (lf 1135030264822464608) (lf 14698504347) (lf 14698504347)) (node (lf 68727732019261) (lf 6051162634893771505672) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319069) (lf 13087801408) (lf 1319069) (lf 1319069)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1044957718224109576) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 846753700323491852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 801731997700866086) (lf 11208417415)) (node (lf 1368229) (lf 1008923977362178134) (lf 1368229) (lf 1368229)) (node (lf 13490512009) (lf 131956428636256) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091597) (lf 1004413778718703654) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956875) (lf 3260777) (lf 101162854940728) (lf 9731956875)) (node (lf 92484965266054652776169490) (lf 9150287705672744402968) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16174915785) (lf 918844287360794678) (lf 16174915785) (lf 16174915785)) (node (lf 16712130791) (lf 122608163913788) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 10200834072) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023605) (lf 9298275989428408090648) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980385949) (lf 8043744299713359953998) (lf 16980385949) (lf 16980385949)) (node (lf 1056863) (lf 6789203534629336137736) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 139100906021045) (lf 112162266251316) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449927751) (lf 860288693293219852) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 909804096046317580) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3178789) (lf 8560054952304818077732) (lf 90119)) (node (lf 4362346513) (lf 878304194132918326) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 1062972117002059788) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13490069641) (lf 3342663) (lf 801734199945347114) (lf 13490069641)) (node (lf 1400875) (lf 8264825971336519286800) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9298122879135705120814) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 93466273767466) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3309941) (lf 8707773033276978577468) (lf 1187983)) (node (lf 33538930286629) (lf 9297942723055982067736) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 1135017070146060352) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 1004413780866187334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 900818891990007836) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 122606687084582) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 6567779557548658819084) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3359023) (lf 828752499174735908) (lf 1335443)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 90166329376804) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3277139) (lf 8707691962986127622194) (lf 13624369291)) (node (lf 25841409253391) (lf 123154966773776) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 7896071253637961613364) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974505) (lf 97864320278578) (lf 1974505) (lf 1974505))) (node (node (lf 1237139) (lf 3383707) (lf 7785300036) (lf 1237139)) (node (lf 1499191) (lf 900825488791437336) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 1008918480139583564) (lf 8120885273) (lf 8120885273)) (node (lf 16980599019) (lf 129749620613202) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478020867438799962124) (lf 1135014318951071772) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399648923) (lf 7896125283639350624284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1004406080123928584) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 6789203536828359393292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 891802893958037540) (lf 1006706695)) (node (lf 30239724199943) (lf 981896882039767116) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007486189767) (lf 119860592590926) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 1004396186532397094) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379338) (lf 3473761) (lf 1044932977870307378) (lf 918820095555379338)) (node (lf 1974465) (lf 8265105194513416765456) (lf 1974465) (lf 1974465)) (node (lf 13893165199) (lf 8855364995867386429492) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 122607895478328) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1482909) (lf 918841536031588368) (lf 1482909) (lf 1482909)) (node (lf 9076653869361651925158) (lf 7896134288639582126104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101288653) (lf 8043708269816829296716) (lf 15101288653) (lf 15101288653)) (node (lf 14020102025499227619388) (lf 7453115184498247565320) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861581) (lf 13691543628) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504349) (lf 112161863598126) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 105012488208392) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8560136003903971360780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3440961) (lf 8707691956389057855526) (lf 1122313)) (node (lf 1515687) (lf 1008926169741606947) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416012) (lf 1062954526560845862) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13892706443) (lf 3195245) (lf 909828285302128696) (lf 13892706443)) (node (lf 102816619602099) (lf 100065759117336) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174915729) (lf 8265105215404137693238) (lf 16174915729) (lf 16174915729)) (node (lf 16577880247) (lf 111063492804676) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289750364184) (lf 102265050841116) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980222109) (lf 9150593980134220103758) (lf 16980222109) (lf 16980222109)) (node (lf 974959) (lf 6936804508817045258248) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 109964250431534) (lf 1269903) (lf 1269903)) (node (lf 139100905971869) (lf 123157382692916) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 1004406080392364044) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 1062926485121810444) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 7305712384087305895972) (lf 1106053)) (node (lf 10805813393) (lf 918841538581725238) (lf 10805813393) (lf 10805813393)) (node (lf 11806492703664705601568) (lf 123157785346106) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016103) (lf 860278799299035172) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812045835) (lf 3260747) (lf 828755795427917866) (lf 1812045835)) (node (lf 10994736881380117200906) (lf 900805697044971536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 1004406082942500914) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3424633) (lf 8707908141265799938108) (lf 10805715085)) (node (lf 11363464596172608782372) (lf 7896017195049270280216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7986667591) (lf 9150503900445091135552) (lf 7986667591) (lf 7986667591)) (node (lf 140754200477880) (lf 1062972120894373958) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3959644179) (lf 13087506460) (lf 3959644179) (lf 3959644179)) (node (lf 136902151184537) (lf 8855247889082935050268) (lf 136902151184537) (lf 136902151184537)) (node (lf 843843) (lf 860264503768612872) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 7305649320498383061004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 8560136017098110894116) (lf 2483101701)) (node (lf 1400995) (lf 112163609403468) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 14631370842) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266859) (lf 909832139095752740) (lf 8255266859) (lf 8255266859))) (node (node (lf 15944059559947) (lf 3211609) (lf 8560136024794692288562) (lf 15944059559947)) (node (lf 11745452199) (lf 900815592649768976) (lf 11745452199) (lf 11745452199)) (node (lf 15906480269) (lf 9298023803242437673012) (lf 15906480269) (lf 15906480269)) (node (lf 7852679219) (lf 105015709040696) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3506559) (lf 8707773038774536716358) (lf 12013756563)) (node (lf 30239992635415) (lf 8043645190834743672856) (lf 30239992635415) (lf 30239992635415)) (node (lf 189124053745688) (lf 963883583377424462) (lf 189124053745688) (lf 189124053745688)) (node (lf 16846315707) (lf 1062977068226936936) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279055281468424204) (lf 12080021539) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 102816351084699) (lf 7896134290838605381660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1004411577682149384) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 6936804511016068513804) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764917767) (lf 3277113) (lf 1062939679261343780) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 1135019269370642508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 1004403883113906214) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1140973579) (lf 3162467) (lf 8560136028093227171896) (lf 1140973579)) (node (lf 1466419) (lf 9150593946049359642640) (lf 1466419) (lf 1466419)) (node (lf 16174932173) (lf 8265123228703135580212) (lf 16174932173) (lf 16174932173)) (node (lf 2023543) (lf 891816085010505788) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 981874338628845584) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 8265105198911463276568) (lf 1515577) (lf 1515577)) (node (lf 1794205) (lf 8265105227498765598796) (lf 1794205) (lf 1794205)) (node (lf 16980599021) (lf 6789140484234552836104) (lf 16980599021) (lf 16980599021))) (node (node (lf 221207) (lf 14631067738) (lf 221207) (lf 221207)) (node (lf 68723839311925) (lf 123156980039726) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 738667311078342668) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 909804095509397516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 8707709970787567370278) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 1135026965952036954) (lf 15637880999) (lf 15637880999)) (node (lf 50033081278475) (lf 8264952088618760306734) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 1004403883382341674) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 891816085010546748) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 112160387203096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080987069697327304) (lf 918844287629230138) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9150697582724241866934) (lf 12818464836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026202252887867526) (lf 864780748853870616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 113260167282716) (lf 101717107974297) (lf 101717107974297)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 828737106011947016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 981891932828155950) (lf 1564823) (lf 1564823)) (node (lf 1135012671898730652) (lf 102266795671606) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047)) (node (lf 3391763) (lf 1062926485658894348) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 801730901410463780) (lf 1597573)) (node (lf 15100813465) (lf 1080971125167358006) (lf 15100813465) (lf 15100813465)) (node (lf 17248559293) (lf 13423345728) (lf 17248559293) (lf 17248559293)) (node (lf 15638241481) (lf 860285396368900132) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 3359055) (lf 93466273546282) (lf 5033517067)) (node (lf 129204361715851) (lf 100065222246416) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551661581) (lf 8264961099116549947444) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200706664) (lf 122607492431922) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1319057) (lf 3375485) (lf 108857154650180) (lf 1319057)) (node (lf 12416622771) (lf 7084369463003828371480) (lf 12416622771) (lf 12416622771)) (node (lf 47834326425623) (lf 8265105220901695832128) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 122609103159370) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 918823944650850332) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 900825489059872796) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 738665112055087112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 8707601870102859120652) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 909817289648930852) (lf 4630814725)) (node (lf 1315106070263537698) (lf 123158725681248) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 56630687948871) (lf 16913072252) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1044940127917113380) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 909824986230325298) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 8264952072126085890064) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556239) (lf 1008916279774150708) (lf 61028197556239) (lf 61028197556239)) (node (lf 7718199347) (lf 1004413779926663224) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286291) (lf 734172510832263184) (lf 1062960569982271562) (lf 1286291)) (node (lf 93696104730989123407855638) (lf 918844285347528728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287405265141786) (lf 1117010368754810966) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9298289549712696230074) (lf 127558315049064) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286299) (lf 12214362166) (lf 1286299) (lf 1286299)) (node (lf 9224227824150620029098) (lf 9150593952646429409308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 74773166702600) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 828739302753501196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 1062939679798427684) (lf 11208302727)) (node (lf 12282290311) (lf 1080977173353726030) (lf 12282290311) (lf 12282290311)) (node (lf 8486430125394151096454) (lf 138552827412566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 105014501081126) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154239499) (lf 3309923) (lf 909828284765208632) (lf 3154239499)) (node (lf 63225878454323) (lf 7084252369413516525592) (lf 63225878454323) (lf 63225878454323)) (node (lf 13893181585) (lf 7527136373262611120182) (lf 13893181585) (lf 13893181585)) (node (lf 7986798647) (lf 1044940129527726140) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 1116999919636250640) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558553) (lf 9150566928849641881624) (lf 35737953558553) (lf 35737953558553)) (node (lf 2072801) (lf 9298140910026889052236) (lf 2072801) (lf 2072801)) (node (lf 16980484285) (lf 738665113464373256) (lf 16980484285) (lf 16980484285))) (node (node (lf 778255) (lf 15033983072) (lf 778255) (lf 778255)) (node (lf 106115557187765) (lf 100067638165556) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449944167) (lf 765688908842614796) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 76973599129612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188963496839159812) (lf 3260741) (lf 1044926379994939430) (lf 1188963496839159812)) (node (lf 12416491657) (lf 1135030264486920288) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233316286277107722) (lf 9298023799943902789678) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 122606955561002) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 1062952873400762428) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 123155503644696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069697294480) (lf 9150548933142830039098) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528440295481) (lf 127550328922180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410057) (lf 918841536568459288) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184567) (lf 131951865233436) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 9298276023513268551766) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8707709954294892953608) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 109964250480692) (lf 1318945) (lf 1318945)) (node (lf 532543) (lf 113261912113206) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1004413776973873164) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 6936723459416915230756) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 765702101170208804) (lf 90117)) (node (lf 2214797329) (lf 981891933230809140) (lf 2214797329) (lf 2214797329)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 1044957718492545036) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13490004101) (lf 3227975) (lf 6789203553321033809962) (lf 13490004101)) (node (lf 1908873) (lf 83572547584016) (lf 1908873) (lf 1908873)) (node (lf 129206509461643) (lf 8855355985369596788782) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1062954526829281322) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971768328) (lf 3195253) (lf 891816088097570876) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 7895990173451506008088) (lf 33538661834789) (lf 33538661834789)) (node (lf 12470512453668972421186) (lf 963880284305670208) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121131065) (lf 12818743364) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 106115288703129) (lf 7895990175650529263644) (lf 106115288703129) (lf 106115288703129)) (node (lf 2105569) (lf 105012488036360) (lf 2105569) (lf 2105569)) (node (lf 2056383) (lf 74774575874056) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3244331) (lf 828752496893034532) (lf 1204363)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 860290893927120932) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3162451) (lf 7305739413381651562546) (lf 11476787339)) (node (lf 1053944578863022218) (lf 113259361976336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980237) (lf 900825490670485556) (lf 13758980237) (lf 13758980237)) (node (lf 16175177961) (lf 1044957721042681906) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570256915) (lf 3506557) (lf 1044946171204288580) (lf 5570256915)) (node (lf 12416622757) (lf 7084387477402337886232) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568553853078) (lf 9298167925027583557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 122609103437898) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 1008913529384468508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 1008916278163537948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1004400582565707784) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 8707610877302113878028) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 7453376408669798318116) (lf 11074117765)) (node (lf 15369412773) (lf 963882476215304227) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 136353133035596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 90167738884132) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3318163) (lf 891810590539431986) (lf 702640716170477700)) (node (lf 1974447) (lf 7896125277042280857616) (lf 1974447) (lf 1974447)) (node (lf 16040714443) (lf 8855355988668131672116) (lf 16040714443) (lf 16040714443)) (node (lf 66528306044981) (lf 1062972119954849848) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1253509) (lf 878301992559493136) (lf 1253509) (lf 1253509)) (node (lf 135801968418983) (lf 7896125281440327368728) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846119067) (lf 1117024662405972080) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366077) (lf 6789032397843495747592) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861581) (lf 1638563) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026805) (lf 102266258800686) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 1062954524547579912) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7305757406889440149516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 801732000922091558) (lf 13355901063)) (node (lf 12416508069) (lf 1080981571400237142) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 136354475212896) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167116) (lf 122606687240230) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956871) (lf 3309929) (lf 7453376419664914595896) (lf 9731956871)) (node (lf 92487031319406406334308386) (lf 9297861658262689251352) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758963857) (lf 1117002670965456950) (lf 13758963857) (lf 13758963857)) (node (lf 16712130775) (lf 108864469516356) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 66524279119897) (lf 95667980976156) (lf 66524279119897) (lf 66524279119897)) (node (lf 2072781) (lf 8265105228598277226574) (lf 2072781) (lf 2072781)) (node (lf 1007735) (lf 6936777487219280986120) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 16912769148) (lf 1564833) (lf 1564833)) (node (lf 106115557138589) (lf 113261777895476) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927719) (lf 828739303625916428) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 6789203550022498926628) (lf 155655)) (node (lf 6509830161) (lf 864791194952532022) (lf 6509830161) (lf 6509830161)) (node (lf 11806208975238779568160) (lf 113262180548666) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098150) (lf 105012756643852) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13490135177) (lf 3162443) (lf 6936804527508742930474) (lf 13490135177)) (node (lf 58827831894059) (lf 9150269686876188377104) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 9150593962542034059310) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 122606955954218) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3252619) (lf 909830486607085628) (lf 88520417976457)) (node (lf 64325524332597) (lf 6715425574329711493144) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 7896125303430559924288) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 108858027163718) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378259) (lf 1135014318682636312) (lf 1946378259) (lf 1946378259)) (node (lf 136901614280857) (lf 7527082315773431414812) (lf 136901614280857) (lf 136901614280857)) (node (lf 942181) (lf 12818571332) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 6789140486433576091660) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3408175) (lf 846766894463025188) (lf 1597587)) (node (lf 417827) (lf 1116999922454822970) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 13691846732) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 122606552907812) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3293523) (lf 828760195756130354) (lf 13624500363)) (node (lf 61026049810471) (lf 131951059927056) (lf 61026049810471) (lf 61026049810471)) (node (lf 1941709) (lf 8265006135112823734324) (lf 1941709) (lf 1941709)) (node (lf 2105585) (lf 122607492825138) (lf 2105585) (lf 2105585))) (node (node (lf 1269907) (lf 3408255) (lf 1062977062656868420) (lf 1269907)) (node (lf 31339772796967) (lf 7527136356769936703512) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967193) (lf 1080976074177642572) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 129757338239058) (lf 16980599003) (lf 16980599003))) (node (node (lf 1279039888305635340) (lf 11677319203) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 138001394393267) (lf 8265060165114212745244) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 105012487815176) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 6936777489418304241676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 909817290185850916) (lf 1543577607)) (node (lf 56628540203047) (lf 1008918479804039244) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986823) (lf 123159127523406) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930667) (lf 860285396503117862) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918820095354028164) (lf 3490145) (lf 1062947376379822130) (lf 918820095354028164)) (node (lf 1974417) (lf 9150548910053085855760) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 8043744285419708792884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 105015977476156) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1482885) (lf 927831143100301328) (lf 1482885) (lf 1482885)) (node (lf 9076653869361651925142) (lf 8265069170114444247064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386011) (lf 8265069198701746569292) (lf 16980386011) (lf 16980386011)) (node (lf 14020102025499227553852) (lf 8707493781512778776584) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270363) (lf 13825761358) (lf 270363) (lf 270363)) (node (lf 68723570860085) (lf 113261375242286) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 74774576095240) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8707709956493916209164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 846767993974652966) (lf 13745036271623)) (node (lf 1368201) (lf 1008926176385433690) (lf 1368201) (lf 1368201)) (node (lf 50033081294923) (lf 138555109113976) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135037413930598604) (lf 1062972118746890278) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222791) (lf 3244397) (lf 8707773031077955321912) (lf 11745222791)) (node (lf 100617462112403) (lf 102264782405656) (lf 100617462112403) (lf 100617462112403)) (node (lf 16175079625) (lf 9150548930943806783542) (lf 16175079625) (lf 16175079625)) (node (lf 16577781975) (lf 111057050353732) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242387992) (lf 105563585773596) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1135030266031079580) (lf 8265123247394833252438) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 974943) (lf 828737102790721544) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 918841538044854318) (lf 1564827) (lf 1564827)) (node (lf 864795044787683484) (lf 131953475846196) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040927463) (lf 105012756250636) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 76973599244300) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 7453286336677250744356) (lf 1138821)) (node (lf 12953329821) (lf 963877534855512118) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705568800) (lf 131953878499386) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257865) (lf 1004393987374891044) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 3293515) (lf 828755797709619242) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 8264843985735028801552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 7084369478396991160372) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 97861098790962) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715085) (lf 3449251) (lf 1044938475428446268) (lf 10805715085)) (node (lf 11363716799950966136882) (lf 8264952076524132401176) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839052823) (lf 9298077853035035983936) (lf 5839052823) (lf 5839052823)) (node (lf 136905708339384) (lf 108859436556358) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6107389979) (lf 878300893853155356) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 9297969746852769595420) (lf 16711622809) (lf 16711622809)) (node (lf 843811) (lf 630578720997998600) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 7453223273088327909388) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 8707709969688055742500) (lf 4630585349)) (node (lf 1466531) (lf 113263121031246) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 15034024032) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 1004413778584485924) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3277145) (lf 8707709977384637136946) (lf 15944059559941)) (node (lf 11745452175) (lf 7895990169053459496976) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 918844287226576948) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 101161445654584) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537345171) (lf 3539327) (lf 909835984165224518) (lf 10537345171)) (node (lf 65424633258023) (lf 8265006119719660945432) (lf 65424633258023) (lf 65424633258023)) (node (lf 189124053827608) (lf 1008919579651211342) (lf 189124053827608) (lf 189124053827608)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203))) (node (node (lf 1279055281669775372) (lf 12080930868) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 909832137216704520) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 828739301813977100) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3309881) (lf 90167738777636) (lf 4765048839)) (node (lf 12282355879) (lf 963883583041880142) (lf 12282355879) (lf 12282355879)) (node (lf 118211393151111) (lf 123159664394326) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 846767993639108646) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973575) (lf 3195235) (lf 8707709980683172020280) (lf 1140973575)) (node (lf 32439284441139) (lf 85772107743256) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214353) (lf 8855419039062914973748) (lf 13893214353) (lf 13893214353)) (node (lf 8121147479) (lf 1004411581171810364) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 981891930814890000) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558581) (lf 9150548914451132366872) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698520733) (lf 9150548943038434689100) (lf 14698520733) (lf 14698520733)) (node (lf 16980598973) (lf 6936714436824497684488) (lf 16980598973) (lf 16980598973))) (node (node (lf 221199) (lf 15033172003) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 131953073193006) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 1004392886252634124) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 76971317428236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 846767997195878438) (lf 1188959098322862084)) (node (lf 1515685) (lf 1080987068958376032) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385855918146) (lf 8264961095818015064110) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 1004406082405629994) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3375473) (lf 909830483788464188) (lf 1187857)) (node (lf 8929061901273753084066) (lf 113259898847256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008919579920498832) (lf 7896125300132025040954) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 6376013892) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 117658213859356) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 8855446079352376918102) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 846751501300236296) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 1008913530592428078) (lf 1826967) (lf 1826967)) (node (lf 1135011022429913244) (lf 105565330604086) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911015) (lf 1004411577950584844) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 6272640672762163413028) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 6936804524210208047140) (lf 1138823)) (node (lf 12953329809) (lf 1116992774085738550) (lf 12953329809) (lf 12953329809)) (node (lf 17248559289) (lf 112163071557696) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 1004400584444756004) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3408207) (lf 891806192492920874) (lf 9597722763)) (node (lf 129205167022219) (lf 102264245534736) (lf 129205167022219) (lf 129205167022219)) (node (lf 1495254455082893324) (lf 9150404814656219037748) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 132507192107241) (lf 1004411580500721714) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 3391869) (lf 1044943972181000260) (lf 1204243)) (node (lf 103915996995749) (lf 900819991233216536) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 9150548936441364922432) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 1044946177043005514) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 918841536836894748) (lf 14698111123) (lf 14698111123)) (node (lf 67624059232299) (lf 7527136358968959959068) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 1004392885984198664) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 738667312487628812) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 90165456961572) (lf 9463472261)) (node (lf 1315106069256880132) (lf 131954818703472) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 47834057990151) (lf 113263388508236) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 1044957720103157796) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 97862038356018) (lf 81000833945388945089052676)) (node (lf 16040452239) (lf 8265006115321614434320) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339946054) (lf 1080973873812209716) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 122607895199800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1482899) (lf 878287698908119056) (lf 111058459705418) (lf 1482899)) (node (lf 93696104730989123407757334) (lf 927851484602286104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002650) (lf 1008926176720978010) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072701) (lf 129755190820972) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 12483584058) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 122604673974280) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8560117989505461846028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 765703200681836582) (lf 13355786375)) (node (lf 15503646887) (lf 1117005970372755534) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 123159932829786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358860) (lf 91265841004582) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301723147) (lf 3342691) (lf 101160573239352) (lf 5301723147)) (node (lf 32439284424723) (lf 900805697581842456) (lf 32439284424723) (lf 32439284424723)) (node (lf 16175079631) (lf 7896071254737473241142) (lf 16175079631) (lf 16175079631)) (node (lf 7986667575) (lf 1044957721713770556) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 1134996725959720976) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023607) (lf 8855446045267516456984) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843357) (lf 8855446073854818779212) (lf 1843357) (lf 1843357)) (node (lf 1153060609606910140) (lf 6789149491433807593480) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557187741) (lf 102266661453876) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986815079) (lf 1004396184787566604) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 1062940778772856870) (lf 84122371432583)) (node (lf 15637880997) (lf 1117024662070427760) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385788735498) (lf 918844286823923758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1004411579963850794) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3482023) (lf 103361878196284) (lf 10035172900632860393480)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (node (lf 1080987069563076752) (lf 9150566947541339553850) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 70926621122665) (lf 127558314950724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893321) (lf 927848735823216664) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 136349911810076) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 8855446081551400173658) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 846751504521461768) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 918833290969448500) (lf 2214830105) (lf 2214830105)) (node (lf 516155) (lf 117659958689846) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 76972189958156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 8707610890496253411364) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 7305676355290286866468) (lf 155653)) (node (lf 4362346521) (lf 1008913530995081268) (lf 4362346521) (lf 4362346521)) (node (lf 1564855) (lf 105565599039546) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 1062954524816015372) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268844169) (lf 3260743) (lf 6936777505910978658346) (lf 10268844169)) (node (lf 15637880969) (lf 7084234350616960499728) (lf 15637880969) (lf 15637880969)) (node (lf 129207314768011) (lf 8265105211006091182126) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 1062972119015325738) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3228021) (lf 909830484325384252) (lf 9731956877)) (node (lf 64325524299827) (lf 8264925054926368129048) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470512451469747699730) (lf 1008916280579457088) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121032761) (lf 7785406532) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416393353) (lf 1080971123154092056) (lf 12416393353) (lf 12416393353)) (node (lf 136902151184565) (lf 9297942725255005323292) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843361) (lf 122606552866852) (lf 1843361) (lf 1843361)) (node (lf 2023663) (lf 8707773004689676255240) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3309867) (lf 8560118002699601379364) (lf 1335435)) (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 614467) (lf 131954281152576) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1004406082002976804) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3195219) (lf 7453313365971596410930) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 117657408552976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480331) (lf 7527136372163099492404) (lf 15906480331) (lf 15906480331)) (node (lf 17248952557) (lf 97864320016434) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 3539325) (lf 111058459639876) (lf 5570453523)) (node (lf 12685058213) (lf 7896044216647034552344) (lf 12685058213) (lf 12685058213)) (node (lf 8120967255) (lf 9298276011418640646208) (lf 8120967255) (lf 8120967255)) (node (lf 8255135803) (lf 127550328922194) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 1117002669220626460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 860288693024784392) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 765688907030675468) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1351813) (lf 3408183) (lf 891802891676336164) (lf 1351813)) (node (lf 1026919682161262724) (lf 963882476215304259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 138552156323916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 122606553301028) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 909824989048946738) (lf 7526974222789667537028)) (node (lf 16174669969) (lf 7896134284241535614992) (lf 16174669969) (lf 16174669969)) (node (lf 13893197967) (lf 9298077846437966217268) (lf 13893197967) (lf 13893197967)) (node (lf 68727329300533) (lf 105015709433912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1482905) (lf 109964250185744) (lf 1482905) (lf 1482905)) (node (lf 135801968418967) (lf 8265060162915189489688) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331803290) (lf 1135043458961997944) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020102025499227619436) (lf 6936606350433440595976) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286285) (lf 1638467) (lf 1286285) (lf 1286285)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1062924286098661384) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7453331359479384997900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 6936804525309719674918) (lf 13356032135)) (node (lf 11208532105) (lf 1117010368419266646) (lf 11208532105) (lf 11208532105)) (node (lf 15638012041) (lf 138553498501216) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399416036) (lf 1044940128051331110) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892722831) (lf 3342697) (lf 8707755016679445807160) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 95667712540696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079629) (lf 1135017069474971702) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 108858027065412) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429659287) (lf 10201096216) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 98966515908636) (lf 66524816023577) (lf 66524816023577)) (node (lf 1679517) (lf 9150548944137946316878) (lf 1679517) (lf 1679517)) (node (lf 1007727) (lf 801715505026449416) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 878300895061114926) (lf 1826977) (lf 1826977)) (node (lf 139101174472885) (lf 117659824472116) (lf 139101174472885) (lf 139101174472885)) (node (lf 7986798663) (lf 1004403881369075724) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 8707773006888699510796) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 6936777502612443775012) (lf 155659)) (node (lf 6510092321) (lf 878307492667850806) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705601592) (lf 117660227125306) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068098148) (lf 76973599350796) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 7379382255801213173892) (lf 3195211) (lf 828755794488393770) (lf 7379382255801213173892)) (node (lf 10994520702000933650442) (lf 85771570872336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058123378647646346) (lf 9298167915131978907694) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 1004403883919212594) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940489) (lf 3277175) (lf 1044938474622959676) (lf 9731940489)) (node (lf 64325255864357) (lf 7084360455804573614104) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667603) (lf 8265060184905422045248) (lf 7986667603) (lf 7986667603)) (node (lf 140754200477928) (lf 122608834723910) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3959660571) (lf 10940022812) (lf 3959660571) (lf 3959660571)) (node (lf 12953526425) (lf 7896017197248293535772) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 127558314950719) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 6936714439023520940044) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 7305757420083579682852) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1116998271643877440) (lf 1351843) (lf 1351843)) (node (lf 1459221259950268482) (lf 13826064462) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7449960491) (lf 891817740586237988) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 846774591044419634) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 136349106503696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679501) (lf 8855301945472603127860) (lf 1679501) (lf 1679501)) (node (lf 1990771) (lf 1004406083345154104) (lf 1990771) (lf 1990771))) (node (node (lf 1466515) (lf 3441023) (lf 127551134302276) (lf 1466515)) (node (lf 31339772796951) (lf 7600923333064909127704) (lf 31339772796951) (lf 31339772796951)) (node (lf 189124053827670) (lf 1117004871196672076) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980598971) (lf 7785300031) (lf 16980598971) (lf 16980598971))) (node (node (lf 1279055281669775386) (lf 11678277678) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 103916399583387) (lf 9150503880653881835548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 74773166587912) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 801717704049704972) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 8707773020082839044132) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1080976073842098252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 131955220676686) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 1004400584578973734) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918820095555379332) (lf 3514795) (lf 846777889579302968) (lf 918820095555379332)) (node (lf 16174817425) (lf 8265123208911926280208) (lf 16174817425) (lf 16174817425)) (node (lf 13893214409) (lf 8265105214304626065460) (lf 13893214409) (lf 13893214409)) (node (lf 13724936101522781798452) (lf 103360468910140) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 810733705035399300) (lf 927848735286345744) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361651826838) (lf 9150512885654113337368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794253) (lf 8855365009061525962828) (lf 1794253) (lf 1794253)) (node (lf 14020088513050675347516) (lf 6272631650169745866760) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270351) (lf 14362632278) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 122604674252808) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 846753703544717324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 7305757421183091310630) (lf 13745036271621)) (node (lf 1908903) (lf 1080983770423492698) (lf 1908903) (lf 1908903)) (node (lf 58829174317131) (lf 6862999539014284247086) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135039063399366860) (lf 105014501474342) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13892706439) (lf 3309933) (lf 8707908139066776682552) (lf 13892706439)) (node (lf 133602945179827) (lf 105563317338136) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101141137) (lf 8265006138411358617658) (lf 15101141137) (lf 15101141137)) (node (lf 16577781943) (lf 122609103093828) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719541) (lf 13423050780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 8560117987306438590472) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 927848737299611694) (lf 1826971) (lf 1826971)) (node (lf 1135012671898730676) (lf 136351522422836) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16577798375) (lf 76972189843468) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 8707908114877520871436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 801730899128762404) (lf 1204357)) (node (lf 10805780625) (lf 981891933365026870) (lf 10805780625) (lf 10805780625)) (node (lf 12953559225) (lf 136351925076026) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899593) (lf 860280998322323492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033271307) (lf 3342667) (lf 7453331375972059414570) (lf 5033271307)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 900819993112264756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 105015306387506) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187981) (lf 3187075) (lf 1062952873937961020) (lf 1187981)) (node (lf 11363716799950966136868) (lf 8855247886883911794712) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7986667543) (lf 7896134310629814681664) (lf 7986667543) (lf 7986667543)) (node (lf 1153058410315186360) (lf 122608835002438) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 10537361547) (lf 10537361547)) (node (lf 9150449853405433594008) (lf 8264979100320919928860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 942187) (lf 1004379691844468744) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 738667310205927436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 846766897684250660) (lf 2483134469)) (node (lf 1351717) (lf 117661167542358) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 16107765872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 105014366978084) (lf 16040960235) (lf 16040960235))) (node (node (lf 42332338626565) (lf 3293529) (lf 846774594265645106) (lf 42332338626565)) (node (lf 16040452267) (lf 9150368766067990708240) (lf 16040452267) (lf 16040452267)) (node (lf 61028197556295) (lf 927851486481334324) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 122607895085112) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147957907) (lf 1335363) (lf 108859436449862) (lf 12147957907)) (node (lf 65424633258007) (lf 9150449835259330035736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 981902379933450326) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 127556167565416) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361549) (lf 12080144436) (lf 10537361549) (lf 10537361549)) (node (lf 138001260044443) (lf 8265105201110486532124) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 909801897895477256) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 7305739392490930634764) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 11745419399) (lf 981897981551394894) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 131955757547606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144652) (lf 860290894061338662) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3154255887) (lf 3228003) (lf 846777892800528440) (lf 3154255887)) (node (lf 30240126951443) (lf 6420169582758764707864) (lf 30240126951443) (lf 30240126951443)) (node (lf 15101190345) (lf 8855446060660679245876) (lf 15101190345) (lf 15101190345)) (node (lf 8121147447) (lf 1004413780195098684) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 9298122867041077215256) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980336797) (lf 8265123241897275113548) (lf 16980336797) (lf 16980336797)) (node (lf 17249050861) (lf 738665110243147784) (lf 17249050861) (lf 17249050861))) (node (node (lf 188431) (lf 15033720928) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 136351119769646) (lf 68723570810909) (lf 68723570810909)) (node (lf 129757943210148) (lf 1004393985764278284) (lf 129757943210148) (lf 129757943210148)) (node (lf 3227913) (lf 1044912086343778316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188963496369373188) (lf 3195205) (lf 891803990382641190) (lf 1188963496369373188)) (node (lf 1351817) (lf 1117015860944044067) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 8264979110216524578862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 105014769516586) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3408241) (lf 103359596494908) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 117657945423896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080977173958426768) (lf 9150503897146556252218) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8121147509) (lf 14965948484) (lf 8121147509) (lf 8121147509))) (node (node (lf 1677910025) (lf 109964250251288) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 119857237147676) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 9150593984532266614870) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 846751502239760392) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 1116999921649516590) (lf 1564815) (lf 1564815)) (node (lf 1135012671898681500) (lf 13423263798) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16577781959) (lf 909832137485139980) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 6567788577942053109796) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 828752495953510436) (lf 1204359)) (node (lf 15100813457) (lf 1116999922186387510) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 113262583201856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712081641) (lf 828752495617966116) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403029131) (lf 3457359) (lf 93466273660970) (lf 10403029131)) (node (lf 837765199679471754) (lf 105562780467216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495254455082844172) (lf 7084387492795500675124) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175194349) (lf 1004413779524010034) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422740499) (lf 3416479) (lf 1062958370958917700) (lf 3422740499)) (node (lf 12685058227) (lf 7896026202248525037592) (lf 12685058227) (lf 12685058227)) (node (lf 135254830145734) (lf 9150566950839874437184) (lf 135254830145734) (lf 135254830145734)) (node (lf 8389615707) (lf 1044957722653294666) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 12550627467) (lf 12550627467)) (node (lf 32439015923739) (lf 8265006121918684200988) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 6789149493632830849036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122437) (lf 3326259) (lf 1044925280483311652) (lf 1122437)) (node (lf 10773348927598900822020) (lf 136352865214584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504854511682) (lf 117661435084876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1062954526426628132) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 3473755) (lf 1044932977064706098) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 918844284810657808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 1135017069340753972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 1044940129259290680) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147990681) (lf 10939924496) (lf 8707908148962381332554) (lf 12147990681)) (node (lf 101717107957927) (lf 1008916277895102488) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844702937114) (lf 1080987069293920352) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727732084845) (lf 129750157590623) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805813389) (lf 12482797626) (lf 10805813389) (lf 10805813389)) (node (lf 9224227824150619963546) (lf 9298275991627431346204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1044940126038065160) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 8707691942095406694412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 6789203551122010554406) (lf 11208351879)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 131956025983066) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 122606687125542) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 3178857) (lf 1044936275599589432) (lf 5301723143)) (node (lf 63225878470707) (lf 7895909108658213191704) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101190289) (lf 8265006136212335362102) (lf 15101190289) (lf 15101190289)) (node (lf 113038991888536552793096246) (lf 1062954528037240892) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 9150593950447406153752) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980385997) (lf 9150593979034708475980) (lf 16980385997) (lf 16980385997)) (node (lf 1056891) (lf 6936723444023752441864) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 16643981347) (lf 1319067) (lf 1319067)) (node (lf 139101174472891) (lf 105565196386356) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 860285394758287372) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 8707754992490189996044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10268778631) (lf 3342661) (lf 91267250290726) (lf 10268778631)) (node (lf 15637717129) (lf 1135039060579942512) (lf 15637717129) (lf 15637717129)) (node (lf 129206509478091) (lf 927851486078681134) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 122606955675690) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 7453376421863937851452) (lf 1224988445433233416)) (node (lf 33538930286643) (lf 136349643374616) (lf 33538930286643) (lf 33538930286643)) (node (lf 63228026216531) (lf 9298167921729048674362) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658034805) (lf 129755190755396) (lf 8658034805) (lf 8658034805))) (node (node (lf 12416393367) (lf 963859940656201752) (lf 12416393367) (lf 12416393367)) (node (lf 16711622839) (lf 138548935098396) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 9150593986731289870426) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 909801896486141960) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 918841538447507508) (lf 2214830097) (lf 2214830097)) (node (lf 516151) (lf 123157516910646) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 122604942409740) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 747687705881919524) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 765702102109732900) (lf 286725)) (node (lf 6509830169) (lf 1135014320561684532) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 13423296570) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 1062926485121916940) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 110511187435657) (lf 3293511) (lf 801734196724121642) (lf 110511187435657)) (node (lf 1044936279761125512) (lf 7526956208386795044880) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8634058124478226456770) (lf 9150548926545760272430) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 105014769909802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956877) (lf 3277173) (lf 8560199080687033729084) (lf 9731956877)) (node (lf 64324987412517) (lf 9150368770466037219352) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470512453668770955282) (lf 1117002671636545600) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 14966227012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278472) (lf 1116982327987077144) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 105014367084580) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1062924286635638792) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3326251) (lf 8707691955289546227748) (lf 1597579)) (node (lf 319523) (lf 1008908582051905594) (lf 319523) (lf 319523)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 105014366863396) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3227987) (lf 828760193474428978) (lf 11476885643)) (node (lf 1433647) (lf 119856431841296) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 7600923348458071916596) (lf 13758980237) (lf 13758980237)) (node (lf 1974509) (lf 105015306780722) (lf 1974509) (lf 1974509))) (node (node (lf 10109185075051814371347) (lf 3359103) (lf 129749620506692) (lf 10109185075051814371347)) (node (lf 846777897163571364) (lf 9297996766251510611992) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272537) (lf 981896882375311436) (lf 6510272537) (lf 6510272537)) (node (lf 16980599027) (lf 127558314950738) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648939) (lf 1135017067730141212) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 860290892048072712) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8707628891700623392780) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8707755005684329529380) (lf 1105927)) (node (lf 1368103) (lf 963882483530252364) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 117661569302606) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 3408225) (lf 97864320172082) (lf 918813498284261508)) (node (lf 1581201) (lf 8043744265628499492880) (lf 1581201) (lf 1581201)) (node (lf 16040714439) (lf 7896134304032744914996) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250681444) (lf 101162855161912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1286277) (lf 918823943845543952) (lf 1286277) (lf 1286277)) (node (lf 7010591510958326464662) (lf 9150503878454858579992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843419) (lf 7896134317226884448332) (lf 1843419) (lf 1843419)) (node (lf 114852675792889672658419772) (lf 630578719186059272) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1548445) (lf 1638595) (lf 1548445) (lf 1548445)) (node (lf 68723839311931) (lf 13423198254) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 846753701263015948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 828753595465138214) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 1135024766928781398) (lf 15637733541) (lf 15637733541)) (node (lf 127556839325832) (lf 136355548954736) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080994218402152652) (lf 1044957720237375526) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222795) (lf 3178861) (lf 891813889074315320) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 98966247473176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101173905) (lf 9150503894947532996662) (lf 15101173905) (lf 15101173905)) (node (lf 16577880279) (lf 122608834625604) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 13087473688) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242404404) (lf 100066027552796) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2072733) (lf 8265123242996786741326) (lf 2072733) (lf 2072733)) (node (lf 1007679) (lf 801715508247674888) (lf 1007679) (lf 1007679))) (node (node (lf 1269911) (lf 878301994572759086) (lf 1269911) (lf 1269911)) (node (lf 139101174472861) (lf 119858847760436) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 860290892316508172) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 909804098328018956) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 801730898189238308) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 109964250497078) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241696) (lf 119859250413626) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 122604942688268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3244363) (lf 7305739408983605051434) (lf 1138699)) (node (lf 10994736874783047434250) (lf 7084252365015470014480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 9298276001523035996206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 860290894866645042) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 3408249) (lf 103361878310972) (lf 9731940489)) (node (lf 64325524299813) (lf 900818891721572376) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839151127) (lf 8855355995265201438784) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 1044957722384859206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107144219) (lf 10469531676) (lf 6107144219) (lf 6107144219)) (node (lf 16711688377) (lf 8264952078723155656732) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 14966227007) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 738667309266403340) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3457327) (lf 7453331372673524531236) (lf 872488965)) (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 1459208065340948484) (lf 14362935382) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8255266891) (lf 1004411579561197604) (lf 8255266891) (lf 8255266891))) (node (node (lf 1155085) (lf 3178841) (lf 7453331380370105925682) (lf 1155085)) (node (lf 11142328850567594819598) (lf 138548129792016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480269) (lf 9150449850652492824628) (lf 15906480269) (lf 15906480269)) (node (lf 7852679251) (lf 101159633674296) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 3473791) (lf 129750157590596) (lf 12013723795)) (node (lf 31339772698647) (lf 7896071238244798824472) (lf 31339772698647) (lf 31339772698647)) (node (lf 189122443132952) (lf 1135019269706186828) (lf 189122443132952) (lf 189122443132952)) (node (lf 16846315739) (lf 14966227026) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478020867438799962124) (lf 11677491246) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138001394393259) (lf 9298077833243826683932) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 122604673859592) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 801717707270930444) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 909817292467552292) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 1117004870861127756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 136353267253326) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 860288695038050342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3539297) (lf 7453331383668640809016) (lf 1171471)) (node (lf 131954281660560) (lf 8855419019271705673744) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101190349) (lf 9150548929844295155764) (lf 15101190349) (lf 15101190349)) (node (lf 13724936103172250566708) (lf 122608163520572) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1237015) (lf 963877532305375248) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8043744270026546003992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072795) (lf 8043744298613848326220) (lf 2072795) (lf 2072795)) (node (lf 14020102025498824900668) (lf 6567779555349635563528) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 778273) (lf 14362894422) (lf 778273) (lf 778273)) (node (lf 35738221977629) (lf 119858445107246) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 860277698176778252) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 891789696731480076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 8560136018197622521894) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 1117012567442522202) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 7084360467899201519662) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 122606687518758) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3342701) (lf 1062950674914705464) (lf 13892968591)) (node (lf 133603213615283) (lf 13423018008) (lf 133603213615283) (lf 133603213615283)) (node (lf 16175079569) (lf 9150449853951027707962) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 5503483967) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 112160655638556) (lf 12416639157) (lf 12416639157)) (node (lf 794719) (lf 9150566962934502342742) (lf 794719) (lf 794719)) (node (lf 909375) (lf 8707691939896383438856) (lf 909375) (lf 909375))) (node (node (lf 1237135) (lf 963877534318641198) (lf 1237135) (lf 1237135)) (node (lf 9298023808194401697948) (lf 138550545711156) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638257863) (lf 122604942295052) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 1044912087149379596) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 8560090981101837107236) (lf 1335429)) (node (lf 12953329817) (lf 1008913531129298998) (lf 12953329817) (lf 12953329817)) (node (lf 12953559201) (lf 138550948364346) (lf 12953559201) (lf 12953559201)) (node (lf 16712016101) (lf 1004396186398179364) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885902347) (lf 3391821) (lf 1044928579018194986) (lf 2885902347)) (node (lf 129205167055019) (lf 98965710602256) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 7896026217641687826484) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 97862910771250) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187977) (lf 3219847) (lf 909835981346619460) (lf 1187977)) (node (lf 103916265447603) (lf 9150395792063801491480) (lf 103916265447603) (lf 103916265447603)) (node (lf 65426781003847) (lf 9150512907644345892928) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754200363192) (lf 111057050419274) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12550643867) (lf 109964250284060) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 860277697908342792) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 8560027917512914272268) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 891802890871013412) (lf 4630618117)) (node (lf 1315079680977813508) (lf 119860190797914) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1630279) (lf 16644636792) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 122606553022500) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 3342681) (lf 891810587452407858) (lf 42333143965709)) (node (lf 11745419407) (lf 6862999522521609830416) (lf 11745419407) (lf 11745419407)) (node (lf 43435743043599) (lf 963880283500363828) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1004411580903374904) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253523) (lf 878285499884830736) (lf 8707908146763358076998) (lf 1253523)) (node (lf 65424633159703) (lf 9298023787849274884120) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1008923977697722454) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 127551134302303) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 12215148598) (lf 12684861595) (lf 12684861595)) (node (lf 7010609527555859234970) (lf 9150548916650155622428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 1004413776705437704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 7453313345080875483148) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 1044925281288912932) (lf 10134560903)) (node (lf 15503581351) (lf 1008919579315667022) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 136353804124246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408012) (lf 1004406082137194534) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5301739535) (lf 3260771) (lf 891813885987291192) (lf 5301739535)) (node (lf 32439150206995) (lf 6862891440528599253016) (lf 32439150206995) (lf 32439150206995)) (node (lf 16174932169) (lf 900825490804703286) (lf 16174932169) (lf 16174932169)) (node (lf 7986896951) (lf 122608163635260) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 8265123213309972791320) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843405) (lf 9150566957436944203852) (lf 1843405) (lf 1843405)) (node (lf 17249050813) (lf 8707601867903835865096) (lf 17249050813) (lf 17249050813))) (node (node (lf 778263) (lf 15033172035) (lf 778263) (lf 778263)) (node (lf 11658900736126696767540) (lf 138550143057966) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892455) (lf 860280996711710732) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1062926485121695756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188963496839159814) (lf 3227973) (lf 909818389160558630) (lf 1188963496839159814)) (node (lf 1908901) (lf 1117015865977405536) (lf 1908901) (lf 1908901)) (node (lf 99740291179273090748661770) (lf 9150449847353957941294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 93464864260138) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 3441009) (lf 1044938474622844988) (lf 18143082815497)) (node (lf 8929061900174174208146) (lf 119856968712216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1080987069697327248) (lf 8265105217603160948794) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8121147497) (lf 127556167467076) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214797321) (lf 918823944382414872) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719513) (lf 123155772080156) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 8560136001704948105224) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 909804096918732812) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 7305739405685070168100) (lf 1335431)) (node (lf 15101075617) (lf 1135014320695902262) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 16175145161) (lf 860288694903832612) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3490127) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 1053944579064422562) (lf 13422952464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679563) (lf 8264979113515059462196) (lf 1679563) (lf 1679563)) (node (lf 1974511) (lf 122607492546610) (lf 1974511) (lf 1974511))) (node (node (lf 5570224147) (lf 3441021) (lf 108859436351556) (lf 5570224147)) (node (lf 12148170917) (lf 8264961083723387158552) (lf 12148170917) (lf 12148170917)) (node (lf 122060220711062) (lf 8855446067257749012544) (lf 122060220711062) (lf 122060220711062)) (node (lf 8389615675) (lf 1062960575552520266) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 860280996443275272) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 6936723446222775697420) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 1062939679261229092) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 138551888470140) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027664488512300269574) (lf 123158993305676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1062972118612672548) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474035109892) (lf 3490139) (lf 1062947375842623538) (lf 9887797112474035109892)) (node (lf 1581231) (lf 1008916277358231568) (lf 1581231) (lf 1581231)) (node (lf 12322920488879339913230) (lf 7896125296833490157620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415221) (lf 1044957721445335096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1286297) (lf 878297594512916496) (lf 1062960570519355466) (lf 1286297)) (node (lf 101717107957911) (lf 1080973871933161496) (lf 101717107957911) (lf 101717107957911)) (node (lf 16846119115) (lf 1117015866312949856) (lf 16846119115) (lf 16846119115)) (node (lf 68727732084797) (lf 129757338304620) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684894365) (lf 12886237248) (lf 12684894365) (lf 12684894365)) (node (lf 9224227823600260169882) (lf 98967723868206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1044909887320743944) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 828739305035202572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 6936777503711955402790) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 136354072559706) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091621) (lf 1004411579695415334) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3211625) (lf 1062950674377506872) (lf 5301985295)) (node (lf 63225878437907) (lf 8264843990133075312664) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101173961) (lf 9150449851752004452406) (lf 15101173961) (lf 15101173961)) (node (lf 16712130803) (lf 105015977869372) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 9298167903037351002136) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101173917) (lf 9150666036628746534988) (lf 15101173917) (lf 15101173917)) (node (lf 1056879) (lf 765686708007419912) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 16644333688) (lf 1319063) (lf 1319063)) (node (lf 103916399665309) (lf 13423247412) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274535) (lf 1004400582834143244) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 891789699818504204) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490004103) (lf 3162439) (lf 8707755006783841157158) (lf 13490004103)) (node (lf 1515657) (lf 1135043458626453624) (lf 1515657) (lf 1515657)) (node (lf 113813212455051) (lf 1008916279371497518) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 1044940128319766570) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784716) (lf 3539313) (lf 8560181066288524214332) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 138548666662936) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618214931) (lf 9298276008120105762874) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131113) (lf 129749620613188) (lf 8121131113) (lf 8121131113))) (node (node (lf 101715094462601) (lf 963877532842246168) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 900815593455075356) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 9298167939321234718810) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 1044909887320522760) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 927848737702264884) (lf 4362346525) (lf 4362346525)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 1044940126306500620) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 6789167521225479897124) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p34040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a422d45238af6148a290c57b0a410d1e2028346869710141a542f984660be2179c23305e50bde11982f6854b08c4152445d8852117222cc42908b11156214845488af10a422b448b8856122a246c42b091914762bd851c8a3f15ec28f441d880210722a2c5790a89492e214924aa4930dfc924521f8462487a8cec57b2339469620291a48fff1ffc0ed48479226211a929d24f0d9549463658433249f208c484465f8432061a32ec65d0cbe16da926c05900ca119a925c0650bf21172393c2330e5a1c9c17c40eb81d6039c0164433884210ca924c4050dca058c1a5524783fe0f14922c18d0359490e10088cf035a1fee43887faa4831cb41dc523f880a058c1a349119226244291ec2b1053d3f9e24984991fcd48de91b8b7aa477119c260845ca47328bc1e28a2aa46f309c1e28c14a46b01048ca43bb88060eea413c6290126166414788db0bef218c41345f38bee17cc3c742e584560b9267ac72d07752eb66888bad078a33d2919c7ab083948c62ee804f245f1824916c0752457238c3ecc8c30fb148a610a8186a44f100410b83e50839460e34b8829a30620a2912c0d5055d488e2f386b50666166412887cb11b50ef620183bca443100c39683bca43f191405582a2a43b1e4c3608748a43716fc30452198452024c14651538d0619fc2db45318a1614c259ec22901260a4258ccb1915fa2bd42928b3c995f119c263845c99372bbc6178529186d324e8a9846696332c6462b852b1a6d2c6629485271a7d2c5e2df843296172c645858b1719260d9464d4b1786b20d746574b0b96322c5c585835b1619485e022814ca42b059429048d5806e10d243dc22901320a42122c22d048910d62e284348f7712642e28629084208a404980370f75208e461887a903307740f38186848b010c12247eb88021ed410f841c8daf082c3d0856f0cee0ffc06a8397118a232449488fb0ffa20a449387eb11f2484c15780ff02021a5434b82890bbe0134049802f0c5216ec14888251046230c48587c511aa2064007859904a2056436b81db0ee2062438c83bca42719dc1ff80d5055948463ca871d0c9e1d2c34a88f59236247447a520f8f32103a906c56f0f421602905c5c30e861962904c5c70c5208a404991bd051e45ec4045207a3ce1e9c3c75205885215f42bd845ca40702641474835922a20d2900cc3f0c9e31928ffd1ff0b96171c89751ffa07e170c820433987fa0ce2218c033086201c48fec7d310e9474e1fc91d2a3f700cc21851f98852017c077845ca3ef028424451f5925220a20d5c56f0b0206ac8f9c8c723e324743fa51ef842e47b60b28186a3d71a5c8f4d1831131479e39487270b6d033631e86868193032400980cca3cb028424551e38c82122c24380250e5e16da8f0c1d301fd477e0c7853ca3bb19dc34b51db814212328ecc5cf23af18e433351d58ade08348e9858110da232e46688caa3a7083420951d182c6085c1bb8186a39f1c940c983a2a39b15e420187370f1d472e307870ca37f16648df8658847b170411e51c98bd2014c22151c7a2924716039919390161f4e48b87d291bf21cc21947bf90ea1efc46f91928e2f1cb43c747138e2e1dd438951c38392032a8e0c8eb101910b6210842ca37f239c48a88d0a37b089401a823ea377189c32a51b9844a46de187823ea36b108421a51b38c5219528d8c7430cad46be21891ad8cb246ae43b88eb921623aa8d4c5a30b3a0a828d1c30f0e861b3240fd1a3103d1f1e43d87c7234f20448a447c38f86241c36647bb8522207c3dd887308694696377816f0695222e44591a3922a21ca11dc0370452173411d51a1830205ec0fb519f8d7a1cdc17b519d8dde05bc290519b83b622ec48e87fea32b027c061465b8856465232bc65b0b12195a8ccd197030605328cbc12903ee05f40a651958c8a02ac24551938b1e18228c8c7350771207600380051039463e04f82b1054146360a68023025204440614129825604a40fb518b8d4e46262b38668a2fb182440ad17d1029461e2be86850995207635882e48f971f2c40e48879186221a8c2c7710d2e249c8c1c92911e5460648a888a90ff1eec43f517f84c23e7a8bec91511b945ee48a881ea2f32204446517782ca07da8bac8dd120245c2454c7c3115145ce3df88dea2e318242c786c690731f0c41c48818f7e22028b7c893104945b632c916b9116245447351698f2a1a5a40bc917102d459e0178f8e91271f1c4495165882a0faa8b1d01d064240aa8b0c9151029457e41b915d9216208a8adc22d048945662ef8608a2af2324336c8fb0fd505a60b4816d005919a6336859d0cd145560b581670059337e0b0815f00591f3e06a810088230fe420847cd8cee1e842b880d50416160446288c90f9e1f3445c87eb11f214f407f84970d292c8618c812d05e92c665908cdf06c60d5c58c4cdf9642337c1aa8b3496430d841a9835f1641454e22d84cd08b92d1e5a38d5d0a4e354a875d15321d6126486c5153892e125486f5151893243ca8a5c22f004216a412f5149844a08ea8a3d1492296451a8a7cfab1f1a0c1c7e6514ba29640d417f90b4a293452418582fd061240628a6c77b0ee6065c1dd514b86020c348065147a28e45268a48305061e402a8a4d029060642aa8a3d01b213e0c1c86a514580ba01840fb442f884210ba8a1c20d081d) (ReplayFast.packedGroup 6 0x1d2a988d31103594cbe01e808ca65b2274464532b85a6473a994c8fd0d294c9e09682f0a64b05bc291532382ca148a91dc79724754c869128580a63f1b6c19c531d918a16028f0d1e1030e050c66f51e180fa02048f0531b811a4c6600e814ca62f1ff4450531582ba1b6c8ea5313a4c6040267dc71f0e3a33ea988c7f910b94c3e42b882aa52b063438f9295035d4a5e94b81aca61b0104061530b82ca46ba984c08b23dd4c1e0c883a2a60b1f9443e5303852201343e28824a603182497fd17310e94b5e20192d6a5fb0ef406f828925a54bee2fa845aa5f3218c0c7871d03b6143c29d52f78ba6456a97ac58122ae4b0a979c8bb118d4bc693b91d2a5df10440d792ed8ff221b2975c0d701fd4abe9578432a5d3193c9635267a4ce1a52973c66d10014b9645d889aa5c723cc34a52e1871a1faa3e6c1930e4a1f3296fc7e511dd4b76373878ea5b711ac96cc67909794b5e39883bb25ab1aec3c752d38cf20ab2968c04522b54b3e30492cda2e6202a965c037017d4b2639a83bca58f035433b91caa58b06341e281aea51f0f4c94752c381aa03fa960c7970b014afe1e992a4a57b035407f866d1192495a95dc63b053d45de2bd9176a5731e6495bc4110e964ad64788866a53319dc94c48e9a2e623a294cc7a325314ace0e9929aa56308fc957c81310f94ab690992aba3ea1f9a954c72508d614f2953c0df097d4a960ff920ea5471cdc2a252a182c60d2a938c67524e14a7e2cf82f4a53b035494dc41124ee03fa94cd27d24d61a52943c64f0f2a063c38e846b0e964a1c29e5297a3e21ffa94ac74b124b1fec49247f7835e1fdc07f529382c60d3291dd23b0b014a4693b8410a51f1e64208528d8cea12f2945c5f908b54a2638e853ca50f218c49152858b8e4a0e92a9281a382196234cd1f505591a4e34c875f0d2549fe1008580a4fb07fc93dc7a3082149e63a587650d2949de3f6886ca4eb083490752738f4a1042907c7a5241d49c606b84bca4df23e434b526d8142032a8f9c1af23e61602935c86f11fd49a63dc8872a4cf1604932c8cb11f9498e44c87e6a4c319e415747f78cda1fda92fc8a910f1497638e853aa4b7035c3e45259895a032291ec1ef030d48ee3a5922591e2231a911d25722ae0402907d1fb0821480e20791fb90da232c2c051e38bee20128f0c1370059477e8f081aea3ab076c46c51cb81fe1a548e3c7ef11fd46e62e49250a35f111c29151a38e3a244a8c7c0d7020146363a485c30e951b5e20186d691bf172446f5175808246328b8c42b2475209e1148826a28710848d74b178b7a45c2499c227244506ae10081aa8863108421849318062471a497c5bd22e924b62e591a292570fe48ea48d589322352494c033162d249e117923c923b0ffc912491b87f2483a21ac4210869245e21091fa922b18cc90149138ae2477a485c5cb237108f6112823c91f710ac8f148cd8dc2472a461c231231d0b8611582e0846f089411b441387f2104a156c3ff05590a461148290852708a4149428f84520a3a23dc42508f522fe10487ce8b0315bc2c0443d884610f2221c42308850cee1fe833a84a3089c128424f844e093a126c22704990abe1ff82ae88ef109423b4239844a08e2146c229051908fe112823e85cf08ac17342e384560b8a438c3f92285103e1fc840e881b0fe4206440b87f2102a282c4270a0910fe211843e8883108c220444588461112281c4270a0514e62b885388a7b15c429e44bd8aea12f23fec8710ff921be438886e90bf21c442f483390e220ca3f7c8710fdd076e46681da8ff323343fc489f919a227a431c8cd117d1fb646687ec801f218c007481390c6204a3f2c8630fc91f6e43187da907b218c41e47c591861f1245ac8c311691f8e46187e29157230c45548f991f623e244ec8fb113920be47d882e9083244c4204127923a049a478c91d123522ee48e88ba912f247444b4857923a215a41fc91d107d234e49488d28f9324a43e448b9925222e244cc929113121564948854908724a442146dd91e21b72483c8f1120d22ce47888b290c323c4430485191e22142447c90b111d1f8648587e09163245c458484f922e213a403c915100d1ee648a87b8914724544514771925e1dc2486c9330ee1236e495877091b324c43b848d7925a1dc2469c9270ee11b7648686dc8b33235c2cc48d191a61662403c8d10b31201646d8598900723642cc41db900a076a400c80303b51ff640381da8fe320040ed47c98ffa076a093c7f1024d003e3e4800e8f8b1f1400747c18f82003a3dec7bd001d1ee63dc800e8feb08042b78581118e24743fa9244a36f08942e191b687470fec1d143a587f60e9229dc5710a7512ee2ba84ba897f15d425f4475884a11d223cc42508f111ce21284728a0f109c283524188064902919c401246548562bd921499eb100c67a52278706489a92bc20b2419474e3d291d290f718cc43d51f7885647da8edc42b23b549562e391bca33f08cc8cf51cf87f6473a8f2c42b23c9472621191c8a323100c8c842bd880e0af2265c57d09950a76118829c854308c4150429f84620a7a247c42b091d12262158488890f10ac2434b2184662c821a4c40506910d36202834c869f10141a743bf88060efa1dcc40307710ede20183b684bf08bc12f42a384620a8a178c23305e10bd611982f488b7)) (q (ReplayFast.packedGroup 6 0x2e4c13094409baf375ca028df4a89317743035441a882389aa23c261172551166d5804f1dc5510e41287e327a951069fd8b932882098471c54418b7e01642488b9327da46d443a917304c209a47168e1f0e0a4ef2a1fc359153101665c9826d00b150f601c80331b2d50ee66b835d1a0d50e62d682a4a86f024c04a8e75280a3ba2a1ac30d047d50ce019843323fa01caa18c6a10c4501665c9826100b1478e31991e310f550be019887d10ea1f6c8b9807506ba486aa16c6f3161550ae8bd8290a8470d741b28bf2a83b2014a0dc6250ccd016602c9417a82e17042df8e26a82f3bdc2e68e3880b32e4ca0b805928364ee477b47f1908e1fc2a0dcb9300b2505ca11941b282e4ee402c541b9726506ca0e823ea837202c8b98b9327da3b8c2ee941b0c1150a62cd85a50ccd509ea098326a837506c5c9542397260164a0b93b91e0550861358b92a83b00c4a07541388061014a0c51e5a73a20a448e4059a83a389c02c8e38a29718e48f24059a7da38b42ee8421080a101ca108d9700b209bc12f8e1f28462374471887f104610cc00080371b9e504c7188405080e016412f85a7229608bc201803d027600b417c8e190456027c70a8633100e50963588e40a8474ef43808e40a84317740278421125221cc43f844310ea45cc43e87db00664ef42948074a83b505ca0e8e391c824f143bd878904d21c3aa0fc04f00e95076a0b93b927da3b8c77b940f0bba10142008031009e08fc408880b0fb245cc03a860902e61bcc58583951d61505e17d9417283e5074781541f85f6505c9f684050802502c7168e19283e387c1378d970066013c72086b1060a388c9e3873b086621f443c87db120e01d436393c182e64f02a0fc3011c81507671383071d29506e38082691d61506609682f8a82f100c202840705e60bc42d3801d04bd505604f82a4a82716942eb91e509661102a08c0930179503e1358daaa81b45cc3035407a80e201272cc0391cb1502e01c9409a55e4522a00c5dd009e00c4a00540790264522a02c403080e500e32280ab054950068a488091022202c43f87d922e64ffe22180750a5218229fec031060e08f29afc629100d2d0e5a28d5126be2d0a9fdc26d17254fe63198476968b14245a385250a522d129a3c843268d4b3e454888495a31704967823c959700c411e4a8b95962a2c2938ad0a7ef16f437f9230a7eb15d406f81daa7e701d49f8c7d3101645229f7c7c510214fb6202840727d717e4032825e9d8b3b1438287031e693b1675e86ff1d894fa630d870ca7cf18e48ed52b1880e10043538115059d396695891b49c9f204c11f4e11a5da06b25c9ce4f1c222e4c17d8e58a7cb05e403a53b7806217349db53e3812a20443f180bea7c3130432d53cb8b824f2a9efc5dd08794f7602d845aa7b702643198478a7b3025405f53d7901e241c36453cf822e02329e6c3e916d54f0e1e68c04a5ef1c0c365515f91d6194a736c237279a02f2001c003000a0a448af82e69ccb1aa41674e558806101c9e14e4f97260c9472a8e6d04e6393c5c9877b0f1209dc732870f0e02100c200923725ee04f457e52f7880a1004734cc2706b23002725c403080e4aea723c1c307d532862e9824497274f3c708804517264bdc7344b939c8e39b42028403264e392c3c1877b080219249eb8e550eb60c143a18cb117260f1465053d79c8e100c20083ea9c8f101420193271c964f3c7088045080e456c2ce85d3053e39a472381c70c9239b43c184030ef639543ad83050e860e6465053d5812602fa9e9c39927a318a459e53cfa74a392c72c83071cd94f363f0880ca79700e49e4d2af04794f1e201840107d94f1637f8beca787027c14e53c18de60e529dfc5dd009e110a72cd3bb1cb14ef62ee921aa77717349dcc039276f4abc11f53b5904610ca9d9c03926dd4ec62f7845aa75f1ae40928504a75b2c2c9d5c77b0f121c529d4cc95161e0d6465153a78ef61e2438853a58806101499353a3847e4e86365939f920e203a9cec6770d294e6e1e8891aa7330fec38f88d2a72f210c432529b84124a6a9cac86f12191f1e01c87c708594b5635e92d4a7271c7c3a552d981be4b629c8c79d03554c869908744a71f232c4318581039614f29c6c0310b960c348c9c075232608fa9c5c04d006601d48fe842ea7131e9c38853878f5e1c429c2c0e101c600b29c1d27708254e060c6937f8e3e0e8a9bec8a110de05e48e9537b8aae13d29bcc20b25d54dde36d815d06754dd64238858a6e712bc3345371902620129b7c5cd08654db6912874ea52b0f3494a536ba2aa00b4175834aa6d319d434a5201a40231829b3c35d02aa1b5419d5365a6ca43b43819140a6cb1bfc38290eea6c719d446953618e3a48ea9afc52b168d2d865b0852516a94d763278c6aa6b72bfc3278afaa6b308141e8879906be103a95bc7990e3a4ada9abc19707794d5612982bca49f493c363531f82ba4c7a9a9c31f25a14d4617d9327228d4d3e04f934ca6034c048da534d8c760a82939c20d24e54d2e10492130f464d268fa934790ca104a974c1fd0f2a02dc97452e391a64b8a8efc1fd0fda1fe48ef5343816e4d0a9a2c0d7268707f49609341a2ae03fa99fc15d0db6076c4258338a67b04dc0a1802ca6774b9c07f53398076030a99bc04d04a14cd60fd81aca667080496053318e3a) (ReplayFast.packedGroup 6 0x47dca568e031e66535624c8efaa9a710cc2e48f38a9a315f42bc91f71e3a534423580af0af60714a678ba8a9a302bc2bd857d038a2ec4a67c18f035553363d186750412532e9378412a9931e8492b94c7a4ca1a5a623d4c306a215dc2bd857d18aa314c62387a10cea1a5c47f886f23a60e3460f54c584e638eaa61c57b15e949be937886aa98311ac78e54b3a56a1d2213cce030b7e1de43c38e0f0e1a1bfc13c82fb297e494401c94b31ba552fe3578dfca9670bec2df831f1bbe1ac497786cb120e238213cc5bf08422fb497788e3104610cc4948039296636546e98de9061609e46f254bd8a523332a5dc12d242d52e620a8394a96f37cc9258dd4a96b174c96854b38072374ca58c5d3295f0c9496854ad8af215f4a55c639090d4ef602d8456a5df16fc2bd857d277a37cc92591591ba94ace05b81fd0f2a0f4c95992eea9531cdc0d083bca94f0f4c1e68b22a94b189ca29c5c528a54a2e032928aa9470f8467a54a18f5a1c5238bc7a90e2d527e1bd834ca93b4bfc303549b8b7e5132a4cc053049d525e3538668a92b20248a451a78fc6469aa46c63b2919524e2f78458a9230bdca47c5ad054552361d382a2a9171bfc29654898c76199aa43c5c12291521631c848a8c071b1c3278602a9071bfc30154818c8a1232a3fd2cd229151f604a849701790246213812301221ee2a3dc39705f151e62ef804d049d51b604a862728d951de2ee804f088151d63138476a8e71cb43ad54718bbe4cdaa37c5dd0c11205e40b87bca8db125c23b546b893246d2a34c0a901560ef2992c6ef264945b62ce859b0982116400d848a9c630254313849722da11da41cc03500623d1a170c12506060b9c718823e801b0b842c58239101245ec41a800c85c30b8c0018839101e08da006c2e305c216540068290a8cf1e942c05465879a1b32a12c5cd276b00e411f51db8b961ac411f82e51c6320d44044e19a51e1f244324c9d83fe4bba648c11501912ade0928ab698db173401c9148956f1ae428348ab8926189c32c42a580b2089c20184070496092440287b90c4a023c152483b86560da241bc00d05cd0bf61e38bdc82430c5c9da8e190242388c1828e4082430c5c70c9425276a388c18b8e191c4e373c17e8e1f106e395470a83990502505c2108059080e100c636840519220cc412582a9080232746e78d87044e0fdc95881151c7a2adc314820926760484a3048379c32476c72085c905f6388c41b81251c6920de1cc86b105ce20ec41b88351156457448086cd0e8638f443d8e31095214d42838e34a8c30b9c41e8804a8b71e7c209541587a6305a9dac3171c4e0bf470f8dcf25ef100c20083211c8d0bf617e85c91c810bf670c8dcf05fa390471a86b100b20cac09282e5106a240497b42fd8806100417d82fd1c8e388a9d2d1fd00e924163e5887c862f0c5ca2e89051c81476e72a8e14920b0c5ca2e8e2728b6373c9d294131c6a1abc17d84210b5a167ca0a8e15120a38f4a3284b128c21b3448088a30a0e14d48ed8e310c664ed2a32c9051c7a38d435782fb000a519443c89070d9a518639d9460a8cb16b42cf8e350d5e0bec21091b509225194366873b289d51964808041282a38549da86331c620284a31c1c501954ed602c8227100e177c71c86a30ccd24162d694151c2a167c2d38e350d5e18a44828005063a388c3a193b528c924162d694151c2a18a42cf85a71c6a1abc17d831d1c461d0c3669465120a22ac4758507241614d42489462a8cb108402c822711da242440186530d8e17a42ef86890de638b471c845f0c45518e24991db1c615186258944ea8bf4584127545d8806101418f9326a8b70c5ca2d85bd0b923bdc13b8e26a8b70c5c78185bf1c8209dc79a4317862e17342e58f02a8b3005401180c6a8af005401180c4a8a746d48d58654a8a3072406454318b9e50c2a25c6290cb20f3443d4317862e100c2029413264e1ab42d682fb06320c74a258ef71bd63bc47818eb11d9650542138e7504722024408880f101a1f6448388eb050636ac01894531d963c0c2038401059e1a2435194511df9514e02c804d22c2100c20280f300de514ca2b835906ca2fc41e386c8a8af01641138403080a10045f98c0528ab092c1458806a8a701642038401049a0d645e254518e8618a4329544f8b3e16b433554158806101ca0a544b880a100c99382fb2771511632791caa8831aa431153c9809a01d218bc403080a0c5c01c932705f64f22a07c7010d954f9e00a8023022a031218bc403080a0c5c17d9326862f100c2028317264d12a625493e6862f0c5c11c46058bbe181a18bcdeb062e4ac477e431780b2177c4059173101e241c6f583170c0a1a249ffc1151be90c5e7818ef10e021abc7588317125a3b2a9fdc81304714fb68e086549dc703cc6fac40708020b3a5c9c0732456181a02cd44b1bea4fec2e08b9327da0164034914910122044405887f0fb2208c8b994411dc651142ee93fe80b3512c6fa93fb0b824524a258df527f6170402c84911022208c8da940f172551363828608a8972e4c1358df5006200e46d553fb972609aca2593fb1bea08d4a0b544ba7f637d46de803122924fec408882328823bdaa23c09508ed51066fa803100b212448da54218b8e501601891489e3718a43138e7f280a3c6a6fad447284237d4a1e8e269beb))) (q (q (ReplayFast.packedGroup 6 0x208c13f831904d23704701cf191dda36dc21389289b83170401a91491022208c4049161044a15e42be84251afe3c1c77a8ccd1b5e3974357880728e218cc1948e79264e0e9c767830f17ce11bc5f14d8d806e001c2df8495236a21cc8c0946d096e21f43f2887f012a15b4221804f00a202fc0fe92e70201359637f87051d91355e2bd857d0bbe1774730924b1e11334698b84bc999b15ec2be85df0bba311e72e924b1dcd2ee62bd857d1cde492c78a4b59825a0bda5abc0f30d1213da5a3c5c123792b161cc887a95874f5498284348f8315e42be8b588883165423c40b180a617a422040079df61f046e08033016212445628f1d092a380c79c85c9000e15dc2bc81c51e4e15ac357873b086621e448386c70a5214ac62347c19df602c42488ac51e3a12547018651821e535a27ec52b1ac912e608a84f2816302c477d443191521f02058c0b1007238ec01b8e031e7217243bc87870e1a10b443c890715863afc3818431061646b425c44318d962fb4358831f1d4502c679c85c9236a21f440980070aee15ec05884310e0614a42958ebf24d23332218c0b11e721b0400385770af614a42958d510ac635da058cf391e4e1abc05885c9236a21e44838873114610840038d8d0ef215dc2b687870afa1b1c36584311e661d0c76d81c70e1a13f408d812d0a0a3a8c0ab8527045635a45dc94c103f6063c94b44fd85f617240038173242e1f1c71d44b985f6001c0b98301061a1942218c4ab000e05cc3bc85770af61e1c3868b46818b071c1fa40b19e4e3ce42e491b510f2241c43988a3000e1abc55b85031d46031405885290d8d031679c80070ef21e1c1a8870f0a4e15dc2bc87031af902c679c80070ef215dc3c385791d7e0c642938cd10d821c346be40079e4e2d5c78e800701323a0411880951c06023c0048d571df6171424984b9016204fc0a1850b1e1e10a499e805b095a370421880c4800f2d5c78e8d570c4e3bec24993b510e6460423c85c5084a02c479384ff09fa142c7338f0f000e00cc4038dc10bae52b602d9204a76b355c77d85c516ae3c749c8c493085946b60e18eda9aaf355c7018f33097215dc2bc8f3909623bec2e481c5028a15ac6508f270e761d6471d86af1db600e4a69830f0f871f0c43c4d579aae3cca6bfc4952369355e79c8b571e3a025425c80b10ef21e1c2bc81451df63c9c3868495006e17248da88731cce13fc8d68d7f0956355a6bfc5770af21b042928d550ac635fa8d6c5770af22fb42928cd09ccf15f42bd80b10a163c3c9258e67044e2d5c78e842509721ee4023804d08ae022c6e04b5f882a0fc25abcf270af215f45ab8e0316b3128c8fb443181e610c25abcae1084e2d5c0e38b590e76158c8d68efa96b315dc2bc851896af3ccc5a28e810c523b6ca6a8efb1e7223548d5920a968b15e42be80ab0c8a123a570c4a12959146624f856a8a2f146428b88ed896e12d48ea44b9968a15942488b5f016236343bc856d0f0e3bec79c8b570e1a172438e8b5911da1e5c2928ae1085a063c1008879120e4e4436583d51e4e143c28681ad0fe622e43e488d3097214f29c8c4fd1e4d23b677d8f390b921e1c3bc870d168a12445af873b0aee23b45ae8703085a3afc43e881324d30bec19193b51c752d160588b4524d252b49c88f1c96b315dc2be8b58a72302c43bc85770f0e15f49c85269a9863cca5afd4bb1e662d7c93494c3a9863bea934cb5f24d1530e56284931e39530606d80dd0f712d8648386c696bf1de42bb857b0f0e158c5af870d16c152ee25594ad1e3a02c43bc85770f0e15f493493918e1a2d5c2358b59969614945a64b578aee15e45ab80b10ef21e1c3868b58a4d302c45a2c7790aee1e1c3868b449a8f1a9c3324ccf874e0faa5acc52516b12ec61a5834d05da096c2db48ed96be2c4c3608b5c8ca33a8ca5d8e3a816315ec32880b11d7e1de43c3871516a61c0c79c4651827e02c477d8ebf0ef215dc3c3857924d215ac39d86510eb23ce43878edb0616333a328d1ad1e3a15dc2bd85790afa3ccc31385c5092635446a78d471762380c9c8865111da208c21653918f4253425d8c4930b8a189c210803711aa21f443b87e511d62ec432851ad8af215f48fb8487091252b470186250b4a006c79992051e1e108c2e28ac5235a2352667cebf0af61c0c0a28ccea4d312ac77d84ad1c0610842488f3311aa21e4459849f1e3a14bc21088d510e64604a36887d0fca00dca528bb1812a19d45d84d5381be4b4a623c57b0af215dc6b5857d1ac635448fb94c0976353243d080bb17530804522d4c70b0102c605884ab0162311c3448a451e652b0e01c94c4948b124424f84ad1e3a3bec70180372949290e45888748163311c0588a430af630f2521ca431e3a1a9c7998497022a380a058c5770af615e42be80b11ac635ac6a8846b1e3a290e5628efa8163530c058857b0afa351c56185790afa15ec6b087790f0e04fc5d8870d031e02dc9c88d648163530c561820b0afa15dc2798d8d0ef215ec2b687870af2035ca6c8a451a9e290ca6d8dc1027e2ea40c7870d1df6119c7938d5324961e7473385810356231405887c9023e02cc217804d24d1536ea61857d0aee022c27954d99df62b1478e84951c06535e0e280c8958b15e42be91f7295a380c24c8f32958715f42bd857915862b14563846b1e3a) (ReplayFast.packedGroup 6 0x1d6c19280c90196008c0a68085030d376e25686029b8f180c25c8323038a010c6e384ad048a032c2cd801b240912e62bb857d095a12e26e3c323038a119c2568185021e515c90b460382b6001c13c8e091bb6180c1318dd48c07177c2dd8dfd084e37bc70786ff297e371c43988dd1202180c2164dc78bbe089c2dd8dc69bb7001c13c8e090b7637f42138de504c2375411385df1c1e1c04a5f8def25de23746e3c80716ae189c6ed8b451bf136de313880699f721fc8e4427984f237ba5abc2290b764d7a4eec12d063e4a7c9a948d1822a465228cc1250d72518228bc2cb0cd1056e0ad8ae11b8e27740ad80070a322d1470b8629012616ec71580370932145a28cc0071b8e16ec0ad8b450af215f46db85191cf2333477a82290c52109c4688881093e1224243801b0b4a4814773850b088647240278e5d04ca36ba28cc00702b6371c6db8b57168a3a2c2dd8037093246d443c8907168a15dc2bc86ff0d8e1d0c39d8e73038e14625abc0071b8e16ec01b849902b646d443b88eb10fa1f94439917b084236dc3bc856d0f0e15e411480930c522d5c9e880bd22864f5432a88070e1a0fec1cb8cfb031a0f340fe868b0d1a176c0d687fb121936de2dd8b450b2a1ab46db8037093246d4439917b1d021abc35c8eab1d1604b418f93d1072e0bda740c5bb006e12645a28e7d0126145e8a1873b093e145a6dbcdb71de9363697f921a96af18a411485bb084246d44398877100e23ac2ff865493bb056c00389dd16ae3a046c68f2a9d0315ec2be85df0bba3c726c6c5790afa08942e08e811b1a18942438491006a45244088823236a3c02740c0351b831704a4a4d8f804605326c6c427100e1abc79f4931809a24c25abcd8d02b600d400385c10af215f46c78489090e006c2d292051b822d5c8a44e0390fa1f94a084b578c5215dc2be8811101a1f8c475941116ae19526e0c499006a17041128ee7199a3bd421194950c52201c6dbc6af1e0d363e24f815a9b1b056c4ee8b451d0a363c6c68035000e170424f8b450aee15e42be84870ad6189439d91431cf1363e0e381a5006a2d147398d8f102246dc7454d8f8fc6127c5a285790afa122404780bf1b1b126473c4c5f859e09a415e49dd95c2056a41ec12d029920ce1e494648a6f4bfc21945178aee15e42b581a5236a4c1405f44ff9c8a52c4770415b800e15dc2be815b1b8e16ec41e84ff0a2e189c24b88331c8a38ac7408537294a366c34491430e86045c7128dc109ed20ce6e38627107a001c2dd8225229210944048811104635fc77a8f07199a1abc403453782b613fc28b88331c55145e41e8dc71c66001c28b94871022208c70145179e32001c2dd827f1e461abc0038eb90e020c349d144ff89fe145c13a8db68a2f056c6e38627012a13fc29b8499107a001c2dd856d086621cc43e887723021f94475946d08f251f405f86550cb2035c0fe818f0d161a3438e81010fce1fa444c88b923e212fc29d81ad0bba1d0c6c785171b1913fe0ad883d1b8e001c77d8425012a189c4198ef5000e33342dd87790af61e1c2bc8f070d5e09cc75a870f0e02315c62f89dd09fe0984402800f009a3972419c00702b6371c24b8627012a01a441e85bb0aee15f448b914310e621f443b917b22c246043f288eb28da11e4a3e80bf0caa063c07980f701ea1a2434584f908ce10dc25f889b114247c441981ad0e86512c5dc92d328f13bee2dd8d571dda126448b887522e609cca4d8eb89b8f3bec01780351b8e09d471f4efb800e3ccc43e8813290e3bec71f4f33800e3c04793c5bf08653c76788924b1cd53c3e1868bec9df7001c55b8f0104e610cc761887304c209d48b08e6b1b8e51c42ef804d285d3b6e1fe86d511a537060e38e371c56158c2198e45168e21e437f86af1c42241c6e086ca907b00d441e4e9d8b1e1b2a6e0c2fb06020fcc1d38e1a968f105419083f482b7001c5a3883d02b62ade2df85bd1e0d20f601b802f1c5614de13a8dae82b72d1c6e08007107a21cc41a8efb0842056c24884951aae3c8c7198e9d0d62174c11586a72836201a0adcb47107a21f46e08873106a3bec43c89071146001c3bc85770af61e1c0ad8273095630f461f870f0a4a310a0adc7e5084215b470d8e451c6e3614719822b024a1ae455b80950a6e003c28280bf017a034c0ad81fd0f921fcc37f81ad060a1b2a41ecb471b823b6c41e84331df73bd47158e99024a1ae4a5a827305f6098475a82e50656397276dcb471b82001c76d843309223bb477a8ccd1c563a6421286b90ba608ac40286a728353b6e5a38dc1000e1a9c25591b51dda3bd46668e2b1d32109435c85d3045650725a3c035000e17045a394091e0d2d1e01a80070b82502401a80070b8208946e08eed1dea333474c8425012a049435c8307168e202441a87b9100e0b9c17286250c660e5c73c89271cba0cac0268eb504fe36ba75fc633100d3a8e08b84f29d0315ec2be8e2b1c8a38dc7198e17084216fc01b86af1afe08a43198873100e399e2ef85dd1c77384c9258e2e9b83370400387790f0e1c3471d94b51c56391471984950dfe12ac6214e3b85f60c7c18c8e2b1c8a38dc6b285bf006e1abc9284dc1800e170401a9149101e241c40888231b82399c6bf8f191d7238ec7914e678b823c1c77a8eb51c771abc186940e9b83170401a91491022)) (q (ReplayFast.packedGroup 6 0x48160b1949e907300e441c51bd879a4e028dbc1ff251d46b610c91ec91ab108446a4929884224a248ac229122921c63d28870a3271eac9135165807246d279cc5bf122d39662e68e589e67024c314828e9e4717242194f1d8bd617b43c7483b85fe20ea78cc6d5067112fe2c0932d097d115e03184569e1b18d42e785b69e1317c422c4f0180be07da77dc2590699003602c8ebd1cfe3a841cc832b001901be9f8806e92ff4b5417b497d92fa25fc2db4a8183fe08241028a809da70f0c1e28b8e971b0f0c1e28b8c8cfb19f42db492b8f4a24aa75fc0d70cea12fa745c7a70e193a1639682e907c20eec0f383469d03084c20e4e738cea532272bc18f1cad399e10081ac9cc3082c9604e57840206ba724c1ff258938ee7918b451d15370635882e4956f228c28248c38a164eba3e5c7050a6e486a3b3c53b0ece1f2237dc8d32639164e1d3829c8a331ae45ab44a98f924c721cdc023002a030a19ec00108650a8e4438810800717f400184ff04df15ec2be8e3a80071bec2fe815b0736164c2c880310b820894666842717721abc0018e5f04de201c404823f061e0cf42d3851884df189455b88c31e11000e5dc86af084e17f40ad839b0b8208942c98591199a15ec2bc857d249637042548e610006201c31286331c92027c151826f1022208c4948c4684df164c2c880310b8208fc9fe830f0f960e9c72b40038bfa056c1cd85930b2200c42e08809047e0c34001826e9b832ee435784270bfa056c1cd85930b2200c42e08225199a39ac73388071b81399e3128627156e3982623c57b0afa311a72bc57b0afa395a301c60311c9164e2c98e0988c238226abc1c32619230e31988c31cf50cf6183830d0f9609bc19e8b20999b17742ef8bb90bfa13fc73385df0bba33342eb830f0a311f2e2bd857d0f9533362ee85df0bfa2ee46668d5709fe399a6abc6ff0b0e163c6ab4e579da6492c72b4e4d8116061a6abc03924a11f2e74d924b1c991bee2bd857d1cc6492c786459384d6397a2c8c57b0afa36c49258d9c8a33056c1cd830d04de14641348e5e8a3301042bd857d249611549028e570036070c06184e3019509be2bd857d1d6e492c72840038af212a4001827904de18ec04f82a105821bea137c007177213fc137800709fe2ee42de87790f0e384c7308e4d1c92089421283070c66398c28c83991cae1c3419093c484df16f42bd857d249638bc7848e9b1cf6089421286b10c66201440993fd04de36c2001c27909fe056c00385790bae164c2c885df0bba399c5dc839b0952355c0018e5f1c9a4814023801b00b6367401893fd101220443ec807301e61bec72480990f72049473146fb80821e040f6863b054646540e183ba8007001c2bd857d24963a142ee8e9b060e15e42548d570b1e16343c081ed077e39ec04c86fb1da60e64148800322f6202448546fb8642070c8b2439b8af615f4a5b427982b6001c2bd857d1ce6177c2ee94b7000e39cc2ef85dd1772176c2ec858f0b22175c2c687cb063204b43bc87870af201042548d571d020e6c0e1814d030a1c3413c8e5f240a006c25780ca8737170411283190f0207b42b683bd264e0cf46c48e631cbe392472b920501320c3c023805b1b3a08e401888091022203c3e2917b0fb2241c08f812310f60a3c03a80730736035410187fd121a1bec3654e81800e177c2ee8bb90b22175c2e0863b1d02027c72f82a3240a0e9c02d8e571b3a0c3c018823f1022208c4948ccc9ce7001c3e58319025a056c7398e0f00823bec7378f010af212a47918f2f084e17041128173030a3734018804d00ea1f448b0824f28e20a9c1948b21269e1ab475f8e8a9df715e42548f231e5e109c02080070b82089418c812d0f0207b4123833d1d022ee459093271d160ef43568633038609bc403814d1b9a1f440b98031283d39ce1348e7284f30cf418c93270afa15ec92587810aee07b42bc8279077a3bec0e184b189621d642b54efb82b6001c6ca8df300623bec0b993f69df70c64a5c427982b609e4740c33d164216b44614e738f960c640ad80070ef21e1c7408173030a1c347398f1d0c764d3c04f82a705460e9c78c8efb0062013403a824f1e5745843e84efb9df636a278ec0070b821bfc003860911c2241c1bd83190f0207b459093270d5a0ef40e186c70e762d1a739c5c11baa365437f8e729e33395c77dc30f27893a0618c8e81025a010478047cb863204b427f815b000e374c72280411cce1f2c31d934f054e230c7098efb1e0307140a64efb9cce16f40c28d9b0dfe01343048815049d399e2bd857d1ccd1f2e2bc84a91c66385c31982290b7a38dc357842700820c640968807100a21cc3e58efb038605340c28d9b125238aa77dc319025a1e040f683bd264e0bdc194833d0b4e384c128804700a648147174ed5813e0a82742c63b11853a060ad82789cf3070c5a34e73806201349174e098af615f49de4df9809a464a6edcddb297a2c4a6edc5250a562c426e3c2c5018d2ade2bc857d0142123a301c813290d13fe3018043046a001c3bc857703ca07b43c38579038a371c57085d329623284258935305f60c8c2b580cb156e1c3ca51841d0e76006c04f8d65246e13fc76b8e731daa1abc3678427045218cc48088070bae17749028ed29b8f180c0e280430f0207cc3bc857703ca15e46e38ddb0ad6) (q (ReplayFast.packedGroup 6 0x1e7c209886b11f21a545ad55a3977a18d4324866f0cce557426c959d0f3e104c43588f90d2a2d6c2958b3e96b7350c5ad559d977a19bc3c2959d1b0154cea998b76ab43177c568559f878a304aa99c3c518212ec61b79533176156661b2835b163554e6920953919e936065de959906a2567ca51923724e649ec6c0559f9cd22bf2acec86d10d6232c47c94671b02566e3d18694ab33104c3d18c66ab2f0f1457555958a562ce2a80cc330a562bba67fc2cb058218d4273866709ba557267ec42908cd2ef69b5820503fe2b7a5ddcbbb078e0f4c5ca4bbb99fa0f145dd474baa021d2a517ca2f13112e5e5de83c707a62e5a5decbbd078a33faa6fc5f129bd564e17a85b319bd56460f381ef015a337aac7c63d0986121a0e8cf1903a20e8a8f9c20b23e54896912921ca3e702dc8f9558d80a60942ac5d0cd21a6124c8674d238f3e348a474c3d51249194e4748652a4071e949015589a65a160207dc0fb0b01560eac18b28aa9b0ba4aa683baa9a7014ca69408d80760232ac3c45300cd321e2938c86990b14ac2948c84ab0b112c033558386c6328aac0c1df0699541e2ba9506aaff4b3411c557d92e60d6c4b6557b85a64c42691c7931a4528be5178359143955e68768fbb09324372abbc7a3081d55d63cf840eaae72e7467683cd1a4555c62f8845caadf193c91d4d1f8f3a1e7c68f556d81c6019a9b5c20d0402081c56c4efb9df64daaab5d325163155762cd955caad320fc433550baa2a542aab3cb3303f62e72ab2c36506c22c3aab1ca3d1472149451a556186c2338a657ccaf0be2119aaafc5251a0517ae2e785ea8f171e343bf878b0eee3c742f5955d8b3a1a1aaadc5c527e92e161e783d117095566327913eaaaf027404d81f6aaab04c41d482f0aaa718fc150555185a64c7aaa7c0a703ed528e17494a32a9b079c1a5554b829e0d3a492c71d031e2492506c63f053d25ce4b9835d141955264a1835d126d551e1aa8bf2aa8b271c4e185b6aa871ddc3c293e8aa8302140b1837b245154fe06a8bcaaa7b169c2d6868691b715d40c9872511b524960d68925243954ee1af8bec87870f0c5b283c517b50f0e1e783c316d14bbe1dc92ef077554e60ce82a0aa6f01040a65535832e0f7c17483baaa6708bc1198348aa634e6438f83cd123324643a448db9176236a988d1bd079a063498845eb8bd6188aa97c6350ccd19f6340867caa5b1ddc3c2952b8c421c32a94c2ef0775549e5bc83d318d14ed688493b521f1300e1ac8c02aa4b0f545b5551f86de094ca8f552384a60df4a2f55138726544aa90c14517d9547e1768348aa3b4cb425d551b8eee1e141c4870eaa33148428e816d08b1545e60c835917e95456214851c9cd3508c73455138eee1e14a88c6210e29543e024807292cf258c4b385b6aa1b277c4f085b693b327544ec85b6aa1705a4291550981e207da547c201151d480e10683cf2405541e2358cd0aa0b064c972d2e524d1540e38e818f0e92540649281aca9ff53fc1b2836115cd53fe576836317b953f61e98b76a3f71e9410291fb26b152561c49494a9f71b043a754f9816e2db2a7bc16f069d4db63ce86c126660f549b654f589be19a2a79c7770f0a1c32a78cc6306ba2ff2921d2430b0153be1ee83e505ed53b6a5294989a87350c69e54eb82aa3c623dec7d30f7953a63d29202a9cf211c19d54e58a562bb2a71c12902e153862958d06a9bf111c34354dd86be0d645ec4fb7a1d63ef47d984931f6d536e39e88d2a9b31c9446954d5978a0d9457254d38bd21112a68c4930869517e0b7834ca2bf517c4045157a2be203207dd15701f552662f4949898a7314c62b54c7a27a3fb424a912aa97b04c4a5e491b83fe0f4c48d41b39176219a0d8c1b1039606ca962c79725894bfe90d92ff085906ee04e81ba832b06540ce83f2a09b40fc7cc8495209953160d083bea98747f403c54c1809a4fd2a5fc5df28f2205640a8606a97b0ea417b4d438a56350a7f2c46b1fc952ee2958c60a9731b540aa91d4a8cb51946008353184d52de57c852515e9314e295852918a5315e57e8c630a4e315a90cd17b243120963ec8824837706ec061540f8082503aa58d1ab0869529640d88872391527e24b84bca6bf004c9af549d986e0d9460c549b86b62ba2a4ac7770f0a185c387549390e621fc221546586ae0d845f953a5809a4e92a30cbef0c9e2f82a25c12d05e95076094814ca83748ac039540f8386053401180c2a813094c1a653fd84a648129fac03327e9118e231805b29254fde24f916ca7eb01cc9f8d1fd122d4f36464868f91f21a3a9e2d3c507a20f0c60b53c5980a0f2c61453bd9f8a124c7e04f8fa77a40e424b8f8ea77b12642498f92a76b12547e55391813e031a9c0cc4518120f1c60d535f8036023289fd12f227e12547f8533f80660134a3c8f2b00e54c5e35891b8a60352748da52ef814e0a8246fc42111bd01be018806ea5cf16fc98042e18d720b828f1c42523c54b6e2b9933ea28717148a152d38b7a503a8edc30723b5479633b91e4a53b082494e52c587961fd2961c5c527213c362f58f0ca57b082c95e52a9806a45226bfc0371afd1c5e2018716a53f177ca4d48ab8b8a22aa94bc3e527994a3e1ff93f4a4d3037c96d419383264aa2928c2092585483e105920ea45f17348b24efb82d63bea913c031290d) (ReplayFast.packedGroup 6 0x3c0c14f85cb046e39d4404880f120e0b844de9455178926f61e3835b0d910b8617d840508022fcc1e283c716ce1b2409e942315d10b56b0f945d1c4e01641138403080a101c5e189bd04920b84a1b803525ee4c9c5ed8e9505aa0bfc3dc8eb110120a04a0b9148a5ef587c2018401180a4bdc1ac814515d54bde2018eb105020e2477b8c150dfe3c0a170d61f00b251747138deb062e3a541958eb1050209fca0b8dab00624bdc76582e11de1587e201840517e1517602c82771dee517474a82731d620cac3bd84050f123c0c3878701180158762608462a7db171c9f6945eac37100c90f8e551dd2125c6f5561997ee306c1ad8c42ac2f100c202831905e136062048d80951308141048a88ac2b18a432c56138bbe0cac30488dd22c220d4128800b05c9584611480930f7158362bb857d021e1194b06560f8a164efab06c6a909f1582e04f96098386045498656078b9e1a8c332515f8b82489c966946e9233457c8a441d18d821c7c3c982d306ae2464421885503a11a463a387650d2155d606a933a8d07101c341878ea56b12849f0419f8bde11520cdc19f03351d263a492b52ae958161bc8e80ac07068439b83baac030e4410b841c8337066c01652a3850a1c42399c1a125451cbe39787330b6d042e2e4810aabff204ca2f55fd806e57bc44591b4abf715d42b880990c6611ea6b3c5750ae215cc2b78d6b088e359aafcc7af2ba1238645988e0a91715cc2b7948aabef18a494055f58142010406355f38142031aaf7c5750ae257ba92fd25f0865042e219925f013b1abc2b885730a05023604e95572342042c04644358ae215cc357843524be140aaf8c5750ae2189c23953df8aea15cc9ef55ef812a11d20c8c04f087d025e8bd8097052206443dc52298e0a183203dc07b245157b63138478abd700bc039542f8bbe0134439942f22c24cdaaf4c5d125a1570606f95c0a9d30834a74548181565202af3c0652bcd45168a2825eabcf17e422c55e58d8230daaf1d2d505e5578628594eca747172c9d14a8783f607f454355df8e5a0efaaeec139028e03aa930c0df24c1576e2e78622abb347c4433840aabaf1b8436f85b6a3bb1e8c45f91c723b957563d883852b994e0e1049382aba70dfc94955d18dc61c329c1d3830201573e37293fcab9b0f8c740460f8c1e18548f355cb9d8a2fb203cc6e30a4501de03c800100ed2b0e24c8ac2ab9317d43c755c7845e0af2ae2d21f0579570e1048410905319dc34a8829055d570633c92d92ae60aba948d38301fd03e6104929101f156fe5ef95bd98320f4461c49c79386271c01655938466057c0b1959285fb2f6c17e8beeab77190424355b987021faa415c82b23ea215c43283a5039649eaab9c89f10614fbe9f7823697531e845d444bd83a612f25ddcbbb2ae5568e2e695a2a9b31924a6c4d238f3a348a59ac72d16691b9e37385209a3f1e6c68f45eb8d3617aaa8fc6e92a3d548e3729522a9d70d74a7552a78cf24a9aa5bc0331e45517e2e392a8a5f31b9c90a4f098dde517a67ec57125f133462ba8cd0992733f46494caf99fa32ba62bc4c71e11314e62b8c53296d380e70191b4a4db129c9365495983652545b755b7814e0ec409881a2ab6b111c99246cfa73e1b3a67dccfb10e540be8178f8cab6707fc93552678f42499a935d26b16b54f363d093cd0b0156c637f8ad0ab5f49d460c55ad983224ac61955ab8932450aad4c5f1098e1a1aa99d5331845569e93d926ba4d6566a9fcc09927f149969328c24a05f40ac24a902ea55f173401c92aeab4b172482b531780664c5aad1c5c50b7e4152acfc5c10b8e56762e6912aab3300cc8dc55958d621b32abec6af0d99557eaaf8d0680df01340374a458f422912ab3d5951a59539602691c58062471411f4cdf99be061aa61c9170066530a83fc04f009a41fa56dc56315b539b60498e6ca9c3171c11f54d98b8a47fa9b5c2430ba949f6a6c8c18977b2ef49b54e699cd22bb256dc7770f0a2b6c1c48710a4df1e8c937927ca65b4cb496c54d996da0f146034adb828a2b6aa4dc22d048200b26c0ce6929362bf259ac3e107792b6e59a8adb07d20f841e082c71b02308c724d4e5184d360616582c70a9e1e146c0886b11f221b443187f910ca19bc93a8e48a947310c2958af09c930fe45bb8c610f463924631869118b6304437b857129b1392661f8c5b18221c94724849712252b6e56d8e66a93b08141b28b5aa6d74dacab35495878a302259ac4ed16694996acf8b78966b0b2c1638adb0efe1ddc3c285590ace1d6c1e08b35177a360443688cb28ce30ca733c77f0eee1d6a6c0cbbd1b021e7c2084a2fa93a2bba4b9c973145d350e0c78e6699ff285c52b8a4b145229ac36a88da96b71e8c20947c78b9a1f1a4b9d57d06ca25ca59fd2650d252b6e255814505820b2c31a86672aba136426e949515b60b1c59acb3f166a53846904b3f965214ac6824adb8ace12ac5ad8cff05960b0416386350cce52540a286350cce557426c86490cde1e145de959d0f3e350ca51959915b621ac47c852b0d2a2cfa56dc79f082610441b2959715b556663cf8c610d2a23fc437841308220d94acb8ade9a87192431a86672aba1364ace95992b452d6e67f82cb05820b1c324866f06a20e241c38bbd2b46138c5ad87a523a621ac47c86951a862cfa5adc66f18c6))))) (q (q (q (ReplayFast.packedGroup 6 0x12646ff4f1f8932125478f4f93a9463e4c01b9038a94700d401c8fd08c6f17d437193dc8c6b18d431b878ea8ef037c33c84bea8171734a055473a94630faa2ad59f2b4640fc2dd903ca81b202c2c6940c92f31ec44bc5443a9762bea9fbc7ab28e54dd62fa86e308b94cae0e19536a603025405e52f98852113497c85b69a1734342928d0aa34b16fc2ef9300a2df409437f9028906f0e6441b8290a1734fe48b789149e33059437185209d27158c1fa4c578d620c04b0946f78dde53da280d44327a10e861e582d326564dd498f417f98ae239424c85011eca00bc0bf93f7201e517c40887d9074242f422f828123490e8624c900f28be20248bd850102fe125c85c84910bfa119c9f084c1210e3ccc15383a106a20a1c926844524950e86a2f880922f63ccc9e888110fb245842e384990a023d940178e931d2e428413490610bbe013499b893105560aa4303860900ea055478c80f70d1a1bdc3f888470742235a9fbc4992a52239424c827704c242f483085bb27cb177ca2651a5a16e428474cc179283d315e24c881328be403c3ed85011eca00bc130827320c24284413c04d27c914060bf849908c2119485b90bd0bba51542dd86090e0a09fc85044f3809e109c43f87b90a024efa222c5f904d2469412f417f8932125c85c849127ee16ec413817f0b0a111485b811909e613ec259868918ae3d94a3b887f11ba181a62bc17f02325694107853fa9f22a7a222c58509820464279417f8932125c85c8445014a02a400d811d1d3212440fb817f216e130462b95c708b2146c2d284870a7e1e3c2c186ab09e105fe24c95d320c205fc7b284972172111405480a5023a3a640fb814f0156421c9fb8e932bc21bfc86055e1884601340178629045216ec918946f02ee23748bd887f012e3ccca3b82a905563342ae9c49927ee05fc7b28497217253ec85b826104d2403c850870522bd05fe9fb8499092e42e422280a9014a047474c81f72b4a05fc8508705104e16ec304945591ca204c13a9454ab8f130422b55a5888a553e00d8013279d209e2ef85dd20c253ec85b4445893211147b293f7104e4184026802f0bbe16ec86086ff0c12238c47287d9102601d49138179201e54a613990a0910f13cc16584f0888b126424b90b90922045c22284890a8e13ca222c499104e418424b90b9098242dc029842309664fdc44390870126177c11390bb04ea403c01a945f101221fc3dc8b570a021112443c49127c242dca7190bb054e5782413c499092e42e4a7d90b7048e4fdc130826b201e3d94a2f8811110e177421185bb0932125c85c8491005e013ca3b93bf0966570432d90870452024c41390bb0a021f12a8cc6410a7e1232a7dc4c12bcd538e05586450541517605284c509115156a2f900ea88b169c2cf8622a7ef12649fb90bca86f14fcadd53f789324fdc1418f64a7ef1264860849721724fdca1b90b7098217bc22a95190dc65102a1bc499218242ec357943704ee403aa1bc4991d2650da9fbc49921761abc7498497217217449fb900f286e42da093c1270ffd50de285804f006a089424b945f1012204443f88a301221f64221843f0a0a507c03985e1023e05dc07a8cd0a8471abc9d14e4d8432058c1bd8e4ca7df1b94ae947f182aa1fc4a7553d383fa02dc96351838cee460c90953c787aa53ea9cdc35924d54bce3d89600a41b080490692f30a75391e20184011c8d4c4e3ac93c6a60b4f4c181917b1012495296ec57b25b94bde96a82f89e071e54a2241cd88122fb4585939a8207146c22e40fd81fa07340814efd87fa05543fe4ef783ce0eea64ec799031e3272778c46b1d953ba606b93131d7d3b2e2c092f30a793ac639895289d2b013473ac5bf28652cfe59f925683a30f2c0e84e698f625812713c29d0146553a6f5c36d1e1125e61bc86e50e2925de4bc8977005936ae31c848c9b17184430b85b69b03538c0fb40bba60a02ea5f9cd811cd126f62e685c121b926e62df95a490574d7463348178b5e168433142eb9836310c1b28af085cb16942ce862285c308c4ae342dd86c20f44360831285b718743d6837d0e290b56372834a854b0bac1a3411da8ba389c1528035286e047416a8059044e100c20293271d2a0b7416d89b917b20b5c17f8eb1050209fc77b8dab009a205ca3842db844e0b6c1698249136a4fba16ec405080e2efc1698bc0854b047416a8403080237ac18b8e551d2a39d41cc8e471d95047617d82d528ba389c6c5805907ee1014203840105c23a541528bc117e60b746f58e551cea0e641ce82a91d96070c7818b670b961ac40ff8239035220243f988350f92047417242dd85f651747138035046e50dc2008405054a2fcc2038bc105f60b54a2e8e27080620244069161230223ac16e800b137a39d490f8e4b053e3ba477e86252c36171ca3692832bda19546a983c70e3a20aa4dec2a505c23a5416a805907323b2c19082510bbe3bdc1418dab1d6207c40f18405030e05e457442dd901220d415282e11d2a0bec6e08f02854b0b8474a82fb00b20cac75882a506423b2a152c2d505ba0b6ca2e8e270806101c20083991cea487c7258e55053e3ba477e8deb0c4a1094b0d85c724aa00d4941880910260f1c1528bc485c30bec16a945d1c4e01641138403080e100418b8ef1006a109c18c831d28263ac476586ad0b5a) (ReplayFast.packedGroup 6 0x1dd428f81df059a053c2078339108e0ff40f7842b0f0a132c0f3877d0a8a156440f855b134226744d485710e3a1e4c4cb88d709d619d44d248458aae156c4cd481faa2a1dd4214851f03be1b4499295a52bc20b340a7840f0672210c432884b03ce10ac3be854503de1e1440f8557085210ac265802b0042009c00c8977149229040fd818f124a4a3c4f5481faa2a1dd4214851f03be1b4499295a52bc20b340a7840f0672210c4328849105e211442b884b113e218c42383fd03de10ac3c284cb03ce1df42a2881f1302262c32f897a903f10a421584cb0a8a07ec492881f12da1e4c8de899514aa4bf451249958ae249a438e8a3311ae13ac33b8a5892db29749348a70924b516cb0d481f93ee27b44f8865f88d6468a207c4292bc25694992896d143a14ac5078a1709d613b42ad85570ab228644a189951422287c95992e92c36279a166c3512cbd0a4e46588632c7502162d985a10b5e16a429589d8800b001417d80852bc2197a042c2cd000a10ac0e38085133e14944d189970aae1564275899b1352205c4d286c12ab1021600282cd004216a420784092c36021412f84150b660bec01582f5085210ac149870320ba42847d490a52146429c80580530bd259842859492852716cc17d802b05ea42ac80a83571425021617d8019038e00ac0a683c10b6610ac1bb91d1103e0bdca77829314ce1ccc52f892503fa02144a7481f86ee09ac91f440f85f6071c1e089c106c21e7c0ff840f10d221b442087f905ba35fc50a85251f72207c53842cd800a0bec1e0802b003210ac1668351038e053420a89c114120dfc4d38d4710da1fe49238d7f14561ccc5374d4790e2246c53b855914fd282617d81c7082a27041a883c11412267c0ff95d9142b10ac9238d7f14461ccc52f4a0993820f042158d47263e26540ff840b10da1fe49238d7f14121ccc50a4d4793820f0442588430ff221944388fb91a8e35fc4d4879908193ee61e085590a9e268c5358d7f83fe063c0d64d478782270440f8a5f14e2285498f884310ca21c448d8a6b0ab6268240fc42b0e6615441f742cd800a0bec1e085b3005610ac0e3901105ea0bdc399829314ca1b9452f899f031e1c449c3879129462982149c5b305f600ac17b83a7072e0bd420294bd004e0064215814d2b260a4c166850b22763fac829909d103e44a2166c429085644cc7ef911f2092207c84d429385f610a42158d470526172c18690e31f6a423c86b80951afe18cca158872852700842d080270b5e10a42159037208638bc8028f910b92025424a87bb0c6635fc82388730eb245ec8c0829327f20a9c25983f50cca085c16695089a8f16842d7850b1f720c3481d8f95200e1eec82887591a8d3ee621590e920463ee484890db103f025424a86330522207c9175011800a10a44e7874b202a0c3480850158852431c28590c2a023428c28590a68e9710a480a850b2021197e01580192cd1001621581c70cbe280c18e8005203243147d790c1092a3962002c1c70cbe280c190965b078216bc2d481450b4216cc4be899f0e960c74002900f1f5a42eca11c03528452ade3ac9606800b1724b3a86af0d9646e44808005156d1d2e0fd842b0a5629842ab85470ab2291c52f8a67031e1c743c9874b2a061924b38c7031f6d596e0e3865f14060514190831d085210ac99295a52cb6269c4af89950a560d744d190a11f5242942ab84951335596ead28429264a59c4b2d93bb2015596e4b983d907ca596c38193bb203159c6ad28429264a428486089730e060f641f2965b931229fc51581fb2621280e0158019029a5784500465f878216cc0158027003210acb38831d107a264c17a82f72b261ccc5019677031e15cc21489f906f6197c043894103fa596c0d687f30ece1f242879673ace64462b3bc3f907fe586c4f2567388524eec8224767917215cc28585130ecd197e0c7865f23a228144e087a5294559c6b3896730a1659d2b39c4292ce559d69dd9014ace74eec8085671885242ec28590b6acdf2924528966d83fe063cb35ce11236d59a60e3814caccf1b941a4566590e635fab31c197076d59862e68d7ea84b0c24a12565f883a25cab2dc0d72cb627fca9489e4acbb159c3538662acb7035406f894109b227fa77bc2e906920d1c3be8ef6a85f50bc79c56598ab20fd2b2bc1c301850b6e37282daacab05cca0f56538b4200648ad5651861a4eeab27c5c92865593633b86752c9727aca948a40ac9319dc33a8a5b2a5227d2b23c5c50caa46ac48b53f1a7e201d2b22c77d0ee61c42b21c99d236e2972ac6c5e92b1959060138019022a12b4063563f8e1e58f63be875aac77244c3ae927eac730354b1bc20b01fd58d6286853aa683082c9a08580ac6719dc933451591b2143428a919b0a7558c6399856aa5cb11ac97291a2ac5f19b4b16c8c90b0158ae33a9266ac53082c93356278a56149c52d95a514a5589621485730aea25ecae98a52ac47077420e5621ac4229dc3d08a7aac431e6c3ce8a72ac3f084c1f39232ac370afc4e05613870a1faab02c52712bd58061748326abc310a4ae9c1650a3d56963719514aa531a14a9455a381ae488e1059222aa5310a421580ef099553e60c28712a30f03bc8c3504d8c9e499a7c7cf8f2099441e24a9106a9ef1d543a8878ea97730440e88bfca947080492150399e62)) (q (ReplayFast.packedGroup 6 0x27f44e086c10fd640541bb8b20835b11ec02884790a5214440d68513016e14d427689368a6b13b44a045138056008401380190aae27f40a289768a230f3c1ea961b09be13b426a855914a215642a389f712ba297453881fd0a1b063c421447b80a211ec23c45079136265424a853488f7149446b44798526273a21dc8cb24fd049e2758a3480a30a4c002842b00a2049c53285570ab2151c5238a6714be10ec2208a5308d64a1c7e28a63016e13bc4a74441aa52137426d89ef129e4ba4531443b87aa0f4c50096131381049e21d8051000a155c2ac844113821fac4f081a500560064093444187a60f3c5288a3f035a13b405b895c88770144002889b132a14d424a8557149e151c2ac8557034a00ac00c966f13821fac093d2f3070a0532028c293085601440938a6114be0804399854f14464c44533412780a2001421486dd024e26540d6843b0a163e441878fde88773e541878fea835b06b42858f9527763f4a0d6c4291f9e4eec7c84127885210ac0d68127087611049dd8475a242142c88b4441885210ac821850b209510ee215843b0a16412c187913a887710a42159043061e44ca093c1270a1610a421d9037223e0c3ca11443b812a06942d9802b003210a401b8495085e21cc43e88792302204c48384790b12165421d901520924ee4a1282fb079e439c0a682f506ee270221dd1b907aa1b1a093c429024e44d48229119061e4eea093c095034e08042b985110a26049c3cb83d5087600dc24a93bb085e414c43991b92302110221dc09520763bbc89480350e7e242c9d188090b2a4604476847a824f049c81d9129061e00d42e586cf1215049e04a8573083e00dc24a842f10e621e48c0890708f211d42c485950b2e10ec25b86c70f723cb409341ad840210a444d80950a6a00dc24a842f10e621e48c088a3120e11e4af685890b2a18ac31781ad24761b1c88741ad840215cc285850d0a0e3b4409181ad0fe6234c88187970d8d14d621485348dbb10a42158a6b0e6615342a78a29149629e41e6889b132a125429ad0f50a1643c2028c8d70526273c00282930a6a063c02886dd0a4e1d9c4b69275079e27fca948969028a27924b6c52712da49d41e78a0313fe285c0728937128305144a04a17885210ac2658785271228561a8892a93ff25ec0a289fe932b10a47e1850b1f8d25b606a87a507f208040c7857111760f3c4b687c9118a49fa4b6c4290a1e144cb3948bb9c22570a3b3c7a50402558c52d84d92a5225644fa80d50ece29fc2b18a4f016e4bd23b3c3f919fa22ea36ec201034a586c4e086dd0a4e1d9cab1898913ea296c26c821707fe285406a896d246613342b5496d86a20ddc96d8a1c8ecf00ac010802700324bcc4b4897b12ea136450a84cd09ae25dc35989848dbb586c4f78a53146a13644a784cd09ae291c53186b3816e4af2028c18f0ae20a4c00285b30b4216bc2d4896d0ac626541008a052c3627043b38a6514ce27bc979871d0f2e4b041ff867901be25f446288cf097e22e43e488d31dfa14ec02885e50d661b7444284428ecf149c3b38a1709c2558a50bd2f309c225d23b3c5270402063c50b8a1501ae287c979898b12d21e5c33c8767097d287e100818f13ea29ecb108a7f07fe19e438e87ff0a1e483250bca1709c6558a50bd2f309c625d250ac95925e624da502ca0514ce28261e987a5140f08040c79242940b149c50192748ecf1d9c98e4a0387a60f3c4c58145140d26560c78a7714c229e44ca81ff07a659aa4f3c8732cc122ee43691b68fff15c40ed87ff11b222ecb1a49958e3a063c2b8961b138227cc97983ff01be260c0ab81fb0ffe200445d889d0a76142c953496d8526001440f88d78b6616842d785a913b1226e214842b21fa142c882481f831e080440f889b11ae293c97989c1028a1e944fe83cf2485235e100818f11ae27044b692f31086299246bc46b0402063c3d28581118a22e44ca889911ad26563d28201034a051492183cf140525b6b0d89c125e627d246bc53d0a721d9428584ba913716cc01580210b42009c2d785a9003225f44bb846b108625a4b0d87a50b023b2c4628765113222e425d850b0a71210e23583ff24d219e406f889b19a222ec2878538903f149c4e74293800a10a421593252a2a147cad295e10da21dd43be8785029e079c0ef81ef0a8a132c166840f0672212c4218865103e26245378a5b0396269c0fd818f251e27d4b0d891b14fe158c2ac8a4f14ee11ac14941cbab4a10a428f81ef085654543c284cb14b6079c3be854514de57844c486d1029e103c19c884310ca212c44f88631196212453b85590abe29fc52792690e3a11ac4fa853d2c36072c3cc84129093081c2b392c114fd207e0028429264a5694af095150eea147c0ef82cd03de10ac3c284cb03ce1df42a285b3005600840138019103e14ac4c0897b10ae257c2b2814912ee0bd4424896a90af578429584290a3e07bc21595150f0a132c4bd81e70efa15144c086d1029e103c19c884310ca212c100818f251e24944b4481f800a207ca8a86d108524c94ad295e10eea147c0ef82cd029e103c19c884310ca212c0f7842b0f0a132c0f3877d0a8a260c5358a5710ae268c0fd818f124a4a3c4f948578b6600ac21585650292292c17a8a05109311ac86290af061e404a40fd5150da210a499295a52bc2) (q (ReplayFast.packedGroup 6 0x10a4893850b223911e62778944839b02140e6847888f719dc90841cd839a15645198a3f2a52136c4f492e9147507362a3808508f602dc162846b146d036e06d84eb0aae28c42a384ef09b628dc23d8a33128a11ac05b82c481b7036c2ac85570a8e205c5188a37147e28ec23d864f06ee11ac519952909ba27a4974894481b713b426f84d501b6055c2ad85590a8e205c0e68a51133629344a48a87149229043ca871d031e593406b87ff0a230fe41ff961b13d507360e6899d14b214d452e41cd839a254c4ab895d086311ac3278376839b07342358377058a02dc4d2864f13510b16214842b1fb6142c7f041cd934229c429c8a6c81b713b426a84df126e25ec01080190056009c4bb89850856156c2ac854712be262c40b8981016e193c7f24085939e5694af0808501ba21140158021004e00640e680db12ed07360e682c50aca257a162c52b0aca268a0e6c565134d037621495150f0a10ac28f81ef0996079c3be8545081e0ff436895e12b4a069406e81cd0ad60b1421884e12c42144453b8a6f14fe29ecb24856f0e3a10ee21d88d88a2307ec214842b09960ff4295835d14d6295c5398a790ae2063c33a871d2972234c06f8865124a27ca218ca390a5628f2162c983131226044bd9625131625d43ce871d0589107e33a93cc858b138493f898526c623120e6d5e1005600840138019039a155c4bb41cd881e155c0fd84292a2a1e14215851f03de132c0f3877d0a8a0ff4ad28a4f149229045288571031e1e4c38e8a3109d613b452689492c9a035ca5c40dd8ab257840158021004e006406e856312ed0376ad2856301b7292c2958a4e810b10a44e795150f0a10ac28f81ef0996079c3be8545081e0ff40a795e12b4a4c94002841f01ba0734b108085086207ec1628a7714de296c93f846b118a3e4c45c80da858b07ec248842b0a8a0b4420f852b14d6295c539818f08d619d47c980db19fe23041dd87fb07824cd20e6c0dd139e07342ac95150852147c3c2842b03de132c0f3877d0a8a103c1fe86d108f613b42ad89a1133a26944d4893b0ae211ac3ca86750e3a035c46c889f251907362ac89cf000a0b4406e81cd2a2a10a428f81e708561df42a2814f081e5784ad293250a220b14538851314da13b44a98539a5d24accb0d89f08a2310a4a8a87850856147c0f784cb14b2297428884ed0a6b253497492b32c3627b2162c1fb07fa107c215846b058a3e4c27680db117a230444e886f25b214d41ae892513d114d653f89f514f64a1c1e9961a839b10a4a8a87850856147c0f784cb03ce1df42a2840f07fa1b44af095a5131226044bd89850f3619d446d896f07760f0494385591315037621489cf2a2a1e14215851f03de132c0f3877d0a8a103c1fe814f2bc256949928005039a03742778535130225ec49b81fd058914d64e784290a3e037427584ef000a073420783fd029e5784ad2932503f6144416285138852147c0f3842b2a2a1df42a28a36858b10ac2358f930589144621495150f0a10ac28f81ef099628ca162c18f0ae2107c06d88bd1182227443787fd25b2035c49f89592a92249206ec005139e073421495150f0a10ac28f81ef0996079c3be8545081e0ff40a795e12b4a107c21881fb01ba29dc5378a5b08d63e4c06d88bd1172227446292d90b0227d43d2961a81bb053c215852b14d6295c2358f93031e15c40fd83fd083e036c45e88c1113a1ff496c80d713e60b144aa40db831e08ac48985390eca04949d78cd1115a036c06e800e886308ac20f842b130626244c0897b2c4a1e74100818f08d649fc7c988c511721f2429c80db01ba049421893ae839b1444042c4292a2a1e14215851f03de132c0f3877d0a8a103c1fe86d12bc25694042898312be26244c0897b2c4a1e742b3846b13161c749c7886d11b219e44b4961b041a0d6c209408585a2021421495150f0a10ac28f81ef0996079c3be85452bc256949928a77134e29bc52d82070ace21242358a7f118a233c44c88b910de4b640c989f51456586c1dd83df03991446275847b8ab6265a149ca4714ce13bc531928709ba294a0d7c621146906b624a910a80a30f4c0ff879f0a560d94530891b0aae151c4368867148e297c3fc886311e2063c0d791a3092e4cc2002c5b30b4216bc2d48005052601440d6899f0ab6298423d8a650a5604fc4be447b8ab629842b38a670b6616842d785a9029228040e0813f12fa47ec4e087b108f5084e3d8821308f70e3c20e41ad80a211ec0d685078a0e15942b38a508a0f266c2b189a8835b0144002847908f614442838513134606b429289a68a27014423c847b027e14460158021004e006428885651496149c4bb4511ac0a268a283c13f134614944d392f324ea270223dc05108f2264428888d70a4e11ec09f898888f711ec00280510a0e26440a48513027e25aa289c1490b6600ac28982f51cd227041e8813f1315144e3a5830f202914462948525027e260a23dc0510ace26421bbc42908560dda23cc4290856155c2ad85590a8e266c4d089a9132e13ac26a89a5102e2674327846b06ef44e42859130835b4bcc4e083d1028a264a028c00500a211e4294847b035a25d42ac8377147e0f541e989f913820e0e1c187ea835b06b41bbc05108f20014283847b0a5216cc0158021004e00642ab85590a8e25dc52881452cde) (ReplayFast.packedGroup 6 0xe3c11982310fe6064c3fdc9df03a226ea3f9c029002e05323dec233045e0dd41a483470eea1ee60ef841c8f670a2c499462b842e48ca170c62b13aa26b416082e08e9708cc1168385064d198e4d989bb07922632307c8f90cda08b41178675231e1a5c03485698bfa0a1a170c6630f6626b4307862b058613e427b893d135a0b8430789ca85c319d410687a105c249cc436886b0fda227c47c918f1d7e1a5c03484370bfa119a170c409135a0f043a582e113760f1c2b489e28cc7198c4d6450f845a08bc28747b3935a0b0c4ed47ad878249d23b7c39f06620ccc8ea4767abbe0faa3a7c0d727051d361e389ba8e970f0417089bf0e7f26341e289ba8e4b08245ad462b8aae18aa170c23304620edc1dc81e90efe0b82315c9ad13920b0c31546dd8cea56ca367c1ef057918ae160855913b618ac307893d1396278c06b879526d223f447f889f10de4a3423589d1034226ec3178663857e26fa317c3c72b8518ae32789e28c1f03bc34282e08a1f0e4c31082868343068428745b3846608c41f092408b5f19fc15e45a98e9e1d743a645a18efa1dd41ec96230775165e002877d0c1e3a2a2c4c3bb076e190c76a45398bbe170430445358f3252cc206451587a22eba289c0332285144610081ff03fa2aea287c23304621cdc1df4507840202dc07d44ef9502102a274c7a3299512f610592c688f31eb49f444758f5a1874387444185061c4a21dc8bf25562472218c84f101510ae3d7951088530fe40c78e18881f1b941a643a187b63a021bbc2170f560f7420e42cd80664fc2162c3dd059d0a4e89f8fe7224a125c7ec41cd8f7a01d20e5c20516b506be1c6961e83270f6cb31412784be0a1a072c7b32b99037644f886308d612f494440db86ca246a067c3cd2489032e0c79506810b0d541d0402787a63272002d641000900662b180ca800b006401380050a4a273a015c273083900160138019005600145328527028a2622002c02b003200140a283230e260214293862112e90216013802b000a0c8c0d787128057594c0024027804e00642d9802b085210ac99295150a3e5694af0840f0da21dd43be8785029e079c0ef81ef0a8a0b3426580850a56589c53780cf05ea2fb41dd8a2b05a6072c19c89a7109603744318192819f54543be842b0852147c0f385452b4a0064042852b14de1e140f784cb2c4e578401393250eea077c16680050292269c06e846b06460c7c20e90cf077648e2042c4292a2a1e14215851f03de132cad295e1004e4c943ba81df059a1df40f38545003226244c0897b0f3a02140a4895f01ba080442b818f05a23bc41dd872512dd0216af095a51312009c21493252a2a1dd428f81df059a079c3be840f003216cc01582f512d60eec4b782d303a2215c4c5856712bd014607284ca80431884389401991ae156c2ac85570a8e008401380192bc24b844cf8a67148e297c4e083d30526253c09392b314c500662ad802b0032053401380210a8e155c2ac855b000a16cc2d085af0b5210ac19187eb1382033c02895a50f5e1c444be899f148e297c22086e507a6294c509846b06b2433a028c5590aae00840028323004e1fac06789c10ab616842d7842908560144992808512e619ac7db40cf8b4216bc214842b14ce294499295a512e63edc51f84eb0cc5021606e899a80a316cc2d085af0b5225f44cf805114c9009e00283252ca5008600285a10032036c0a2915a800b001404282c50b4216bc2488667010a001435382c4800b008401384e1010a11d42938027004207342b98509000a0b44ab189752492158c2b2854d141e28fc4cb8a3707fa05743cb818f04021344274927f146611e44a24027804213bc0138475039a021400282d10852033c23384e3099a01a4218820b24ae2324467866d10de040406b80d50876158c2b296432c35033e3d085270ae61424ab189752492158c2b2854d141e28fc4cb8a3707fa1b6c99982010e3a23141bb80cf11a513be0e680850ae600141688a730a4a149c53d89851476158c2b2854d249229f44d28a6d1432063c1fe815d0402138c266933312ae296423cd25b1189009e0138475839a235a013c5fd0042021400282d1004e10c41059257118a532433b8e7308ea10eca948565133911d65d48677019e10eca94854d14a910ee4f684cd13d1033e33b866f0ede1d942b984290856063c906850f0f92033c265856314ba27b4504961a8863149c2928573126e25144ac92490ac615942a6894312ba24ec4a983fd0db61c741bb84cd12990dde3d086750875009e04280210a12009c2b185650a9a0b1c4cb8a37140a2702013c4e3004307340428509000a00ac01080270032292c2928527149e25dc51883770e76153c2838a490402063c21885fd0c362934b2694c912921364520881f07821e849214431885253e4233437785a249245088377027e15aa1bbc42b0e662884169814513f9073604281cd09d6137c2ac8817058a14442ac8085039a137c2758817058a29442768949149a59343ca854714921c741bb85730ab6266c0fe818f19fa14521bbc0d701aa592a162c42906ee0b1423a84970a263f4a1bbc42909de0ddc24a8fe90a163f720e6c1cd0aae28c20e6c085039a11e424885590a8e205c4a284dd146e28fc51d84311465144e2858fce88eb10a42158474858b126424982c489df)))) (q (q (ReplayFast.packedGroup 6 0x125c95e4429ac2a45ac9ed4335927a0b1410582490f420b8419a8429258e035433b869511fa1fb4080802f11e647d444f818907824d8482682e10ff6272a214c9cb085226fc10587a1266623240c484150c1d10a64e582e101aa19dc105904d0da220c415792130c9619343d0856f127222843f7810101fe013449a842892730b8406a8677041641343688831055e484c325864d0f4215bc9388ebf084a014c49c8429257924e6170880181aa488a214c85d03120f0417083ff044600bc28093d50e3e1f7446c809703250cd621482c593aa0b142ad898c858b24f449c8249058a272c4f187950aea26ec38f818d03fa0b8406a81a50cee0ffc0c48233045e2d7c307885b10021dc48de814f066a0d1c4db4939858a26ec4ea818d127202dc2ae89c8927307f417080d503120f043fb49378ab2289a40bc55913a9182e30493c100e9055e0aa81570c150b161708249102e1a240c482a7058a278a40bc24905c224f497489c90aae27520d0c9bb03422742124c2490592276a124c24913aa06241e088168ff74b649538d5324c24f6c44a888d0fb62204a0f852723911eb64f187fb136d1b464658e6088531eb40c4424993b615642ad82c9049206241f881a109ca24e2124c55b128e0b240c483f103420b8406a83ff0b4616c44e8898d13c6272c4df85710e3a063c0fe91b70cf21e642148865029e234c3688249126e26da4a3c18905920fd249cc2e1128e24e44a5895b25ca25424aac0631e01254e3d0927e929f02dc8ef41b3831e49740d9891a929b027c9a78dc729111cae395875a81bb19d406e49498f2a193c998460d8f0a1ddc387460ba94a56322c3c60d0b0e182a2f8c5f12b91251613682bc800b00146c5472f800a1cba0cdc0050335250e00295dc92830014aeb493f800a337a49dc0052b2124de0028bb092670014a4d4925800a3bea33ec0050cf9244e0028f0c921700149c248ff800a4cf2476c00522a5237e00291e08cbb001432e48db800a481a46bc00523cd2306002915482d300140b4402d800a00b22dbc0050b6d1d1633a864f0f2a1c7406e89230e89226e6ed8bec894b1294a554863892e126483b4331846608bc1988a0a89a313444e4485787ca278a217c037085d186e30d86e32941213e10484128c5f1e64317444580ca1112425c4952bf9040e2fa8102909317344dc407b82c201ea152c20d1511059e0b382a4908b1b7c7454829825a585a075c005054e0b84075481f87fa52e207dc20b01f51ef601c88de8e9700d4736473f8452478a331c0ed2b090cbe85f817f1f5906261978567031112f63d084bc8a1f022c287440d8dc63a2a197c32f0ab206221cfca2d1086282a198d23f12e10cbe4ea832f046608c40c492410cc61cfc4df91930e96258c29589de865f27542b7898d040208cc1188189248226ec0c6840d05c20ffc116822f065e3fe480682ab05520e7c4ed87a10ede26dc3de8330873f08cc1188189248226ec116900d073e0b841178ff905520aac42289b7105215bc17083ff046608bc3d2927310da21940ed881f11a5211617082a9055615bc1ff8844865f275419782c7102f49d44df4331846608bc37b89cd0ade0b841ff85b50b4616c42d589bf24e621b40ed814f02ae0d1c1bd8966865f27544c68201046608c40c492411376063420682e10516009400b893d01860cbc3448331102e3eac05b89c90cc24fb4859481785c20aac49e80d50ade0ffc1cf8817136e21163b787a510530b244df48178ade0b841ff8233045e1bdc4e682c9137e1e94939884310ca205c4ef43318d12005c01280c3127a26340c4822f1f3e02dc4e4866127da41c2197c2e1127a03544ea856f040208cc1188189248226ec0c6828b0e760a9c11789db059e1e843de91f3136e0cc4197882920be171c1699282865f1ef44db81890f420b8433b80d50ade08cc118924113760ffc2da85a30b6216ac3b7884502aa0cbc4b3838d213d21162b787c9118a495a198c2e101aa0ffc119822f1f3e3eac198933a881b103417082c7059224f44ea89db0fe7484c41887b39196495a3a6c3070d624e8a206c9d5046608c40c49241081a26fa38cc2e1054e0b3a206c73f24e90e963cc929c866f21b4205424990ca47d443683ff01aa082448e8197866e076a0c9c3a30f660e920c4c193046608b44df89e3032e10344c6818904920c9c4d94249832626fc4f18197081a26343f98189a36e219c478886510aa21b40ff87990b6a08cc2d185b10b5608c413f8281031226cc12489bb07721df438c8773243a1c34a86418985c216d411985a30b6216ac118836f070e0e244db896313be055436a852b13aa551426a89cb0aea19e4947939903120edc4dd440d8326278c0cb89bf0f321d344dd884506a209fc140840d10ca215412489b3070e0e244b189df0a56156c4ea42498e3e24d4119822f049226dc37b884306f627344ef852912c509261708233045a088c117823105a64214806905f21620e8c7b1828b0492489c0188097101121160a487f313651d3611982312cc5065e4df823304621d341e983b7032e2632421c233045e0df4b33474d8e9a26fa40fc6d12a95205e36988d28fff00dc9ea47fb8ff626ca0c9c1930f7a26da0c9c1930ffe1d2c0a287eb13be258c29589d48fff26cc0c987f3846608b48a34193870226cc4f1838d0702) (ReplayFast.packedGroup 6 0x235443b88eb1156585471d45a1838e158c5a341ed860e0bec0e3830b1d920b442da8173030a24f40f68e0f168e1d6479f8f07093223549c5887312b22ee20f6c1c70f0207b402085a084570c2c27f822b0b663b22115c15b05a208ac39986c4896315dc2bc84b08e6701040e382fb0f0207b42d0cb47082a0fac1df809f003108ae00384ff0b4233341158e371c8a109c35c86ff0f721cec3ac86c71c7e240439988068fdf0c2c75687ef04e63892185c30b04ee13fc18548e19c6e142c137430b92ba39141858e25038e23841378e3712b60d4417d81f30ef215ec0f287870e22142c3818d3912d2061c6cd817916a525a601e808b10792576470830d1cde2ee478385cd007210cc43e87db1d3209ac6e6495b92b62574755494ba2f64f42470c3510f0e1de438888e106a207cc2bb857b03ca252c6294967a8163c1a470c3510f0e07cc123834d12b60bec0f2800702b61c144b3830d0612383c7978eab1dc204b412582f502e6061c2d38f07295a4a7c4708f1492cf001c382815b06a21e1c0f98247069a079471b8dd31c3601040e2812d107a0bd40b981870b4e38aca56929f1c5e2386470853092c71f6ca0f495f85f64b424abc57b0afa255a4aec30d1c35256e18082ff1c89256645188c292af17bc22e49518a1620dc96793ae92970a0c0c3494786aa33723f7c7ef1dc20c0c755493d9b9a0c1c6d1493984e2001a49bcccd2905067e2bd857d033d24d614080068f73056c3dc48e78b7e4bfa29dc5c1009a14ea45cc6130b6d216e41b88598ed638ba42bcd9d1b7620de28591c8902f384c71f8e2f1c56374c71b88d50a1633ea3fdd4991cc51fce01a93a28fdf0c1c1878e908fbb172c18395948ed715ec2be85ef0ed51ee673c8dd28f671abc71b476b88be1152399c6270c5238cc5a28e168e330c3c38c4721902631b238cc239101e203448388eb0d9a165490546bf864a1afa362ce0f060e377a361d1cf261e498235fd2d10ba213fa307c3930e2916d679783071d3d16ce1838e208b630454a2c45a38b5a167c33345a18b7a1704722450f8d5e3bd227ec18f0ae2035c8cd865e89a3529c56b83c715b10e8e1b685a12a9a0d2c3b987b885ab1ec43dc82d487430e7c5a6852516910e7e29384fc867334c42938b3a8663158c5a142d38d62170c3a186290d9a24048bd8835106d0a2e07480ed11fd092e096932a84932374a37422390f221d44839173162d0686a548197a9c61cca00bc93d002e26cc0c4822307d2263400b8197044606842d989bb031a06241f282e104920a9c1678189078216d42d185b10b56136c4ec87a523e61342111c19713c506860c489b310ae26fa0cbc2491386135c26684d5127a005c0c482e113b619dc4ea81970e32082c826899907c627ea0cbc2e125d2272200bc017046608bc0cb835105920684111824b06620d844c3923f1435092e19483570d85088e1a881d78c3a1c4a0d0c36306aa0d7c1cf4197802e0b2400b824909b627540c483c129d226fa00fcf8b1f7e0c1c7d4401793b6007c28781890e32106420a801707420f9c1d187210b4616c4332850f0c1e007c1708233045a088c11789b7137624d44f182d305161afc362900b1f524174854824b26e2517a00bc189082a0b8433b801f0a1e24f4012801701860ce40d083dd074626ec30782e1046608b4111822f0516075c4db8935131a082c169818d20163ea482e8197006a172c1258723280d0e8e11990ab136e0b4c4dd41a185f606241f98397003e06844db43398f421e540eb89e303120f7449b41d785f606241cb881707e5065e17080d503120f041ff83a310b2217442d885f108e20bc48e819703ae1dac19c4197832e24323d6c7950c9e4e7237bc0b725391b463ee93d4803f007c2da85a30b6216ac421950c8a1f007c2da82330b4616c411785ab06a2143cb33950c8a1f143c1aa89b68a1f007c368850f12c51b462da85a30b6216aca86450f8a1e270a361ca1b06a628b20d0c01f05c224f406a818907fe0a9c16789df13b626ec0d084190cee0f6c1ee8571131a278c0fe818f0f2a1c7498a89cd0c171b8c388401f803e0d441ab8363046608bc4db923f12c5007e17082a7031213cc00f453ba44e00c44048811101645843ec8029a2e651c4194860a803f09241198029003e168c01285b1002e183c29d86c10d861bdc39086d10cce13344e347218312009400b96568def06241168025002e1bdcb2b8f8a8def14ec11686c30d8206242d185b10dee409c3ac86648def08b4119900b045e3fdc3078249096638c437b902111ce45ec8b093d105a65634260901e8def18a4116865909324072368c30721523ea40bf95f728bd14ee49e82e1054e08cc85582cf05f608cc014822f002e14ec0a6923f03120f044ed89b7131a1e6c16981fd13760684a8183dd13c514ee3798233045e14ec37b923f12c614a44e6460f846608b411890831ffe0c1c849453b83120f9c1ed87ac89e7105416744718c9e49aa19ac1fd11d10b163fc8d7e84930924162893d066a10a610587a12b110cd61248335127a272c162820b05c219dc9388ebf085249a493382e10fe611bc238842501aa088c92b9223257a39cc462802f009e16ec2ee88b90cb246fc4738721012e13cc29d4429927a092419a89cb24e20b1417087a10cee1ecc41888fd24264e7434b85bb0852)) (q (ReplayFast.packedGroup 6 0x48e00a81230bfa000c2bb857b0afa07b413786a909e215942b181b312560c2c65d8b890cea2ea20d9c0030aee15ec2bc8d371a7632e45d18d410a160e140d98d0486170e2c1c28d030a4e2ca2137c0030aee15ec2be8cb51a660e2c19c424b800615dc2bd8cb70a4e32e20f6c0030aee15ec58c814503cb32dc0cfccb902ef14945f64123833e08ac7178ee700e3000c9dd4019806237e200ac22b1c42000c9dd8eb4800700541398071003207940f682fb038e1ccc0018e1b1c5e092c3c040038e7e01c40f2801905f6071c39980031b9a36bc2c885cb007214da001c07103ca006417d81c70e6607b400189571d363c54773824b107a52dc6f9801310fa204c35f823b1e22523473d400380e2079400c82fb038e1ccc00a81f30ef21e1c003870d02b6000c1238415072a0ca41a79471049645846f787bd0f7101c600c873f03ca00540f682fb00e2048c74f8dbb038e092c41e80311dea37f4009936f02b621cc43e827122c2204c3fd82a70476164c73e41238e7e0064038826f024605dc003960f1b5d05de13788370e7e00640388123002a09c472e412380724dbc43988a3106e142c0f2801505f6071c18586af0a0a002c08d84432a6e3334003812304e2215a091c50b00724dbc43988a30d5e14140058443199a001c091850310f222cc48388370b9a07941e08015062605dc13884430bca17842b68d891baa14c429686c70e3a1e5c37d453183ca15dc2bd86f30d8214ac6bb87590662126473543138a1615dc2bd8b5115ba14c437e94a2861700546e68e6f2c1e24e2137c0710e7e21fc43993b31112204c7838daf0b965012038ce2b0e7e366c71b8e45002a52dc439887f106e583c49c8e1280331cfc0b9801904de391471b8e2b1b361724019843310e621f443c887f11461f6c459883700e109be0b9826f1b5e3bd4018830b0a62258c45b430b9e0e1bfc2d0800684df05cc0f283c103da0c2c01c85cd086621cc43c887f116609bc79783131b9a142cb078531107e013c297879d121e110c2f2870684df173401c843310f222cc0b9801504de36ec29884b18dfe24d2137c5cd007210cc43e87db2ca9006639f817304de00647838dcd0d8a2ee200cc14302e600646d78ee7188e12c43ed88e50ed61fba00cc5cb002a00e4219887522e600642c886c50006001c4ab82711cbd16462c88db112ae1fbe00386ff0a71006601c843310fa1f6c00c87ef1b2a36c43b5815a8fdf011c01c80748033006c0f28015038e006473c426f8e7e05cc7228e2b1b3609bc01993a5296d1e063c08dd28f733c54707878192ae056a362c0310d8a4dba39fc27f00291b168fe84b08d7f12643e345b5a8fe182213cc03b021a46542b2939083cb09e40f284a992ce391213cc279095216861408014896300c49e444a983da3a44096801505f6001c0ad8ccd1bd20714a9b81851d9e36a437f8d8d296d09e625886af03ca00540f682fb061e386c0968e2b0b9212a4003815b1ba60714a9b81850dfe366c13c94b71c7e21e43a18b60895307941878e2b002a16d4439887f0b4212a22dac5c903da386c00a82fb296e366c01e8185107a07146e985b3806e10ca2d0c1e5061e12c42be85a108c620dc71745a1861e07946cd84b11c560054a5b887310fe216c254c2711c25047e6cd94b710f222cc43e87db10e6228c43f803302e6216c038cd850d5e15b413788e1009e14c4282843f0a5e01c437e811f0246035c10584a88963079471b8f2f061e3b5a0f2c273002b0c2c76480151d5a0c3c2d94015861607b4746812d002a0bec0f987870b6a0d3417a85ad03ca2adc76141e586163b242588e2105f61e1c0f68e8d03e616d41a69327072e071c0f28eb51d7639442d08e710b960054357857d0f763794020824b24da061c75c84630e7e17a475b45b584da00522d0c30b03da3a3417d81f30f0e0e9c9938b59069a16b449344b184ee0056185857903da3a3475d8ec90d5e109c17d857d000e33342de85a1002a12c471082451bca16d473882290d7e3b0c2528eb90c663ad440396648d7f0c2c76485bd199a3aec357842716ae23746b286088b6b0e9c8ad83ed00260afc14e44b1802a0c2c76480070b7a33342bc8ebb0d5e109c2bb822502b6071c6f28eb50ad612c424884a71d8645942da8eb8802b0c2c76480070b7a33342bc8ebb0d5e109c2be873b0eb23b0c00a8e21044a056c6f285631aca47dc3638eb91b6e240200ac30b03da3a3475d8ec91d6a1d6476185a1000e3334357842705f609146f288d510e62d5c73883a722b6004c00a94908b6b36dc43945a189fe0c2c0ad81c71bca12c42ea41ed861607b418283030b4116ce710822b84ee13fa0f6c2d10fde0c2c11581ed0b661afc71045b3861608ac0f685a1038e0bec1398e370b6a374c3628e2b0b9200dc39989570b6638ba399c01126311b161398e37030a366c71594b710e6228c46188588b6b09cc0e384b11c7e170c2da8173030a38ac6cd8e37038e00cca5b887310fa228c3ed88c304de38bc026895700e2006c079930c8b6b071c2588e3f1c6e15e42be9537003a38ac4ab8e2f118622a443c842d258612448fb8e328b433b241398e4483db071c168830b05f60c1c2da8ec903da3c1c2e680390b421b14a9b801d12ae3c542d9d25f1185168678385cd038e15dc2bc85a10ad61cec3ac8f3f0932) (q (ReplayFast.packedGroup 6 0x24d631c893a924f1c0484b43af8c860eba492c647102d246e09785a08e6f1cdca6243af875e0a7a487c3bf07e119861f486610191116e001845a8df71bec1a581a29213004400d91a922b5240e0f9833890671d4c419437386e61c3a470d3e72a6d0dc61b892a091b732ac4a38b3291874b7437585b6916f11342fd48b59e5601d242dc043272121661038a8490af124427b483f8e6a16da419c75701b5207e37f8fba88b312a422c48178dda1ba42db46418c82036a3fdc79b0f3a34f23f7c63b0b6d1f063ac83f48f7b0eb403847b999ae0d5c683451b80c6146a3d9c7b30e0a1c0c88947b3a1aa1bfc868478f8e0216f462b466b888610e433547878de210e23c0c423084a43f238bc7171f9109be123805904de0d0c22185b68ef31e9c3ad457ba96e1bfc2bd88748ed725040d94749899613da111c6ff044652da39fc04d0bbe2e4a38bc7011f991bf6096802c8df7044408280708deb1bd47cc85bb1f2d1bd62e085c71fd91b2ea328bd917ba0d6c5f646b9953a2a641ad8aac8d0702b4016465185f60bd22f9c035234e17ca31acca916220d6464b45f3806a4c022f8c8b30a59179631393ec8bc302a405283128b4309bc17a45938c82123a2c8cc37185e1494619457d8e221b7c17a457ba2e6161a28dc51b25f515e6054848c8aef4cb4999456d880a058c03840e981d2038427c43a385d20f641d1438387b20e0a29bc0eb057914c615894e280c316f418391c480bb018402e80708a1f16f48ac450b836a01c2282cedf060e3a3a281c0a700e113fe30e84b987121c4a25bcc351856193c61c44b586de2492258c6e30e29000e00189548953000c2f8446f8006578a231c0032839110e00186348873000ca7b43a1800636021cfc0031c4d0e2e00192f686db000c341408d800602321a7c00312fd0d2e00195568673000c8a2431380064682185c0031e3909c6001871684df000c96a41f780064b5a0f9c0030be506ce00188da833f000c8cc415b8006465a094c0030251048e001917481b7000c3c74071800607da00ac759010d001e4a08710800701c4003850b01b6048c00a8465061637f401b830b002a000c3bc87871e5e056c379871123720614358826f0365056e00185770af62c640a2819e8247583400a40db81b6005407dc4ad0ca1036e03880070a16056c6fe4087895619a2038c08701b601c427f8e2e81b7382400a407180e20c2a043c30b002a15f42318465097237cc06d84ab1e22021c46a40db8afa005423285771d45021e00a857d08c6000c43e881324aa09f4717400781b6021c00380fb0616000c9dd84ff1c6503ee1858437002a000c57087c1277609d41358816800f15ec2bb80fb000e048c58c400781b6021c07d8007000615ec0918145196d001e00a800702b606140f9870504e107ce75c87c11bc9036e00187790aee15ec3c3857d198e358c69880db0e220d441c2892b1a29036e00a808b0625021e2bb857b0ada15e425b84b5010e03ec19c834f16860cc42b280db07161e5c1d0836d26662314467885508722d4c5a7871d073e07cc2bd878706960b4417491bd164910e610081f30af615b43c385790a5635bc0c78efd19d60d2c16882e9237a33e21d0cbb70a562b721c5cd790a562d521b6c3510af615b42bc879726662314467886f12360e2c5a98b4f165e1c741b6839f9db62c721c5c2010af615b42bc852b1ade346c0c7836d1dfa33aa06dc1f30aee15ec2b687870af235d45a88d6b1aee2ed438e8793031e07ec40f8ce907160d2c1a8836d1a320fe406d83d30e92219437a88d2871707ec2bd857705a20ba49888cf6869f051419cc0030af62f9207dc0150ef21e1c38882850e19021e18580030af615e424a849308d634d466580871ade03ec0a28b4e81f715ec2bc85771ad61de43c382070e1a11e42fe841f1ad9021e2bd85790aee35ac00a80690f3a14ac07d8b4f010e2b1a189c5770af615f41898d6286171de43c3857b0aee0c2c19c8b190e1a4a8c00a41b3800606ca19ccf0706721c0c2588eb48673000c3bc878706721c44a904339830a0052185c01501160c2c3bc85770af61e1c2be83391ac62d2c294952b1ad10ce61858f070a1e005400187790aee1e1c2bc857d08ca1184003870d1dce16f437f8a75067235f4312846f1dda127c243433988461b2c4808909100e22d421c852c861700543bc878706161194386430b802a119418543138af615f41d0430b9e0e143c001857b0afa001c2de86ff0d96240c8b9893706160c4c1cf8b4c86273c1c00386ff002a15dc2bd8313022e2a2a189c01500d2568a185cf070dfe09c60019520845717a4403412388ca005609180150456000c0bc93bb1e0e005411580032776172c9c68019009e311a115c22b1b3600540018e450f661c0cacc8e2a8497202c8b99448802b0054091c22b1b36000c9dd8dae823f1ae41734015802a08ac2544015802a048c125800306162fb437f80070af615dc6ed811f0b9605cc00c800304e24eec72e411f845638dc08f8e2a8617051400a831906420c2c11580030aee05241898e371c3638ac7128125006652dc8dc85c910e621e441a88a3120e0b9c9d788330a52149456f4313800600c41408007199a56c2185c6b10d5e09be18c8e9e849718843bc87870e1907b60188ad082471de43c381230e1a07b20d9c24b161d) (ReplayFast.packedGroup 6 0xb2442d8c531e122fca42dc6a910b623ec52bd4a112eb1b8c4cc496b808657ca47dc99310b71aa43898c530d521a7c35584e109ae119c14382c9058622dc30d8f09059651cc47d92d10b3a216c2a784871f6e159c58d485ba5a216740628ad7137206842438fb721d6216c58d81b516220eda47dc2fb04860c940a4831f15ae03245378fb714ae4f8447d80b712ea1d6c4b54b239a2234342958b2a95af2b5c021897295af562caf9897292d725ac56b8bba963f48b43034b1da1aa4344866857b1ed12c6ea2b953696230c5c09685a0961f403c180904096032c0418683011e9d2c067b382ff1eb12b8e850901d060e4382570d419064d2b7639b856a95b3455c8a444d19776134456bc52b14391346268896b166e0f145934a1d972e2872563c55b01912b0ea2e80a90912006c1d04ab78e063c3a545c7390fd52a2608a8431838a49621b5c36b086208fa39cc6a70029190e321873888ab579c22a4a878ab219a2542c12f05e92a06257939094ff502c8664a7d995e2974233498b9316119a28dc51b099529ee17d83f483c7078c0f88186875f10641d780da94f3078491e4a77889e019a53ac5ef08b529ce18e8cce85330a6415e4a718d0a461c07795c494df293455444559e12115422b85f5069929b6a44952f057929ae3428a6781de0af2532d2c90b6d298e25694508947119c26b845c818f128c0634a618ba6522252fd23303ba2cd252ec0db09521bc2520ca4108cd296e40b83488393072452cc4ad1921295e7dd8fbf1e863ecc7d486ff262d29562578c9094a707a415e4111895e0322082c105022204a22f8c8790dfe17c2528c11528a1293e9b491e91d7d24f60a5893c949b2ab4525c52b1505207e40f8fbe9493492c2334123820a048a523c44709ed290626c845c947f2be44958aec942f285c4cc4a3d825e0bda51dca37019228e63d88e80946f086c3d8841c943b287467783cd1a4928d651a8d0907aa2e62332c5ad0cc928d61e883cf174d28ce3cf93491aa528c67d683071fb128b60bf90be9457066c0544a299a2e31dc68e950519dd289e5bb818d1821289633b86751701145628a8ca517160f4c6624a23943e288618783032181287e8208305201d145628a8d1307aa2e6a28ac3cf0a2928765cb8b9e9437147c58c49258f121dec38641318f0a2492097c12f0261286645b88d68e1f1b9438645b58b8216d2301c603091919068c791c726d118f63d3870e8c0718f432045398c0614e250bc7b10c15284e6f084991d81218e83d88631f4128463b292b880f301e44cc499b933630623a4c4610e91283e56d843885f30ec4a1c82f89417306c4958c3e8ee71df43b9870c9413310c5788529187919962cf8664940b110c3334a03a886319a500cbe917ca27fe2938ae693fb311461f8be116de4b1460449fb96ca2fbc1e68bda85a70c1416949f7893227da4fac20513e9023604d808c923707c448d49f98b8e58524a2c6851289276e01b8ac286f31cc44ed42d586f20b52253c4a72be90ece35e83b28207018c0814089810601fc0448017005907ce12381f2917707f445d49f78c52591a3f8c3fd0fe127d633b939a811b006c04640978452025a4f9c793278d26a64d48c269343268460f49f19a1634424f7ccb31a5e34b45d08b391a4e27b60fd88e893d70d1c1a68233102d27a65988b231602541459649e586be2d023dcc7b906a655824f1c36106ae33624f0cd5d19820d8468648db91b627845898353163d27861ac835f1931277e9d4835306be2c6a3b5d3a70ed504c6098807093b70bbc1dc49d99ed612647b749d193a2276465583c919d9276676983cf193d27465ce8ed3172906c697681b083a332346398c8b18e2074463a45438a8615aa4e7c1690a4127364e68f4909263d2a4e6c499092a3e124e5cb8919460f4c65e49c98f2e4c824e3cc19186e0d845ef49c3986e30641ad8bf4938353fc57e953b184d26ee57c8c6306ca308a461c8c301b526965f789a517b926e69e282fc82830504a928c289283250474549a39346308a054c0a9091126764ce8aec936f4c944cc49ad83fe104a4d4cb7b07a631aa4d3c3c5282919764228e8b0efa1b8432e8966934b0f4c5b249a3a9fa31924d0cb7307a631624cfc79f0f3231aa4cecaff07a62b4a4cdcc3907a62db20a0c3d1079e2df209ac141026a00b24cccaef1866149c6174997a3da16423b3c76707e926563c98c449327540461b41f380b207ca0bbcbe902ee2f92217caf1187a149c61f43f183ce02b446040bb806e02ec21743b3876604c417c4199877a06642d083b886e30fd41f882e906e1264637585fa916f1bac45b490f8386243c1fa498b80c6059422e48158bbe2054a3849898b821cfa4c3c5a508b9243e18e890e930b0bec1f549838b9a53024c0c1c924d925fe227802c92fb04a4016497b809e01348364977a77a125c8a84975863e0c941dc87372b7525ce8698fb1093243324b8cd2924ea34024b7c1650de125b669686c11a5d17b62f686f092d7134457149678f521d6a4aec95d16822c6c1ad8b2892c71af4193495da8760d641b28ce292b71744a5749598b9e199a4abcb05190a322a4aad5671a5120fe2e485cd29b241621dfc3bf0e6220fa4a3c7850eee1c4239ac7310e6a001249ec13b005924963be892492730c841ca47bd8f7a0e7a49bc9410e19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32de0348caf848e0a1a592c28704df094c16741f7a91254bca1485a3002e0bdc13781f703d232ba523c3c317b915162a28b251b551bc665a8bec8893287c2338449148e1bc265acae70a562fa2658c2531e1132be53682ce99531c042874ca7a0521f1c8704c9f89ee327622f84ca993301fc12c816b0cc52a3e1058a8e94ff29fc80d4683802e1a0c2334c9784da493412f4c9588ce135422e4c8d84da3c224c5c98b030d321e49d8186990b184c12d828698f704bc1784c77a9be147263ac44d0a39294e52992c898e7211ca754c579982149465f49f7ac620fba424c9f7109241042de903c988f0d041d580da9807100c178431b83360c6a5d8c6b1060e2c1e9eb82389463502c5184b03976214d24abc95718062c0c5834c0392ae32146434c018d821d125ddc76524cd2ee680b9031060a415a5dbc79b0d292c0e292852b160506b60d686ff1f92441c87b4bad9f4a24547e84b1b86520e520d6c1ad21f50a361cc828c8d931bfc3644105aa6e041458d4b8da51646749f54905920a51c2264c4c908cd27464e88bad13e214945c68cf2943f287c2334bb18802100c4dc4ba59a8a0f545d24bafa062292637f90348ea7135452445b3a29e2d0c01b914f168616cc43e87e5017a50443a94ba7a05e453c5a18495035a0c1c8574a298cee23624f4c92b145214ac4f44a1f888656a406d485b974240bc50f885b060a405c1118f4e9743502c5108b428fbb20e42e5823f273e1f725cfcd01079e2e82510d40b144126466958d0117424a6463d445188a226422bcc5790a4114162828e229737431424a8fae835b06b47e64b959e4617249274b93838206e40384535823a502c71143c7878e14d2341c4f708961324260868290b7216c7cd4b878dfe3b625a1d02b215a0c1c87d4b13a64e2c8435ec6bd26ad28666558c9918e22c4c4fa8cd493ef21242e585c12259278681a87c721f51dfe3bf8a1886f306241bc83b711da294a224c467089213da4eccf59060a3d3a4cfc3ff2ae911be33a8f02877b0ef4179953d08dd0ef61de819903d254f454245b3909216ca4a8c71d25c5252e25584fa90b71254827477da0d643c4856895121e91d4e04a90948af31df43c287891185151631c85788a2b125424c913c89472d0c1aa83631801122e5f08c4306c62bc218dc72f0a89040e08187130c3a040a0fcc033009a4fc2081c85b027e1a9c354828710b6122c0b18f09247e07e408182c912960c6c251450d933e32e2251c3c1030e08640f2899f24ea557a245c6a903f2040c164894b0f720a1c9b594ae83f31a9c4fb41038d4e14544fb875307821aa414382c30f52135c42d84eb13b20b244a58b8703c6206453c8467295e0c9434f883309521674081807103f21b2c78484a30036153c24589e105261c0c2868b2fa4ea318a286cd1b173e345c63b850d1a3927864f08b1fa4ea27c24fbc5150f52216c4fb8b1f2c7a4a4a58fc2c90d96252a4fbc14510b527662b18514933f34fc1b08d04929714545c386a910b605cc165868905920a1c4cf8b1f16a6135c3538b932af23edc59789d90f521cec344872b13ee0c9437f822307d6161c86f908d072e252c46e4b938d520b2c5c382c9133e1a2442d8173163e2d4c2758a0a963f3eec7d98f431f3a16fc0198a65809a177c58f499f89ca2e5228ac6a70a29242655480b716ed145628a86a910b6242427582c9050e271c4e1824326a648fa484cb930a2a0b2c16482c312122d4c4cd8bc7153e30644cf929c9213216c5cd885b10321aa4143856b028a04dc532923f1e124a4c37486ed233e2d64251890907792e6e0a283f4972f1c0c3828fee9727139427082c9163b30cc4cd95ae8a2b1aa414382c90d1214542758b9313362c7228acb9705860b245c3856b0a2a3edca7186a910b61a240a283f5163a52a44dc45158d121aa442d814507ea145458e4b9789ca0b245cac4e12b592e4e19283f4970f0b2c92c4577995632c45c38ca70aee31ba5c5c35319cd2e2646b875a9703000c03880a30059299616486ca8caf52c432b47b98f7229924f1cd1113c63292281c0a30a0529965f68c9506b6328a0fbc1f714c92d861a5930c96bb04b41a74197832e1cda5a9c53f1855216e42d8b5316ba13ac16482db16892d7e7848c9a96bb216c1648b5309d628ba5a9c6a716a52d5660c8c07078e30e25a9c6a90586216c5a982cb0d122d745aa8c2b1f6e538c5af855b0a7d2d7eabc8fb31e8615ec4fb4b5d90b62d4c1658ac696ab13ac42d4b5389ca216a594c79f2539277e9d489df16520d5466b4b5195fe300c6144b4f95a60d645b34b4996922a0a5a5cb4b15f12d368c7953f02012d2e611835917f92d26a1f8a9c968b545c57740ed82da03b24f2cda71b921d0c6e1496392c62b82246c48d2aca27945f64b4395d22bf41ab8ae6946b0c3c87040ed81da561a4e5ca3513952cee4ec8f42891b560c68340a5814a123259cd1ab23690fc6427927724a10d261a48347102e07bc31c83f0966f07bc1f84b31953a2ab41b28a82964b02940384b11964a2cc45888b3296630d8c1af8d20965f12447db84d70cb52cb660e8bc524d23082395c9670e5656ea595cb6b016e2a72593d221295202a2592cbed19560d945894b1186c22d7256bd63726f254fa4fbd0ef212643847b889f71f7d23ee01980391ea1216e35386a90e26) (ReplayFast.packedGroup 6 0x306c6208b6f187e19dc06f81ff097d1cde0bb92410e76153c1f795bb01521d6c3bd815a87df216c4e885b2833f24d409b8143028a0fac0cf814507d61cdc26c84e32bbe02a41e084e307dd25de74589678eea58f249ac3930b211f0e4bb93b48d8b17243e14623a06643e47bc86c520e1049e2d3859f0c46049a461ca7510b34a2c14344a98b7a12a23d4c5c10b7a16ec82c472b995a24ac66a419f880608cc1d4890b033d0ef66388cab19aa07445c743b387660ef2037c6ff149216ec7bd806f20e519ee33394891269164e5978c268af308fca70959c89531bfc36343ad900e24ba17cc5590b210a96038812f05f109c669e8ba318fe34140e8c67724dd070634594da835b0a9442c4197854a19ec1018aba80cf065c0e887a90d52019c34f827080cf07040c281370286060c0be813f09d60b240fb81d10f52153c0cb8351002e138426b84670d3e0e4c1bd8273058617540d683eb08061cb425480670af2123c32383ad1701019e1f58403078203240fb806707df0fbc4f89275187d0fbe7c7829302ee0c1c518940b145906b606487a90e76259c395872d035a2f6c42d949484e320a45ae8a7d068209c20e8c59307de20a40e881970d561a7c1f68c4714f9164e20a81d087df07440cb841509d6135c27081c707de196c4fb448fa8ba02a48bb406788ba006c02f848f0b2616b403341d1832e13ac27081c1027e04dc0e888290d561a7c5ae85a1118615aa0e8c1c1027e138426b84eb032e07dc1a8856b2c060b244dc861f07260dec13982c329ae06b423481d108f317b48a789fd1742126481941ad835a2e9c50541c189ae065c30f827f08ce2ccc23c892526ea28040e087329667065c16484eb072a288e8ce8c5294034dd439981b90005230e8e683412c051cbe62b8bec890b15ac39784848cf70a9442c8b3289a3080c4cf4197870e1aa40a484eb03ee065c3d4801706460c842ea865d17121144629419786420e040fb83230baa0e2434f86ab04fe0b0c134846706320c8c27084eb0ad6065c0a584eb002e1344629867b089e1cbc49e84858636121446149cf925627c245bcf811efa125c7a3467b8cf622da466c023139d211660d83d1188907de13f81f6885b16fc21641f798060a04233827304d2330435381f7059e288c1be83930f4e53cc42288cd2ba247e415e92b5140215646654a7d825a1682500c5591401288e35386ed180517b65118b4283ef0e3c20a81f680cf036c53e8a5d0bda49340334ccb8eb212ac39d856702222c8442d842e94fb17b453e4cc7a976318a660cc030d4e0e243764c038d4e021a42cc20b10b1168660185a097b72f8c5f08bbf17ce54145ed4cbf89d653d265cc1b7029932965ee892b17d1327e06a80df15451bb63ac81f686db1bb41b64c7591d2316a56ec81914f202b21f7cadd07dd2c9e870830721412c962b785730aea358a55cc70525cd29b62fc846694bf141c0e981aa89a3134429a46f787a61eca0e8c9b917da348c2bb94e9171e074455c86f7198106b65f681ad194a53a46604a358b8255fc3044997861228d238cc7430e311a0632d8b2685f3029c17c44518dd631d214cc68108a1039e073829887bb0f749fb494581de251237ec2330df91fbe11887ee83271d8c0c9476f87f61dba41ec99713251bee08986fa8fef07f43fb43738dca0dca38cc5c30e3113f60fe84fc8cbb062432e4661859619823a4c30d21991af635e8afe8dbb512c8a346cf85da205c1a688ed0d9d1af6635852b18c91a0e1348a6b059d051e0098d8e8273051c09c802c88930e6ca9b43a396ee0f3c61141f7895602aa0f0c12d28961af417840ab83ee051433485590cd202ac0fb83812466077415f883d0192052c09d81e104ee09d41d141e183ee04ec0a5866901560e0491981e103be077415f84f7107a03242d184490d060e8c3a48785235e314a341c0171226327a1d1c6690f5610042d1868319720e8c95d444983ee02ac1c08669057e13dc2d194e314be32fc57040ab8cd202ac8ec84490ab213da224c45f230e0b3a055c6690ab213dc05585d32a5e522422440ab89ee07dc36e807f08c202aa533c63b2a724aea055c017015624f236ec6dd107a13dc0fb84670992111c22585a30442005c16784070742299c53580a71279299e00b826915c2067449e46dd89ee07dc00b8c9906de1b74193803d08c204b4055802c907b05240fb40ab859e09ac8c386850156299a36ec36f16491126167826114cd07de3348449198a19a42ac81f68cc72f745f58b650dba2f8a0fbc44903ee0dec0459189059e0a04134840702fa168c3348017028604dc075819f19721ddc27b85370cc620f20fbc1f70892022c5f691890b4619a400b8a6d2896206453c8cf5148e1ecc48991d9193d29b6224808b296a29e45364cb98ea232e2224c6690ab21bc40fbc669089207dc662c38d0c5507de3348559089246240fb808b059e0a04134840702fa060c00b84f70992198c5358071107b029c47f44498cd215648c494b50b4619a4662883d2896451c3d5840105020afc13f8448907b52d41ba82bf2466451c0ee8b59107a4884009934c998b46240fb839509ee32feada8c5283ef52d42d18669228e2d64096944b12d22c942e7948903ee48843ba81e728120b3a536c2cf04a60a1c2e78a6c9973119c27b84c7088e2972224c7510891)) (q (ReplayFast.packedGroup 6 0x15ac24280cd06351e1e3c387918ab219ea3c3c2c1070209c616582708efb1e84633476b8cee569a0d1c54f03451cbe815906b29ca3dca0b8c06302e11cae165872f0e551d8e1c489928dcf01bc373473785962a1a398c2cb0029037e163819a814f0cfc05380708197032c295892b184d032e6258bfd17a22ddc62d867501be0ff40aa80ca8e5f01bc1658a1912562c3463782072c651ca65f4927517b91c9e6a58d5319011b9ea3986dd93d21a1e5e88c4b18b6541460846818a56480233dc06f13250f0ea938c2481db0f0c0768a468cc74f0c614465ba40253a460d4647983653a461f463f95da53a457c46238bbe09422d9c2cb09c61364233942908b9164e25b89908af331842bbc52b18cd1516a0d86088a8732f465d864f1965145e2d194290f0d14563b1870688af175449b43ef96da30d45e3929918310f16a058f8e877b218c7c78931076f273445b43b5809a3da21d9cb9f19650ec604a95ec874720fc8ff42f980622b2c2bc42f5a17e44bc895907b0f1e437a14cd06b21f642b43c790cc84e330d45b68c19178e266c25b9298846330745b883c51815029e05383b1291e28f210ac12f053101be09f806e83cb056c7a9415f876231ea0adc9d906060c3c7b3412782822692071cb6d01c30f3c60c407b86720a1a037c1150462062403780e101c623fa037c11700de085440c856d02b601bc0a18145042a061c118818900f60b2ca5a82c102be049c26c84e30a2a173c33d4127830e47b40c48143028a049c3898617095619ea093d4b5024e07920afc2cb0ab2139c334415b80de0b041638231031201ec47f8145042a061c0af88190ada078c8f682cb04e2136427684e300420bd428a86190c26056c3db8299228e2fb439783b508d2538c2bb83bf07861b2c53f415b8a2a184c30c8021028a47b40c4854f11ae056c5f6872f076a51a45ed415b82b64d4217ac27725a2166c4c5415b804220643408cf52896169c4c585fd02b60e8c3658fb7139d056e3e18b1f02b509c603782c1058e05141188215103215b48f68271264e0bd43898277228e0be426e84e70a8e2f6a17cc06f058e05141388215046247b440c856d05ea59143bc89b9264e1c4c13b91470bfa0b0416382cb07650bd699382f913720bd48a38bde85eb09dc3d98c3683cb451c0f2427180de0b041638231028a08540c3815f103215b416582f50e2659144a385fd0ef20eec2d087af04e226941d9c3bd24ea328a138c1412b5e09c217ac06f028a0b0410a88190ada08c40d082c700f6061c8f68173059603cc09383bb19ea0edc39894e307661374273845705ea2fb465983b5ace20a4a17ac1410f860bd21d9c2cb00de01ec0a282c1024e0b1c1188215030e47b40b980f30ad61244269845703ca0bd636e814104c24b443be85b929861ee47b44127a896167c9a9812685332a14a9e85a08463045c1188559028a0b1c1fa4231828a0b1c1fa8759058e0fd41608299078201bc10a8231045a09dc0a1813725a2242c2cd859f0ada0bd43b394e3076613644c543b38ac61c4c4b887b91f6d08c60a182c707d6100c1fa82c105320f040378215059604242b6917707660ed426c83ef0462196c49f829b0a2a17f430c86130d0e1dac28b85359f6e0a4c55b8f8e8a2f056c28b89e30e5e0d845c54517a9d227c228ac98b14da0a1a1f7c56d07d6100c03883f50ece08cc542893b0b5a153c24343b587d6100c03891770ada0fd446184f10b22251c3d3854f1236132ca40876687670b1c7494299822e2064037c117071a01ba054c541015101be139806e83a3145424b912280df01bc2ac84e7028a05cc16582690a2e2d1c27689cb096e188a0adcbab1ab634340e88c8080df0a0403740ed980a0f245b5406f82fa051403780ed2a820b043738b2102b619241a88215059603cc25586690e76299c920854f242a1e242a2819b09b2198c42d83ee83370d44ad6415b828a1f02076c281028604dc1a8814500de0ecc0c4890b042a03b40ad8789242903b60cd835102fa05140a1813700de0e4c13483b303120b2c053802d2ada03b422783b509e1066e0a1813706a205f40a2806f07260b0413486e72a822c841d98189121608541da819b02b61dec3c1875b1605066e3738143028a574c2ea8189059603cc14c84d9089e4be4515819b23222f6c5d08f8f07df52542d942998baa062427882990982131c2db86470e52150a1dac2cb09c615342b189cb07690ece0a2821507d6100c08491770766574a1dacb6d186e30cc61887fb140d0ece0a283eb033a56b422788ff131a27544d99203137d0a8618387dc80df0a0403741778b2e1de2037c06f046224d4084846709c6136409b814302fa0854165954107260b04152840302ee2e043db80a7076a0a84aa985ad14b90a9614e829f033f006c4c34177842a05140cf865b086e100c39682a525de16b431f8a5d0f221cec165817710b627420cfc3eb08061ef2037c93509b2138c0378467059650a422e801b290a19a439d85a3028a55041c98b21002a490407983ef02ed01be49a84d908ce492c0848143028a08540b982cb01e655041c982c1033e2d1c3db81770282188c29a859302b60ecc5d0806f1771067e49a84d908ce10dc27181370286051410a82cb01e6067c0bb8737264e1c9c340875b0f2227443e18293061e3e3a4e8cbc91876) (q (ReplayFast.packedGroup 6 0x10ac0a28b6509d62de424286c10b270e4c5bd44858ab22df4242859288570374569814516ca01a453c881908562ddc10c855916da15b45be84df09d62d9c5b78b790cd2193c0108b7b0d820d5c877442b84922dcc5b685250855165e30f846684932db406e8ad30b2e2de42758b7704922dec034814516ca196c8f78b6b06c224aa32dc0dd15a62db42cb8b7900de019a2cbc24916f62db406e8ad300d201bc54685970dde2d9c32d91ed06a219bc5b886dd086e3afc450886f0e4a0e345b546dd81ba574c569466f81ba2b4c22395d28cb70374569821704322dac5bb835b1255165e06e921515a515ae92b8b768abb09b4081424981ba3c6456940dd84922dec06e837d00422db2278c12724e9037606e8b7702e613c45b58b4f125513c65b6824916f6188406e8b770f620e3c258852716e50dce39a837288e30b2c54682c3094509262b580dd96da092430f862101ba2dea124c4eb04922d8c5bc80dd16f61ebc387871309be2d9c1c78b6f16d627d432786dc81bb2de43cd80dd16e61b4c1248b630cee0ffc2b9855909be151c5be8b6f16ea193c4a84249857e2dac5b68249058615745bc42498ab203745b98b7b08e20e245b2824906fa2d9c15f8b6d05862dac5bc81cb10d2211caa88b69263e0b4443388f116fa049c1fa960316ea137c4a48b6e88e32db4215c02116f509265b682bf16d605cc1a88365169e2dec372842a81bb092415f863f16f22db44c684f116f603743d786e30492101c06d859716fa13b454684d516e2080c0b98b6b2a462d3c23884df16dd092631f8b7909e22dec5b684ed151a13545b8867501ae15d410186e3131e2d8c1ff865b16d61e8c215835106fa213c9a5874f299a49ac5b3886d00d601b42dd862902aa227c0ed8ebf012e092232dc0dd09aa2dc42768a8d0dc61ebc4c6840109be036c5b7859716fa193c3ca8a4f086e147231fc4eb16d913c65b684f109d62de2278c4f116d62db42aec4d516e218fc5b786750ba2157231fc4df16d911c633a847089e313c48ce8b6689e318fc3f582bf16c60ffc5b684d516e219d42ba84df16de10243cd86d509e22d9494b83d916fa2da4327871f25c513c65b684d516e2137c2788b6e8c7f2db426a8b7109be2dbc1c08b6509e315642a38b7d18022dd2251c7cf16c5037606e8b6c890b151c2ab8b750e8a2dba06ec0dd16f21214aa18b7a890b1214278806f01ba2de42758b7709462dc206ec48509e22dc4337863f0f36196c5bb84df16de15642a38b7d16ea193c06e93288cb718fc24284f116e201bc251c4a31519174606b82030cb5121656984850ba21b762ac8b7c8cb70d94a4e926b10da1fb444f949f01fd1746569848509aa2dc426f8b6f0c7e196c5bc879b0cde193c34a88fd01ba174232dcad309d6121231fcb7b0c4218fa278c785261613c231fd4f316f517462a38b748b2713545b84485890a2dda2b5c52b16ed13c65b984b309aa2ddc2788b7b0a4e544c569455d89da2a32278c52b16e21e14569855d09e22dda2aec4d516d913c65b6930b0a4a2dca251c20b01ae14ac569879d0cde1e142928b73264610dc25f44858a562deca968b6c88f30bec0828f53206a3fe48b1804d2c9d04169dd90fb0b961cba060c06f0182071408242a18e860a8223bc06f193613b4629444f8c520a42226c5cb160d0f162e585cd21c10ef617d84a287732fe496c8bc0874353c457c436f880a04745f98a1286474ec442c42458ba2091210ec03127e50846130810283731a9c6fa41a3822212bc9b9856109f50686091894a82ef157427a41398d4e048e2ac8086822701bc09140df8176138c27380de81974a9cab98d52817702ec06582cb2311032e065838900de1ccc0a380bb059604e4089837d0cd2168c3d3944b2ba20b040848119269a04a41d09241034504e630b87090e162812089c73101770a04089856701960b1c1c4837d0226045410882c102ee156c1a880f303721dcc13482731092066c233800301760684a718ca5108a0f141de40bb831206941a882cb01e61ca410e94e30f86196c09c8fcb21f2023c05d421d86a22c4c8a785ed0c8e1264a05903283432c4c1dc89b882ef071c089c0cb06fa0e24163806f0e660414089821d03120c8c26c846726ea05dc022921722b623342cd8a4082ef032c1c4837d02260874163806f020a0c8c0c48177024e15ac160872906de0684993436f824e580c23c43238de60b2c07984f1096625dc09384b71f96444487c91151ef216f401b84331cea21cc43a8009009a013c8c0917320e2440490d94fb0b1a1f0c23b9108843b032c1c4837d022601bc39982c707ea1e9cae88e8b0dc229044cc411380de041416382cb043a137427695f9058215641fa81270a8e2b0c3e18592820f1e743be40c180de010406081070226118a065c0cb09c6139c33d40cb8502032a138c06f28e5032e16380cb019a01bc1ca806f1445033616382c109da15642ad82708197032c190838106320d4403782cb0e6e19a41608a672482153c33d947309b21b72065c149058209a43c384ed09b203341908323063217544b3854f01950c6e495886523ea1c9a065c06f07022ef40c4836f06a20b2ca398c5314061dfc29080cb03ce2b4c576863f0776565a066c78705820c8c2ea814b07020b2c27687b709b20c840c4806f18a6119c226844f127a) (ReplayFast.packedGroup 6 0x92e01a830d0822165494242458b9600c4a1a417f859e1054143405da1820b54864824b00ba418c0bf901905aa43241418f670072091440887d9104d0b56122880b22e62044411805d20c624a47b3827f253e42aa125c281215509160bf901918da4302107c03b1501017602e826d2191017602e82b121120a9c0bf90191d523a942e082692156092c7d7824525522024405917b22e60b54147858d0c6218b4107424b80ba09ac7b382692156094c15f85fd048e05fc31f83270e261b2a107c6090c0e1e6c37c92e2836b1704125922682671704027821c80bb09ac7b38269215609b4864817f2032489c405917302661a240da80f300ba0b3a0dac17f203209b4864922710221f640da405d80ba3ebc1358f6704da432413490ab041e430c9f584452516492c4bc84d5045f4744629420f82fe406491388110fb200d474c41b582f201da099c26d219205fc80c85c12451017602e8a588227044c224405d82fe196c02e8269228d017613690c902fe406402e826b1ece196c85a8acb101e21440da858904d242ac193813327d62f64861915f06ba2b9a099c329026627044dc813d8dca18f2099c4090fd632d41b3405d80de196c136805d019212440bf90190f8e430202ec13300824324117817f1d4e083c0da813d00ba1624016809b069615b40be871326a242ac3828bec826701bc099839a8cbb070c089940e8cb709b486482470c7e09ac7b3463f8082070c1e0817f2032489c404917b230204540619235019202848448491218a4f6c9fc89150d8621ea16ac2a705621b72122c09501261c2c862417f8c7e05fc32d90c10cba3ebc0218ca1219619bc12290c904e60b54855466f89262604862465d84ee432413a8f6704c209cc85590c100d205fc8318103285e126400a90ca85ab50bc337417f84e619740bf8a3901a642ac32d82d525e628dc387872704ea1c247b34727892202dc51d8fae8e1f2a5c5418355153105fe13990ab0cba09d47b387eb218209dc13082c705924324831942f092213ec05590cb02fe124c7d7896b2189197632e82732156196c13a8f67218200cc38782a704c2418c02685df28f2206c8b087d911ba01d490d817329fd1c3e32d90c104e642ac13a8f6704ee098401990c920c6040c02685df059e03cc03780730fa21f6c8b088e528e2486c194942c8e1714c484446dd9e66422232dc277219209cc85582751ece196c865870b1f5e05fc13086dc8e1704540a482751ece0324248827321561c2613b826121921b76831942f2181084613a82730421196e860863f0cb63ebc13986dd0e12098483190ab285e1972384c49129ad1b7632d81151f5d19be13090628cbb09dc864465b815e174c13990ab0d4e09d413b82611ece432483190c1285e12448eb8b9a8c7f09d47b3461f812645743f088eb27a202fc1e696148c3b1a9c9b945d1abca30e22c9c2a3244d15ae26084668abb06243d386110c2e2e22290d50b119a25fa28dd0210926409a274c04d0439128e2e38ad8890b15cc2b88d4e88f7095416742b7856e0a1a23cd2df0ffd11c613a8210885700d49f192a88823172c18693d7047d0cee33a85d083df07bc28d41a1a0e63fe4183905e80f70cec03d86a703ee068219dc6a702461a9c19d807b12950cee353833b010d0fbe8b787050e06415a19dc5cf0d4e01ec38986ec80f71a9c2e985cf0b36045c19d82c1050e091c02c807b09c613642338c970cd255741f7924a80f7300c2ac84111806045c19d81190ba6173c143824700b20b04389806f0b3610ac03d93eb03ce286a215cadb0b9e1c4c0378b1907df1bbc21c433b86a2045c208806f01e60cec35385d30b9e037c16382c1071209a43c4840303e20fbc27684d908ce2ef421b873908f2148491b82312a66255c68f947687df100c19d86a70c9249f41f74411822e173c255842b058e02ee0378411017510ae35384ab0cd201bc19d85d30b9e166c389811705820a1c399825f0ab246742d98b18882310144928394879f0f3c0694361822e037a03dc2c100f50cee255918a8493098408a82cf28b214da0eac2810ab9037623084fa80cf0b2c03340d381ba2b4c2c980d316f610ac5b5841116f21e8c06e8ad300de2a3412483610e9e2dc45b684d512562dda069c41116f210ac5b5824901ba2b4c0378a8d01a611ec2fe91dd16c6573c5b383530b25034e06e8ad300de2a34124842b16d610445bc87a32706034c0ea820916b621b43f688bf01fa128c43588f910d2211c23895cf16ce11ec2fe869309d21da4339833b049e458414182771012517c7a8447b8e2611c606e8ad300de2a342158b6b041210445bc835116b621b4465856b01ba2b4c0378a8d08562dac104841116f215642ab8b7d16de151c3278b75256e0e1c093441181ba2b4c0378a8d08562dac104863f16ee1e9423d84710cda21ac8e98411078212145bd83610b2705145b244858c3a1972238c24908e111ee2158b6b0c7e2ddc93a842b01ba2b4c0a28126885711ec2158b7688f70374569806f151a082c23d8b7b0722092416482bf16f22d8c25187a10cee1fb447e86970bfa1c4a23dc0dd15a60e342158b770a4a2db49848b728857037456982c916f20e342ac85470aae1fac5be8b7516de0afc1e0847b16c509261248b7301ba2b4c215848516ee14942c9448596da0374569855916fa)))) (q (q (ReplayFast.packedGroup 6 0x177c08e84210caa0c5c0908039290e070c404880d1c16379c6ee8e0511d61d0c35888ab16ae375a32ac11d0caa3b7435f8e228cab195471e940b0239195608e8403080e19543128629053e1afc70a4655823a126401b83450b7e2ce408e83450b7e12640ea8059048e100c20086590caa1cec34489b9270237d4037811709ce138c3b18286868b075408e8ed91e620cc42e283451c7200e48a4880d11d61b3c9058f348d9f04740e19038868b0754202840104e6084475e8df500de078e9d58bf283ab09dc14086cf023a016420284011c3e0a0c6cb81d503c6162c3e8895d10fe117c71688371c69075636782811c3e101420086210dde277c36781d505020d1408e86dd006e509c37d84910932168c71e46fb85f61bcc72094270b921ab492991b48ddf0a0c14081e28dbb1b3c13b81208d9f0d140e18059080a08d43678e0b062e377418382811bc20c9c1958bd88d9f0a0c1a282810d9e047436e8499092a370c6d985cf0cc11b7611a840508064d4472c46cf850204741a28235080a100c9a893b6868b0474a05828304ee04740e18dcf0dba1b3c07983448dcf100c202831d264d1b7624c8e3d0d520052367c05904ee365c02686cf1c96556c71e46cf84ee00dc02c8d971c2a504414087df1c3e1f4c2c546cd86161c52364c7a313591b16380946e8d874f84149467f910e019c27b466f8d8a3c8a332c5d30cc318e435384a10ccd196ea409603243d08ae211822a8c7f539c41643af941a0eba31ecbe107aa3112316c9751325187633b82ae8a2b1d7428a4615a3b6002c12845e98596014433445b38b8e393c456409f813e470a0e8c1d1092e124c5448fd48b1f0c9490b41d195123f8c32481d086cf01bc165935a804b00941b340c1838603022c5c033104d0d063108410811b070c046420f8f0a0d020f7c10f041d075614181d4835b1e140f74197832e15fc0d6450b876a4e42073c67f01cd0ed616583b48187010406181bd837a070c28541138386044a2c4c20d0afe2ef40378a8e873b0e743b7423384661b3a1d7c401075d145e2e58bb08a0b16f436444a583862d8223bc189171111c67c587c71f6511260e991f2883f0ff43c986d50ee110461c9871287af186445c43b5895601eca4443ad8c2a1c4a1aec35d0f3a1e7c682435d9a7e1e9468342fd826a4cba17cc813244d010e021811501410b5e9f2922b104d0a3e38281792461003e16b800e843b05e410e42498086187452a84af0ba6253413984712a5e587c12441f185fe01720f5c4c12295031e0c78c0e81430284063416b82d60d1a014c87310fa21d48b087db0051023e314808f051d070e9ff86a9015e0c5c17c8059048e070c17e82cb03e2100c20281eb1c8e4d44ae541eb80b2091c17e8e550f0607ac200835d064d070e16582f900b2091c53181c305fb09d408141c3815e0c5c19381c285f31a24139827f256220a402c81c305f60c8417c8e231db2369c1da80312b410be63bd87830eb60bec3c4870d1caa100c20082f90292287217cc05905fa27941d685df0f521bfc7208607259a0be21d6cf350e863cc217ec2fd0dfe38e46de83311e6200c425142fd9c823cec7438dc9006218a425141c38ef61e243868783080610040e1875b075a2fb417e83b5970e3b7a1d6c40308024f1428243498b9a24c21a2c28303aa37d20e1ce5503d610040e1876686633c6c79842df8b1e162ca2642318f2a1e8c1eb4223a2fa51c210dc72305be4c1a0f9c2b1050d07c63c484751be904ae0958cb883330ed483241059ee20c1c7b040bb8b921b32028c0bb04da014205dc7550ea20144160824700b207cc08b82cb143e49342d986ef192d01462b181170596014431d8e4b14c2256406f828680a3086c08b84670436045c3ac80512442079cab6819d059610440c487550ea2244c3108281127a100c0cc8f0908ed014611880bb04360b2c20887590312244c2b191d900a217f42b385590c9201bc16382c10c420a045de8223020a0cc42028f0903e10cc60378b0b26a21caa0f8c2810c4201bc08c8109147a451c44d4105859610443ac85670a9e156408b806f01e60beca138ae1141e0c9c09d8f09068a041437d902f066102ee118821b0eb206242b1854f022e13640848115094a0b1c14380df03d607c4056956d127a045c05d4231858e086c2b182cb0ba654bc333863900a2159c2a785590c92045c0378bbd058209cc13b8713022a0d24a9992652c5608c21a4c06f059654bc333863900a218943ac873b01e61e041a486e717e60ca420f84491ef63dd47ae87010b7a1abc11385df075911264bd95eb0fa21f5c3ed9161120e2394a3890730e022c5a20fcfc30e2e3e7c7e6958d22c224ba1a4c7591db243fc7bb906f1f92013c2f495eb0fa221fc8b091c9266e14241948516844754cc932841f0461086e2ac854f0ac61d64111875504361124160814b004201bc0c481170596117c14385d3063e298426c811524820d245f986e68893045ca5a845f050d086e10d841c84471cec224811701be0a0417d811d277609cc6cb8e3904463902224c563022e01bc06f8401080a0e5431080ba882319942b185a287f307ec0ff8aec873700d429c43678b6e23b407343418eea0d042d0435b8f460fe41ad86d5272a1c921aec661121d004e0118013052a14da098cb3702620d3216ac4452515) (ReplayFast.packedGroup 6 0x17340218f3d01423cdc232845f0b9e1a846e58f130322220c44794892bf63a22050c5d31c1a010c79e80a11b9611840f78f131d124f7c8bc95fa81430284721850b1d1257ec17c88948a17174c70685cd00863cf4020850a8ba70284721852f1e09164e7898f370b264f7a2e6c0a11c8617160218f3d095e12847068f051e4214be2e6884a849315d42b784eb09ae312a050c56f014213542668c3f00863cf42e986611e42092470684951e0902862ba85711892010c79e80a10a9632fa050c5750ade312a021c52f0c06010c26f854d1acd010e29785c51e423c140508e430086383424c84c10aea30ea301c52f0b8a3c8426085751859171678285c510962a24706452f8a5e3c4a2f0c2771c8514be2978dcb0142151613a8e428a5f15d42b9804f087e221445980a11c8615bc297817904e63b1a28ac5c528d5028678292af014106462ba85730321140e24995f081435084050447385063cda050cdcb0142383435f8f0481433c142398f21007700ec08780a088e715d42b88627092611cc390889489df18fc48e43af88ca13ea1a5c29f075e0d2c2d285ad02c625ba267d46117d5123e80e8499204d068e08a81a288f301040e288d088eb08249484463a0fe01d222dc795252911662e392812291110e15c82ce83ff034c0ff81fd1539003600686cc887300342f04407801a1972202c00d0a05029e00680a682bf00340af4215801a0852201c00d091d10060068b9287f30034301412f801a04ba1fbc00d12f90e7e00688328733003422d438b801a11621bfc00d12050dc6006866a80070034001436f801a118a1b0c00d08850d3e0068438869700341cf4349801a0e2a1a2c00d069d0ce6006834a8667003419c4313801a0c4a185c00d061506ce00681b28253003409440db801a036a038c00d00e100ae192802a866330dc1b18aee862f133c27284df09ce4dea17fc31725e60bfa18bc3170f624fbc372826d0c1d0c5e1bf86e5027e4e241b842ff8dca4fbc1bf806f08ea09ba171c0d30557269c33142a9871a0e3c2ac9472852355dc4388d5a851b00341b0423d8ab613da118c00d0a0625f2111c21911bd07d63d3800d0dc60d8438841e3a7d6467492540878d46021a0eac07b0cc1070e9df941f0a5251ba06fc00d01bd06e61af8c1881c7038c5ef4159834a0d7c0d884ee824314543a3411d9226183205cc3ff145101ce34f95a880c3177c1114059806214e200cc5c1255100562e28479236500360ea8019001a070c6ff400d83aa003400a80191b7a09d471c811d015e1b9c13f8ea11d7a0bfc02c90391cb101660ea801500320a346de4019803209fc02c81e3002a003408e8d970e721afc6e14059803200540e1827f1b21006600c829103c6006470f811d015e016450987c680b3006400a82e28033078c367828d03c6016400c811c80b3070c030401980b2100c20380730172126478f94031d06006411d40b9806e01642ef8ab880e700dc02c85df1c7a126455c4061824201841868e0a80c301642ef811d062e048401c823d038620247058ddd22c20cac30a4019901645cc94f4015801a075408e8059080a1004026801504e608446fa80f300de006405780610b7e0dbc9fa86f3064a2c2c9898a1280c337d403782731d7a10142008325275900660068015042237d40ea811d003204546ff401980de03cc1398059080a10041b786f3064a2c2c08a8de0802b0474019800d03aa01642028401282e005418b8121038637fc7058ddd060e1e3c00c95a11bc205cc3798938802b075402c811d00d2003412384050802005403080f300de0dbc3798939050d018608e81d5282e003400a806100d20164123840702fd018602c85df00661a248d286070932239440992270d4e38f200ace39002a03cc0304015802a01860578df503721a2481c8f3106624fb200ac0590596260c0578015207100360ea8059048e078c0068069050e07541a281e31c96003402c811d0f1a07d420080611c721a9c62f80f3069101861a2864903c6392c03081d5001a0164026811d0066505c210878d03ea0fdc200940b1b0e388c70a80930d4e317c079806f00e64cfc1b7873f0fa21f5415482ab22c258443f08bb728e2056405c88fd07f2069c0ed406183aa0d140f1800d00b2013418b8121038637fc7058ddd00c21a9c771400d868a392c006823105c70a346d2429183863782146c117037108c60ea83451c96003417181e30c92047402c840307ee101413f943d1b4e365c6c18d9f290e2024407917b10c2070c4148d911b42024c1818399051a2fc414882ab0d4e0ccc3188c1304624b8a171cdbd04fe3af2006c1e303aa505c08e85451db238e401c9149101220d4006831703aa3b640f18e3906120d44a098f351d8a1ab43f9400d861239fc1a880591d42003419583990b2a0b8a2a2c54501e606e41a2454583c607541a885450caa1b3c1a8877b0f121c54382808b15811b3e0ea8caf00b119562028401169115161a88059048e045c14341e383aa047413a8273042237d4079806f03c50dbe02680330b7e177c2a241e3880a10041b7865503c63af232ace9500b10dbe20284010d9d0d160ea840508020d1432a827504e608446fa806f06de1b3e0f18da486df01bc07980590bbe04742df8401006601349fa80730fb6239430486f3022a0dba32ac059068a)) (q (ReplayFast.packedGroup 6 0x24843b4868e821b1e5447b891f0d21026e01e8407021a355c0dd809b06250d861aa8cda85cb1ddc3c2836112b101ce03984dd071501ce140894705820b1c1d78115059601bc172878b00e6130c269839c875f1ddc3c281170bd6037c388439daad625544ae8fb687170b041658281128e1e2a0dccbdf03722bba1b8c79f08e90db62b38a5886b7135c230806702060b0c0f1434998fe0fc455f40c3a6be015c997805501850cf628d901c85f31c0c7f842e18a7e4fb2097c2190ad902e605c834500460a1409742d3928a487c8c342b58f0a1a7c2219292853b0db4012428585660a7213dc06f035e0b3a133c2a705c223b205cc2b51419000600080b88497000420f424980020d6a0f7c00109a1070600081c083d700044cf41df80020e720edc00123a9076600087f0834700048c2419180023bf20b4c0012a61043e0009398821700040ed40c180021f2204fc0010ff90276000890c80f7000446c40798002234a014c04d0bbe00a202bc057265d013e03c89928087242461f403f893e130402d81ea8003010c000807b1dfe170c01f8ef3013a228c480804f1d9a1d0cabe82fb018210c2027c03f00f601040218ef3013a229c447804f013e39dcafd8eeb01430454253407b814200fc021807b008207149368db51e2e00cc085407b80860004087803302d201ea087c04300023714249816903b200e46df82771b31028601f810f009e535a01fc03f014237b20b4c50311165342050c03f0142374401f8dfb007200fc0008e07008602742d988a9061a21e46f194b70346364c1428e00814300fc0218dfb013a22a443c80a1296e364a050c03f008609f4700809d114a22c4a45404f807e000402184ad093e381c6f68df70a062244454809d1bf500fe021804f0322170c01f8037093210d44258f17093e15bc05085471a5102862b88d26807f028402181910b86013c2b8856f1dd6092477984270d5e027445288a91102127c125888709823b940f78e5b007e52045348e770c5216642ee82671df100fe0508eeb0496013c0218191093e221c26084c504921504240854f0ae615bc2a8803f1aa235dc5da864f016e35cc1658ac8807f3b94779809d114a220401f81df0a3d00fe0f78e5b045a15cc038826702d23be401f93bf1b59092e2a3819100863bcc04e88ad0bee0284775849f290239dc9e8839728ba092413d85850b0615d42b885730ab6156409482d31ae235845d9864f09b6137412542d3893e520473b958f233a0d2474b82d31d9a163cae984c1080509ee2c28043093e15d42b8855b0ab2151c6a48d5928ba121426087430252574c2c78ecc849306440218e2904923bca125c0b7159d092604e95ff1159028602181910aea51b444888a9014107be2ba857329a50756380824a8323000477f8001008600dc03dc10b1e51013e03d80011dfe01ec021819103aa15d42b98ee51df211946d6802f009e10fc44487db102607bc6d68e991d6507be2e1827b255238a20eac45f1df10646021807b0dfe15cc2b7852d115e228c050c09d1de501ee021803702160004794851510e621fc03d8f0b08be068c792407ba7be064479284651b71000602180a103aa07bc2e484ab000200dc4258249021601ec78b40018aea15cc6fd810b013a000401988a51b262204230843f1be101ee31c807b0ccd07be0ea80a10aea15cc6f6807b03de119422f8dad1dca013c21f8883111e0be424884a12bde3baa17cc6a12912476473b95fb1dd507be0ea80430aea3be437f81ef09da13540fb8713189d07be0ea856f03de07dc3898c6283df07542ba856f0596138c26c8669164a10346b441d98ae615bc37f852d148610b20eac0430142075403d82f906e207646f684ab0aea15cc2b781ef1cee57ec448888d1166220429693df087a1bcc77c85d7286107be1da863b2cba2d4a0ecc371095601ec2e481d9067a57ec0f78dd8867b15d42b9888d23022204439833d087d0dc677281d91be10be603d84ab03aa010c17c8ef3013a229c44795fb03de39da17cc3af00f612ac1c58043014207541b885f503b237ec04e82f9114e1cec447944f2bf61fbc6ec43af89561a943aa866887171a74a9742f980860284357809d1152228c43c8901296e12a46c982f91c0107560ea8043014237dc775803702163c5a0d1c5730ade068a11dcc5b0aa2034a0f7c6a7291107662e4884a839f172479187bf2371068e2f88f2281bb1ebc30540a1822a1a9c057864914aa4dcc3b68571039e07643b0856f0ac215546bd91cb1599010e0218f3d0142037470686a7034507ae44394370b060e2a06ec0dd1c8607bc79080430cca3cf206ec1ef1e4207ac06e8dcb0142010c79e823b0b9e45b42c9423b83de3c8402186611e7907be78281eb01ba372c0218f3d092a57bc44a91810d4e204c4398f391e6e173c13b94891c8608ec74441eb81ba372c0218f3d092212bc2508e0d1e0a3c84af7918110e63ce479b85c50bc103760218f3d1e0a09d472181eb1e42037424884af1c1a57bc8c089e681bb03742398e0c81bb010c79e81ef021e0ebc35380dc88e707ac7908f0504ea14bc72143af821e2b1a17cc5ef022e1a841d795db050a18dc9c341eb84ea390c0f780431e7a3c14250961d03d63cdc70692af003107be2a284731e263c149ef887f10e64eca050c0431e7a02840ea8f208143) (q (ReplayFast.packedGroup 6 0x44bc01c8235074609fc87787cb0bbe09ac84041eb95c20bca0d8c2b927d505660db873281b701bc5f940bb8d620c143a180ba804f0d942ac80db18aa009c57d81590a52319a0accc3503d60e140d2802715f613b40108aab07120e3c0d88beb024e05646124385804e034c57d80db18aa156c1c2437387be0ba4a9a914d06e50eb638f83c683d7036c62a802715f607ac1c2c52718c10d9663080db18aa009c2938afa83d7137c61a4027804e319c1b2855b01a615646348547070a3172013c06f15560d942ad80d303fa156463480db18aa0bfc2a3855717fe31740d8815d031e009c0f58c25057e2f4a1b2cc6101b6315461a85250682319a06dc36518c2151c62e80db15f61564634855b01a63c64633838580de2aac0fe814511d22faa1b2c0db15f604fc06d8afb070a01bc55580d30a9e158c62e81b1031e0d94371810703550d9606980db15f601bc55583850ac615fc620854f18ba082c0b28523086e0d94626930b09f50e161c283ad184a0f0c93a43ad81b62bec10b80d318d21e5c0378aab071a47b40a28069075a2fac62083d5140e13721c2c0db027e2bea06dc0db0af20e1461a44fd850232321c2c621070a12c41a880db18c224ac1c78c2489bb153462e438581b631843d88c2512560d4438940db8ab6034c06d8c69070a30941e1919d17fe0d644958c612cda14821c2c4fd070a0e3c633438589ba2fac1c280db18d2034c4f685218a8e317227ec0d309ba2fac06d8c69070a151c62e89ed01ba319a26ec4dd233a2ffa26ec155070a0e043f583d918260fec06d8c6901a6151c62e8557058e31045558c3509fa1354626438598c214ac6338c3505cb1b8c3d8838f2a21036e06d8beb05ca1e9c26e8c25070a182a26ec7a709ba318450a860a89bb2fac1c480dc85cb15dc2ac8c6081b7156426e87ab01a614841e083c918261cb42bc86e30ef23a2c06d856305c91486630854f18ba281c08386e3071e4e2226ec55918c230941af892a836718440d941b185ee3102078c4dd17c102964158c4280571fac164821f15160724163802b0aae15644ad855b045a52bc13a826111be166c8f6801b192a2d4c25b8fd71e963ef47f884391f4500ae163821f0f6a1fac0e48a8b057e09d413b81c70b1e52bc0158023003a04a4389859d0ab2155c2a380f1014a13544f783b71f6e06c40bc8b408a37155c615451583fa02dc22d412f903229e409744a5923a4c0c15644498f2e11249a1417d80de060c0be84a4889b1bfc187844c8a1f314c2908992897743dc8358f730927177c29d435b86b6165a1a6c493069909961328fcc88d705145f9436588d6063c1b28ef10a7a1d7c45e889d09750d963ae87652a3a49fa142c49706c904461be8110802b126400a416d82da29da115c5bd0d890036370800c844f089c115425d8b560972051c0a305090b9634d82e482bf07a40af41c18d1a07021d6c0b714bd0d163c28c7685fb07c459341dd802e0bf2003c3ad000d057e0ee815e868716841a18344890b105400fc01f03e212147cd450b97ee0d5c621450385ee2ab226ec2f7152d13461ec87ea898b2844ad344af857e097a254c0d524a24a6c3f3875f0d31116e327845a894f1b5c92b44a18cee1f9c3f691f511fa187434b82470ad1124e91f86e916b10b1693a886d058a355212ec59b0b4a097452d448586023e220d9c6e50c2e06ca0f1c4d903c6119a240c3d50d7911d60be818300e10a6e14d883922ce3d52239c27f0881015e0bd8056833f121c0cf848888870b045e2443d8aca034a1a7c79f0f36309213ec07d069d099617d8fc904ca3e349e58fc084cb0bec7d8831f04ca3eac7a2843d22fd09967d8827d1f923f3418f8fab0d620bec9698901088609947cf4443906a45841958dc10016188a21cc439296d107610b841d0eea485422143f780fa0fda221c7eb25e6164221fcba517d910f60bc870306560da44268853106a1f6440e8826848b172c18687032742091221cc87d0fb6162a21ac701039d10c64828928885b249c84c434f887223fa185c0510d4e15644a542f7816e034a08ec02300260bda088c62102790146028830a8157158c08e87130ace02ac1a78b530222207c61b434f81560c2e08e87130f2102ae08e87130d4e1d6402880aa823b1a8c08e41898b1214445ce411d823a014408e86ed0c4204763aa87510616173ca2086a3095615644a5875903120b2c2d1811d00a201bc1a785590c5910ae35381f6883f502c7b54105820a3d420dbc1b7037e01c2206c5a50b3a5102203d4d517a90eae2ad80d2868b036c1d5834481bf037c1434403863a512a0f8c30d03e107de0fb839d895617a20fbc4ab073a07dc01043f18ab232fa1dac08b10310ebe167826d0b5d0e76334875901550e2e06a810124c64b620d8c1b105250d962e3842a83631bfc0e89364807f118401f40f98dfe143a064c3f516a6266c0648fc906ca01a4161827f1f621c140d880f9197a35141a982db19c906c67e48fb10e0a1c4c68340f98f3206c45488b7f01aa03e20d8c1b1236d0d960648b5307ea266c7a28fc90d123f342bd8fc0853700dc01980391e8106761718127033a3ac42db829b25910d866278af306ca30720ddc20904062bb20b5c16b03762bb412cc35315d106ee293835f06c105ae4ff8634824309640b5410d8f2a043448881210e0e) (ReplayFast.packedGroup 6 0x13942ac84ff05921aa42ad82cb01910a361648c1884e3014427d42458b7600bc16b40418082518a0e8c1d1241507d61538f3328f240041588ff882d705ac88990f704ea3ddc139826121a210e4837416b82d6444c818910d21ee1abc0fa8f77048a4edc2ba90d083eb07d413f90d082d740c40b5911302464344b2890f683eb40c487b9651222505ae7e4903122221afc87b40e5827e0b24354871301ca05ac72480c282d707d426b82cb00d205ac0618c4f04b62ab20b5c2c303ea135c0f182cb032e01a4a2d886d0fda2d3452680c281cb039416489c101ca1aa435582c903c612c416d816b11b503960eb80e504e20514061c1e318c6308c3cf82cb00d207d44dd84d7018509c60eb82cb04e22ab409f8a4a84e309c40a281f484e3135c04581d704d6078c2a081d701ca01a45f9822d1c92096e10592f1231d08b6627852b15e5088e10b834a81730e9c05c41f583c6264c3548a5703c71aa40f184eb05921c4c0cf4081810208641fb41e389d6139426d82c905961aa413a82c3158e1a9c0f18fb71855078e165846918322a7c6168bc704120e2c65b95c08187308c554874f1895023604680c283a34fec477408d827e015c0469338839702dc97541b992660c7c09041b384860c7c52d411d9386094c1a8848d27fa48fc3c286e9023a088c286419f945e05144e3416fa4ea30ca0a8c1fd04122e6209ec5dd0bbe41d2095c12d068504662d3825b2895045e06a80d718f90446222924a80470d649bb401d80de005c011801d11fd04260a881530f8903ce3608ca681b7063408540cd806e380a054cbbb139101ce008812a80a30144079892b00a2045c08480cd187d014607980a9058e014406d80cd00de0d442b3811902de49d446d8111108604f403981b282df0f041e387788213033406d80f302de04240cf81170152014403788e1028e06e43e1854f2a3212243bc84d9132506e6084806f01b6051c08b88e101520144066828d1f6e153c3ab848907f21364316419f879e2fa20b7c92b01e5046607980a9058e036c066806f0ace2c4493a83cf0de103ce16380cd184601bc16380f315d9045e2b180a88213159c05440f3858e14ac61380a9058e149c0fa8c1e815303cc1a880a901b601bc08b810915e22b9c1a9845515d1042606d80f3022e0424054835f0aca2f8208bc0a9058e036c0378116821303cc05482c701b601bc08481179836138c0dc410981b601bc06680f3021204565f4835f15f1042606d82c709e103ce07984e3058e0334ad640f3858e036c07981270152033432340f381520b1c0668565141502a606d82c700de02a44e0828d004206e2054c28d058e01440668117033e3dbc87790df2b5a04640848051051a14bc248811509b202a403894370b920b1c066806f059603cc160802118a61edc0b7943306fe0134118419f85960a3424884d309221472098c03308650146255812300a1037e46a89171e85036e06d836701be0e249c4806f019a18b206fc4e701b7052416382fb073a138c06d85fd0c420454160828104da09dc1d180df019a045c0798271167608c4a72848e81bf033403782cb004e14f406940db81b60b0408b81e281b7045c06f82730e26090411682c1022a0b1c1b3839d26d6138c26c811708ce072c06d8e851e120a94098854f033d072e13982c1022a0b1c27184d9073a0d9c06681cb04e23edc054854f166a15b44958686839709cc16082c709c613641ce80cd00de0b2c14494e30a5e2bc40e88b230636072a1b3c2c7019a05241e989a306ce01bc5de8c23058215ea1e9c14906ce1614221806f019a2ef41e992670cee0b045eb43d381a60f4c262444380de03345de92670cee110a1b3c2cb004e163c0a480d306ce266c9528c1886cf0524069858f09c60d9c32792bf18350d9e27183670292163c0378c29188a14ac9ae927512560e241e082e316a258041308ef68b1f0334165920109c630ca2c2c2cb004d1476066851c89a7008425b4455819a01bc27184d308aa26da2bdc0cd0596009c3b58bd08a3f03a4056407380e6183228ec2cb06ce1a0405241e7971a14748ce851f0dd6079c19944e7819a19ea1a7c4072b820d820e8cd0f190635346af8205146506fe3d1834f184d033627380cc80a30b2c0288668824b1b949c3411f83a2531a053c125023d028e20a812d14e60e9c0df80a3014e0bc22bcc2bf066515de19081128aeb0bec08945738e0605e41b44571885249c22b7c6ab0f6d15b65e28c1b18423074a828c0486cf01bc1b38af084633e74834849920cd07b62e08e9d03d905de03e817b030200f4037826b059e03bc27c806f02ed03be037801701de08c453541f783ee252a23ec47d099515a697987b1071e1fac388862d0ac30e3c01045458c8a16ba247c48f1f1515067848c528a7b101c33b8ba9137514ee1058677148914be08a8fb68a5b03bc64e4337929e0cda106c209041a2aa2291c8f322d1148633a91eb251913b633b879b0d2d137613b841f883e3d420d4d1c1047d0186030891c81eb03d40d441238d4e048a0bec54713dd048e0fb8122822707140be81128247048c146894a87bf177c97343c781da1cb409343c38f4e1574b1f4399a7ba20641cc4385842e321a1b2c6f90bb62b42182c485229d060e0c1822085e7063438f81da807300e413a9058807300e414191408073))))) (q (q (q (ReplayFast.packedGroup 6 0x2040f1828d02f600f410c8398810306140f487eb010205142ac8194873309ac07782ce83230e642f785f50e29025e04b818b0da104260c880c128e2042440d418b81aa062a10dc04d0399062e0c6818b094907363148093005e01d40e687d10faa45ec403861f0436113a138c0d708dd0326389855906a20f0c1e085670191056600a827081930bdc323405f89720f0c02f856707d61e9c0ac80150191056626b80c98e26048c13982cf09ea0a5c22b405f8e2609fc25c80c91d160f0c233937500be018c0ac40c9910e032414644dd8ac603c21e1c3c30246259c2ae8e8a878704e41e1448d8dae16020e5c1fd039506fe34481be841300f42874151841205421f8c6850a590fb614084dc875f2a2c0fb403980723e1a055c12301550d0e09c8534866704b42be430b8d520eba0cec3c103390ae624886c2846708cc273410596020412152c56707d9080610081fd06e106262468589054a062212fc2b90685021e1f881230616021a039c25f00e60cca26dc819027e1d9a23ec47d0aae525a09cc13903ed11f635384da886b2e5c40f41f78d4e07da0e9c4ff188506ae0d581d3268101c611095b700e10d2e1a5843508f9027e1ff80d5013d147610b838d011647b2152c209054904765f492bd177d01460288a6e802f005c08e41b3802e06ca040c01701010836028820c83ef01440fb451180a229320c1c05103050e1600b83848a1f014498d4373802e0dca286c0170a1d13ce02884f28a07014442b427d802e09f227fc0510a05115e00b8456831301440c440f180a203c21d7c051075d13ee0288e64811b0144046419d802e067215ac0510569015e028805683ff01440ff404380a2010a11ec05104790f5e00b83d689f3014433f426f80a209ba0eec05103b913de028932e82ff01440bf4135802e04d223dc05108f513d60288682832f01440cb44f180a2327a003c017000d139e00b8a5a89cb005c3bf44e3802e250226dc0511295136600b893c89a701445a944c580a22caa25ac05116610efe00b83be8953014435c44a3802e205a145c017051512360288510800b005c002448b802e250a22ac017127d110e00b84b4886b005c33e43f7802e23fa1e9c01711bd0f1e00b88c0859f014416743ad80a213e2110c051044100b600b802c873b0144557437f80a22a5a1b8c05115510d9e0288a8286bf014454e435d80a22ab21a9c05115350d2e00b85b68693014454a431b80a22a8a180c051153d0b860288abc85af014455842cb80a22a9a163c05115650b060288ab48563014455242a580a22a4a146c05109e907d602884f683830144550401780a2005a0d4c1a913f105f6093811681b70fec06d414d8ab2155c0be41179ee6053408b82731ea505360fa81171ea6011418f812d13ba2a247a2828d1ef212647b481c102d601bc389919d029a122c2af8c5283eb3dec7b48f63060207d2146cf69022e3d4c7bd94b505f607d60e0816b15123d1401b8434822f2a240e0816b022e20444118f45006e3c9a0f6c05129ad07067bd82771ea607041408f68838359447b9419b802a009a0b7c6ff03d9045e2e0922725523d12037c5bb11aa21d48b986bf00de3da47a993e504c23d72037c17311aa21d48b98879116621f43f28037093216ec1668009009a01bc8328e530e0a2ae4914858d0bb64b2c8a1811720e501be130806e822f14cc0e088c512a501be0b986bf006e235443e87db283e045c2dd8499059a011c43a917310e645848bd806f205a07d491485f904be1a248e8826e822f098480d40afa1de0c1c854401984fe039200ac211058600542ad82a4802b0a3400a83c1003213940b7401983360a34204819f05962d4c00c835d12560d2200cc28d08120b2c5a9819b033e136c08b401585620a341638015015e066c14682cb153e30dc5948bc6802b0ac40cd828d0812067c35486a70d120b045ef8c37002a0b1c0b58fb12036434c84580350032024c3148809094645ec36083ad089d0b1e20495bf0ace038a00ac2b1051a102416380150ace56fa00ac2c7034a0a3416582c1153e08240cd8409033e30dca2d886523ea2f1c06a82b10d521a240b580150b820b5c954880b22e6181c30285d9055d00563538689200240cc7c6801520550b1e35382c105620a3420482cb0d12038c163900120663e34314827f053640ac29f9452858f1aa4146840901c605ac34482e085830ac414684090d521a24a7182c101c605ac1a582c705c3170416b80350636517ca0682e085af1aa40b585c1051a10240cd868904fe09a47a28f9f00620b5a170c2cb0d120b821a5c28d08120ac4071819b033e1a9c16586891f62406c86990cf0a7e1792163c6a90d4e05ac344834a85830694a7182b103360a34204819f0d521a9c34485672b7e05ac16082c706973e3c13f8269053640ac8d28ff8858f1aa414684092b7e05aca7182890b820b1c01a831b0d7e0a14879431b8d521a9c0b5828d0812066c344827f04d23de483882d794ca20540b98b1a858f1aa40b585c1051a1a2413f82691e8a3e7c0188989095252fa160cfb12036434c14290ce856305140cd8c37051a10240cf82cb153e2bbc2958c3309b613941618c2b022e156c17b4117953e30dc08b8370854b30cc146819b0812067c4954151841605442ad8d0483af4894960419b81920b240cd81d68193) (ReplayFast.packedGroup 6 0xf7463540a791aa21dc475887d0fca21cc8bd84990b8603349e893d52c2a03dc9884095878e0d1a02fc22106dd014e4ca8c42807f0f0404a401982b6045a00ac01505860b24344819b09c213ac00c8c1d178a0d7c6118c1b0416014c56b84c5007e232496085671851014e1af820b0fce19b444c88c9165a4b042a78c2880330064344819b09d6138400a82c300a6029c49583510206091c09f820d01560d2418d9261105e017a055c20d00be19b44178ad705ee30ec9308bc8814f014c344819b09d6138400a82c318960dc45e88c3f0156029c43687ed113e072c934823a81571a240cd84eb09c230fc1618bd106e20054625801906a2040c123926110621fb40e58099827e034a029c689033613ac10684e1002a0b0c164809901a6014c625837117a230fc01f886b014e159c4dd8b4b022a31941b9862f1821029e106841328b6102c3cc8c6307820f0c632403f8d12084401f86a70cda2274975918f25b24a9c24b8495036a40fa029c019002a0b0c053882f00a60d2418d9261048e28540814053814e19b400a82c300a62b5a053c7a50d12066c275820d2c59014e3d28689033613ac1068019002a0b0c16480a7016a02ac49583510206091c02984970b0223148fa80c3080e49841b040c380320d44081868903360054108803f0d4e1bcc30d85872496238c47287d91026521c74c904680a700641a88103048e005416182c9069e014c1ac937d05b60ee2055c7a50d12066c275820d002a0b0cb178b4c814f026400c86890336138400a82c3007e30ec5e48af10cf214ac2c388e30fc6029c12d843b06a2091c08140a7805e4df49ec92d881331a240cd84eb041a138400a82c305921aa405580a70186026402f866d15ae02dc06494728133069462589d317a2275c61f804315f219e40e5806d0fce47d444c92611aa64b6495381570c6602640c581ee818706940618bd118ca010c4d183a4818706943d292bf188a2f5c17b84f12681029e0d28689033613ac106801505862d3433688c910d646dca3382c3002a2d343f391f50d12066c2708c91003213ac108803f0d521a9c6258bd1187e010c1c592610dea3d2c23686530c09017e464946680331a240cd84eb09c2005416486a900d2022c00c80d300be029c055c37106ce49d495f852b07820e741e1835c814f1aa416480150d12066c27084eb00d2022c00c80d300be065c13f82c3169a19b44648713032e519c061405f983a0d7c6118c1b01ae4d0c2838c290f3a017c613401589ae005204dc3f502f900fe01f84e10029019e53983a7063a0a9201fc01500ce00fa04ac3c3024d00fe344803f0335014e57995c115c900fe1ad803f0d5203940f18c91002a022c10880531faa502c7cb405385ee010c1b3852b0a4e0d7430d82b0807f1aa401f801501162bc40f18c3f0a561c4c621403f86b6005201dc189027e065a01ac035050600da01ac037006a03ec7d94035807600dc09980ab21d6437c86c8627012a40744de90dd04d64aa414293ed0be6419c40481fd0bbe45848c0946d1dd2463c01a92ad293100ee04a80370266026c84680ab21be18a401d8fb3203a26f486e803f21ae177401ac423006a09ac95490671012014c113917b22c2584412886ad167a046c194947a813704cc80e803700763ecc01a89bd21ba14c4a719067054e177c48c8053014d025601b813301360252053c03f21ad026e01d8fb3214202ac86f901d21ba026c4048ae302c220d401d8fb3014e0a9ca71908d21b6109c28c40a7a412423490f8397014e436a04dc0ab030a437a04ad0a1006e04cc80e89bd21b202547d98279211a03f411c82fb0606026c86640fd9f66202452c90dd006e04cc05590df01ca009c345868d02c2189c212901d137a0894757917b100e21ec48a8ac50d6e1ad416c82a7219a01e416787e707c603f41bf4095826602ac86f90d90c4e1094850901d137a43741128eaf006a43ac04a81851012204440691810fc623aca36812f017e51f48dd865901ae1c740fe81010d1a1a2c77487e700f2177435a8806830b517c80e41618bbe09ac83340ab895602aa099c275006d04be24b83b0806f00dc7b781f70aae00dc7b780ab8156525a01bc0371ed60984a058f50806f0fb45448f6b1e863db47ad80370c922cec2ef92e70dfe3dc2086c081071a020408681450ab604bc2ac89ca825f0d4406981ff06020cdc60c410d828a02040978015071a009c2ad8351021a034c60d86c910d221046598d2d031a063c6788d270a9634bc16e82d107ea580a097c3930101043660d80d3004e0b841d987a31175020600a828d028a02048d682190ab629e40c38819025e058409480d30ab204cc9d8810d0f5e0ccc6598ce11a5e0b840fe957b19e2251cb2284cb0776028413b83f509a61212086ccb30bfa009c6708d2f1a5a25b41ea8357096e0432099c5590ab604a406981450e26151c6598d2f05c234b419a8d26825308640408129030e058414683f7270e1c4c36f81ad09060012094c5590b0608640408a790252051409c812f030e0a348d6855b02e6061401587eb078207241d183432b8e130c2d0813309a604e41828bed0a860be2099cb3b091e13a4118826d2af204cc86b8fb50d7e43920c2c9c3139606141fa8972830b0284528958a82f7011c166408181020c4c0c281e305160a32040c18500fa)) (q (ReplayFast.packedGroup 6 0xb86acf914885bb50043e3911e85b70d3499342d98b760b32086c10d02b10b3e1a5811a83a31a5c349867103a10b262ad855907063054013835d18d6034c161c51518850a960a2803e8523009c1ce8c2918d60cec628428d835a2fca03dc3fd0db601ea081c7950c9e040a145c55702190a16904909684f7551c57640038006117213cc381007d09c62b180e484bb07f40fd836684430dd478441b9805e08820d9c1670366039c0dc40798e7a01e204ac25d012a547c012426387ca00fa0ffc56301f9076657182fd161d07361939147007d06d60a4803e834b134401f40af83e202ba09ac56302b1047e3e887db22c22394a388ca906520cac4ee805c823b136401f411589be03f2084cadd026903f60038af081e311842fd40c9800e15945784007804e001c07880c901f9040e4a788fd124649e207ecaf915da08f457e40c981920d9c07e8559020503f60038af881e3001c078855915f103c607e80f101920d9c081c0d325662bfa07ec0070c9e2be42ac8afe81e31e6c1b380c9000e2bb407e8adf27a603c207ec491019232441b382f70ab2525c17c8fbd050209cc13f82690dea3e647a584e91f4503c615f8b0481a356e401f40c9800e156c57c40a986a203245f94007800e0d9c10580d115fe193c054904d167e1d94ab782bf0bfa2bfc576892b07a21c0401f84b915f9001e1b3896112ca001c10587a115ca19dc8268aff025e0f9c2aa8af70f9a123457540d18ace001e06880070c9e2bfc2a78af6800f0344248857f06ce324417b815901ca07dc10584bd01a62bdc5728953118e225c24e849b08d2461c1f8844708c2047c1db85bf18a604c42a7887310fa2bfc8bd916110264afc22d891528f2489c5768aeb1f4e3e8c7c787b1052e098c00340d181a60d9c17b87a1299d03362ad81fe819306b477b409f8f3627cc47a939c81030f544a7864f124627ca01fc03f06fe027c5ee80f1021203342ad811503fa032408184d5071a0202066c0f1007e0dfc07e82030192040c26a819a819303c408480cd01a200fc1bf84b3036a04542a380b70192197c45e866d25d503c601f8bdf09be2f8401f8bdf09aa2f8c1bf80f1016e03440fe827081e30eac01f40d1807e15645f7409f807e03c409c809f0812137c06840f181e204262ab803e81e300fc2ac847d0812027c068c03f0ab2049c1fa81d901e232447e5409f8ab600fa04bd257118e47c410580ce807f027c3788be906fe009c01f8bdd041626c44da87a1012e042406883c113f6123414540d1821203440ec809701a62fa41bf8027023a15345f3411da4ae231c8f88d428213025c0698be906fe009c92b88c723e2153c1e18be70782137472b4097807e2f741bf81a5012e0a2a04fc099039a2fbc01f8bdd02123c645f282ff17b2057497983c117d20dfc0139257119223e446291f5119e082c4d889b50f42112415f8bbf023a19dc4009213013e4e720e6c109007e2f741c8961f0ac609ea084c27902122f9c5f680d102e62fa41bf802724ae232447c88c510aa47d44d889b5177e047433b88012426247427685df009a18042a882f7039904265f4837f004e26c44da813f01a609e40848bbe84f300fc13c40d197d20dfc0139257119223e401f8bdd0f424e7414540b38c9e192c14287a1100a200c3ed889301664d149a080d128e902ce92b88c90cda231444c820b0166511c75f941f231d0a2e15f8bbe807f2fa401f8ae708121bc41068bbf12565374a91852717c900fe1bf840917d207dc907892b041a0f045df813f007e049c365896727f9025e013867717d2082c92b92bd1002231446494c924ce23e42dd80270cee47d448e804d242618a41148855005e0a2c3d88be90f42034c4da8bef0f5a0e3c28080971d02043c1e0819285170f0c1f380d2850b17fc3398ba884f7009c15f837f01e2047204fc09f0c52025a04ec71f07f60274128885f065a46f204bc91d009a024c017809684f30afc5ee426f8922056212dc215006d09460fe82f2847b0e3c015838f0e260e3c18b8621047a1fac0e487390ab2071c269815b044d08f61c78440847718f4069423192c61d6a113cfbd1fe23e647eb8f4b061a4eda110d479009a22d210dc4c72ae1086610c8f5f0f8e3d3210cc2192816425c249905a84333fcc80484312005035ea2d8b5b01ad00d6a058034842b01a401a940b00d200d413a842b08c2119480f90250bba02841f788e68143123c050833c8163446c05890788423187448e950e8037155c04040118022006c03e8454841b0a9c09740f58ff2063407a80da83ff15940ac412984361872084c7a124fe232447c866d118a21548fa88cf031e082c1ff86770d66035404f861d242658e4400939d2992012c2ef8093016616ec08481cc802b005409441f5802a147a0bbc01502ed029600a80a483df00542794027802a009a0f4c0150a05041e00a810683c7005413d41d9802a133a0e5c015052106d600a823c835b0054137417f802a05fa0cbc01508f5062e00a84f4830b0054a22417d802a08520b0c015068903a600a80e882b7005425b4157802a20aa099c0152a7904be00a82ce823700541d64115802a2e42081c015199103f600a8b1481f7005414640e5802a07d206bc0151abd033600a8cc28193005466940c38e8605aa05ac0d504060762055c3cf01a6309c1e483d5182a) (q (ReplayFast.packedGroup 6 0x555405484170af102a64e190e121ba1bfc61b407d846a0054143808d04a606b420b91d100f90236096831d0e26251c04685a10f4e1064062408d8c4209b4031812527de26da03ec1e71935015e00a8fd51e8e124c7d0405581fe1e6c25040398bca3afca36403580ba1bfc85e401584fe2a2400a806904b600d401f805506120c3421580691f9a00e435f90fa80ab00d401f801500d2096c0f881c712d100f685e8fad0736418200ac08d007a09ac02b803504fe01540c0807d002a107409780ef0516046a00ac03500aa09fc00a803500aa01f40548419030200f4135805704fe02cc16d86fd01720ea4058827d015902ce01a803f046a1f1c0ec40b18dfa0a2c07440a9827e05dc1fa4055807a015c9e7820900aa100203fc62d0e290056248801502b1016e2c1856e806b051401a404fa8e60bdc0284035809e1564135827f00b60a0c17d8069006a10ac12d847300fe1fac18e93bb05ea02943828703225901fe01a804f09aa04bc239805b01fa09fc034825b085601fc2ac826b050608d426c81490baa039c05882eb0133009c06984b501520a441558102806b013c2ac827f00b600d2027c23500b60a0c13f804f00d2096c0fb945504d60bec9dd846101ca12cc11c82a30131016e02d84df00d20a0c13f826b00b6096c05982bf01021c4c01385410742200402840b380b608d4097827f00d2096c215807f04d60a0c26c85d501ce1c4c2a680b10ac615bc5f980e72a3e3bdc1198643053902c618e84e717e5016e2ab804f89ee016c02b804e8133026438280b0813302640584035806a1fac15f83e3010230ac01380d318724ba4180403585061c4c03480b317e600d2059c71304d62d7a04fc29714a5026609e8a3480d744ac1428fd48003035433b83ff0f2a0f3400081010fce1fa48fa8855021e030447882af02a60262000c3cd01aa19dc3ca806b010a20c442e892300020abc04cd18d032502163fc80ce80f74ccc46488f90cda23148fa87950cee14ecb1c80d524264e7415785bb0bbe4f4441091730a56182203ac2bf000d018615f8080803b04bc008c0610116085c1c68187029e2a240038cc506820ddc1118143070a464c8e8801d05e2004402981f703c6034c100803f0a3a020403d829b004e19dc1ff854f03b204141d1813110fa1f6c03b807501aa013448e883101b6031c085407b811609dc968859b22e101860ff800780a6020404c8367000e009c0308af912c2259457e86772c52021495e406181020264029838f05ca027c1e086f3004e0d9c57a8af915fe0bf405980d307b62bac38f87a10cee58a44009257148a193446288cb23ea01ec03040b38f421fd4059409f8f62009c040836700a63a040698af915fe25844b287a1094e02cc17987f481330d0401380530132319409f80d306e202049748c3f06e207f46318145007e153463a409981320e5c28e8081013e02cc1ae8525056102ce33b80d52c52200495e92570c9600bc46291f50c3a0ab40268b3d104a01d204fc51d0165026628e8053013e0264059cc590a4a31aa04cc053013e147404c8c0d0a4a305204cc0990f420f343fa409f811647446328cc70549021606a867724ae532440088c50b7617fc8fa88550252484a029c053000e0e3428e808b0fd600ac042875302fd0216042838d0fd60f040458a79076a087c0088e4d0102135427884910ab632440698027047a15642fe86190c26027c1f982c902121e6c276846911fa14844a7831a813f087c3da80d102fa0efa042c38d0fd600ac248855b192208f411194e301a20d0a029c23d0ab202041ff84df15e2156c26a80d309e2009c62281c11886014c61d838d0a3a3934045867703fa00ac61e8bf709421b4c0ae918f04a23024068803f0d82027c285864d205213a42774081816615645eb80b3025e0214068803f0ab606ac0d780270692020406941af858e02ca0d5c0b3025e08f45ea40d187b256e2064c4b9007d02ce09780b301920d045e340c995ca02cc5e88bc705ca149c5e640b397a203241058c8a80470d6401193970e4902165e1808501662b94068823d17a2009c5eb8349012e0262068cbc3010a02cc0688bd1004e2f5c1a4855b01a6145416340d183560b02059cae50ab206bc66280d307822f440138349031a1e848f98563179102160428bd7016615645e840b3841615845e340859786034401382d717a21c7c05982072baa084c01f83c12ade2f1c5e4862105ca25e45e68553178202145e742d781a62f0c068802717a2025c1a440d1804e034432782c78aae2f22068c795178603442ad85572726248447c8349178e13541638a250d290b1e28a8bc881a30f041e580d0858302cc647420b97aa032409741ab8166032463c81ab0a562c240a2803f027e2e1490740c981660324105852b1611082e06480b30a4a30e428e8c8883af0f8c01f40c98a56075c10580c915a9082e0f1820b0a4a2e0a105c51d16fd075e3ce81ff071a18ac1e0854f140e2f3a059c0b303570b0409785250a560b5c163851d06cd02ce5ea80b3027e02cc29580c88167034c059803f028a2f542958ae4816706ac0138bd504160f540eb8bc70e364db4326852b179226bc4d580b30ae213345e541ab8f2e02dc0d542fd8416081c1b342f98c420a0409289b700c7188413b826d050613f4207806306450bce57583cd15fd) (ReplayFast.packedGroup 6 0x2cc11a81cd0782203c428917b007202a4b059609011e027a01cc02700320bec72c803129c220443ec88092302007c22f83011832054493d886d113e3afc01c8c2d098241dc41390d880cb526474c906680b3001400f8235039a0f0400c82fb1cb200c4a70880f10a220443f18081025e2a241ec80a900b202c40568027053e19dc31282ad08b247d42914057846a007c00a828700ae0a9c0f982bf04a62a2400f80270e2606fc00c82fb1cb200c4a70880b22e6203c42888110fc6202441a917b0b8e0014035868b00ca3ccc01a9099085a421c10e817906ca0b7c25481d506d200240058049017e0274173406580320bec72c94e1101245ec00f8235175a11c424f961880af08d400f8015050e0014097805700ca17e416a844527d6044426a8c9312f24744a394057825e020411a801f002a0a1c23383010062006417d94e110221f64013824700ae20c43fc8a891cb2202c8b98005039a02bc1ec83e307ca301c07b80d3019e30e2059d07521ae42dc026832b049902c6018801905f653844078851003e005411a8287013e17f405640af9fb23ecc7ea822b1f9d027e002909920b6421c04f908c815b00c400c82fb29c220443f1805907fe2034475880922c245ec2e393d127aa46cc0d4874b0e3e063433b91690f2a03dc47981a323ea215430e937f03be179c99b40a9800a3f647d08fb31f5a027e3818179107501760f98080803f006417d93bb0246005402e8f81006200641c082fb046a0a041349455225641ec00f823e80bb502c00c8321002a017408b8f83000a3d943588743050211347bf405da8160a0402e409182b202362ac8c3880bb2a24134801502460174002832f00320c84046816b054244b2046c123000a017419780190642171c04690fb1fb2500488f82b9260a4262046c12300ba0014197801905f600c4a70880b22e6203c48383210d6202343a18504811b03e4835405d84d200641c0809f18360d441c38af10712081406b886b11f20c8411a82fb006253844059173101a23ac404918122c2171c048805d225a46c43d181d080bb171c002808d0e3201747ec82dd260a4f8484c409f893e00641908491046a0bec01894e1101645cc40688eb101246048b082690122023489691230c4e482a046c5c7000a027c02e907d1fb250048929305011a51e204fc74324161654226409182d641ac07c89e0811b032ca36401f9012458410694788033006401f81391512007a01ad08d1e66437a00fc005046a007c05786bf03b100661348281024600fc0028015046a023401a8415003206840898305006205acacf800505c20e6c27488090dfe14a4451805d275e443a01ac113050209a401a403d838e3a4a01ad40b007e00140608307006a00f2046c005144101f60b980b3025d016606a80d90179015e33b8210800b001401f808d00ae0a0403e4005811a0a040a280a9011a09b402c82bf05f6015c168800517e60f1411c880f120e02442158619015a0bbc1eb8267013d02b602b823503d61ab453f940b01590016054808d04da016415f8057046a0f0c4a38621000a2d145aa8a7e800b0bbc04f80048153051404684fd05d20bb41368059057e015c11a80150152326c2158c850c320e8c01280b10292052c1718967088502c600a8117046a136453f8047043902a617480630c420494169811a811b02341348059057e02a401f8057281602e418780c081530c640464091804e06fc1808bf5183230dc57781bb268e53aa046c05701520bec02c82bf028a08d400a82872776212411c880f120e094c046803721c205bc86e408d968a00845f94059811a048c11a828128aa09a4058803f01020b4400a822500b20c3c08988392292502c4048fd9225244b47c1907d22c214e4a3884e91262013404880b4818300548968f83092641f202cc08d050209a402b816b002a045ca0590fb20d61bfc02c40b9802a12ea058c08d070204ba046c08d00ae02a603e803e811b0524054808d00ae04bc1d780b102e602ce00e841c81631fac2b485fd01020b4405883dd01660a243f585690bfa009c0288677242647d447991690d7902cea54802701a6014433b94c917fa318c57c8c5b031e02d2058c7eb0ad217f404082d1046a07ac0c28011004e014429d8bfd18c6289c05a40ada1be24b487040a9811a08d400a828727d6015c09787eb0e26119c20e8992811b023427e8057002a04bc2b487eb045d028e91989672b01023602b812f002a47443f58713144501f6a0589970e9243ea02dc7ab08ed015e18e812d00b6083c09c82350502015c20195550baa16b403e8415038e2d1c271839f072a0aec23a405780fa016c19f808d00fa016c134831d014629ac1538329027208d41409455002a15dc41c841507d62d1c1cb855909f212448a4940b0432202490c8056811b122c0db407d83de016e02d826d011a0c74096807d08320afc05484030b4216b40c2813302c200440b984d518a502a600a8a89063a08d478491d11936314c26f855b0a8e13540a384890686282203ec05b00ce01f44a281c7063a0fd42ac827080fb13ec02dc31d046a0054143807d249a119c08c805b083212bc095919d0435016e18e801500fa119c11a82870232023409680a90806325c0d886bb04be0e7c02d40a9846a00540d6828680fb0c7411a8015050e0464046940b00fa)))) (q (q (ReplayFast.packedGroup 6 0x72002c00501410426118803e81370bec04d4105854e0442081c2fb09b501ce17d82a700e5040617d834c802f020417d801681f7151404040f9800a123a07bc265007d03d6538808081db0bec07640ef84ce0202075c00507dd0096012808081d3077401f40e7854e05fa009c0130101038e15b808081b70bec0f040d99962020206bd355010103460738080819b0bec4e040c781d60202062cdeb007d030e17d95e88183059c01f40bf926600fa05ec0812a3e00fa05dc2fb29b902e617d8194816b0ba401f40b3863e00fa058c243007d02be14a8080815b0a5c04040a9863a00fa04fc13b007d0276002901e812b001480e4091800a4092047c0051c39020e12a808080ef095c0404071848200fa035c0051f15019e002903e80cb0014813405f800a3ffa02cc0050621015e002831480ab00147fd404b800a3fda024c0051ff1011e0029028808300147ab403d800a416201dc005204100d60029034806300148154029806e05ac8698973219a066416c401f9f6205ac869806f2199006600187130032002404580031382085200cc00300420024041826b011604bc001821504ea0c742ea809517e5002600c80030e26007c00489c1007e0984a57859f0052019c91f94648013006400f8003001204bc2ac8031006a0acc02281c700bd00d600485590032007c130812f14d600f40724031806e119c09782a704c205cc09f94af15120fac2dc859f00520a5401783f7008e112c0f482cc805f3ecc86e81b920cd00a653c812f09b60af415a944a803f0c9400cc003050e04bc12980090e26007c36581f30e7600642b18a50803f1c4c235800507d2034c1f0855900761c4c1e08037028a01441f78afd18c6309c60a817523a603d44364019800a00dc8138fff1f1618a401795ab2039002600482fb018900260048015864a00fa004c0030042071c002800307de309c069802718d60d7495992bf1886137c631400384fe09cc00f838f0006002409f855b13250026001801f002a00241c78992802b0e3400f4009800a007c0018559187208f40cd8415002a0bec1c681470aae053400c80410c9e002482c86ff087d007e00f80030199007e139802928aa000c00a82fb04d2038c002902b022e00cc00f4029800600541a895ad05f65962001c27f0006159400180290062156c23380e50992111c0de8c5306fa16c40b8403180061594002802908ce00c4072856b088e09cc7c7842e8063156c0014029827e000a00fc00502d6012c815400394b20014001838d08361054139801505f6007c0a389670ac6153c15483f91f1d007e00a826904e6000c20a838f071a0bec0a380310052007a018c00509be13542a38489003e3e3c11d40298902034a001c01505f6044c00a82fb006201242ac83c3030600a400183950ac6153c19f803501ca13240384003802a0bec096820f08ce0dec59085a7242a00d40af800308e900a60028273053651540188269002a0bec00f85ed03ca2ee421988790052241c7fd8ff501763ff2024c01505f609cc14d9455006209a40028127013605ac024902a80630014018855903120f0413983510ac6153c072856b1f1e306c06982c50395000e26480028097045c024cff9005210ca01ac559031609c2018ca7b002b00fc1c0827f007e0e1c134812f06420c6413980310072005423c81c51922158c01a4039801615640a4899a802b09a4097803905660524139831906420e241c3804b002a01242b180050cb63e3ca394015802a03f2025c559022a0524024c2e31352052c09d82950a5200b40b689a0807309a40978321063209cc0a4814b027600d47338536806b0b8c2ea8378806300140b5902b022e2ebc81a8033039d007e002800902d640ac7fc8baf05360f7a00cc00520aa030c82b40158ac62672004c005205640cc24c8f8c800b00240f68004801312b4002c0151072007c0048037000a502c7b28f830e061d32005c4b91325002609c8a89009200c400c82fb046a0e8c11f8811104600e400484910016117c07d84c1296e0a4a005c01f046a00d4024803100320bec1d1823f101e2144002826d0015012600f8035046a00140e68009092200549b2871314a2089c0e384fe807300e401a8031003e006417d8235074608fc40887d910460124136817908c5012686f94b721dd00e601a803100320bec11a9455007208fc40887d900aa4eec147911c80132a24004826d006a001400c82fb003e00c411a83a3047e203c4288e590017437c85f907b225e0cac2b94009806a00c400f801905f6001411a9455047e396440488111016437c85f8fd7225605e410e8705106a1f643f1917300ee002400580490096161c2da836b05be03dc05f82e701b6176447e959a80ab3a6489b40398062006417d801f046e202c8b988110fb2202443f803521da170487681c321c900d600c82fb2776001400f8235039a00e4013864f0922006400a8091004200d4040812f00220f8c1f2817301a60e740ab825d01aa02dc02a403580721244013864f0122001400f8235039a2944197803100320beca7088110fb220248b0917b054e00d4136806508be02ca01ac2a7003e006417d8015046a07cc03580571e6600d484c87050a2d015e00f8fd9086a145a01cc0570bfa09b402c82a7057e001400f803100320beca70880922c2396440887d900ca) (ReplayFast.packedGroup 6 0x302200cc02706ba0b0c60a4001800a0184004828b000a1fac0eb80d3034a09740138aef06022714603871f031a000200bc8fd0ff21fb43e780cf06a5002e01e8064801300240058017054a0d9a00bc37102e614ac00a835c801700140fb800904ee09b40058061004e19dc2fe94c9000a01846328017002230ca00bc005004e1e54030867704ee17f40fb8173002a318c62984fd0d2e0e845fe88f900ca011c39e824a802b00143108a168017001413187ab01460f740844009800a0184004801102e6002c1b880c90a21002e0028061001200440b981f70192002c629852b002e0984058801518d6098c3d584e50eb5005e00281f70baa0054635826308a2016a00ac005004e004410181730cee4134a39843d012e01ea005c005019201840048011040603540b980270cee0ffc0fb8c630f36314c0058261018a2ff436a8155151200540da9365086a1ecc0698043034e158c0ed874118c9002e0758c6280130a940054005801200642ad8559028229ec002828104ee0a0c136803114fd001600480190ab6156453d81390006005c00282610051001600280190272000c012801a802f002400280190ab615640a08a7b0272000c106857f04ea022c53f8713002d00660fb8009000a05cc10680030032030c141826d074629e400f86190c4200d4a32816313d60404056830a803f001409f8135163900660fb800300120014011808b00320ed409f802504c22a241a0802912ce48144ee8cf501da519400f4029951200240028141013605ac00f806f0216047c2c540258006001409f83b50032022c1068009050e01740d6802528ca29fc0a0922101d900960018712804707dc0018009000a05cc09f80d3004a098454484110046067c0708028804707dc001800500460094208800912be167c2dc8a89008a098409f820d02e626142c881371e121944a328103006e02bc017826f02f600b2012c1f70006008c002820d00120a1c02e81ad032e1c4ca32805f02b2046c1fb849108fe12cc85c803a804707dc001826b0e2600242c88f0928ca56b2004c2a5000b004c004802304ee09b40028621041a03340124005804609dc0048005019a264c02385590ba100160138023027209b41418277041a1bcc01c808f0096107c04a804700ca0134a5b803318320c040a8887316b61e8c8b08865000a093c12680df0bc61b6403c403980120be401c4023801204e401182610e26010400c800904ea010423380490ab2013e629844704e1012600482750082119c02484df1512156c066813901a605044b9806280930024066825b18a6111c02880e50922159451f814100da1ecc0b580a720c9010606689930ab230e460c8aef2b7a17449ac956900ad008e38980090272008c00c820d019a0854143805d035a033453f813901d6073406d80aa8047002409c820d1936009c06680d9012201943458022807309ec05d82588047009c4c98c1917ea0c0461b85590a8e092461c871d1861002600480138246000e14080028013008c106800904ee09b4009802584b60254023804b296e21cc8b094990091004e01180090c2609b430c820d0026156401c8bf3017a009426f811d008203f417581b519320262020c11d01520482004c023041a004c215803901120024020804f04c2013c0388559151206d404f80d3018e137c03184df0856135402a40639886311437b8c1a80ab3edc2a380fb090d013e2158559050e29fc04180770baa04740da819c808308340448039051a2fcc040828680270104130803903ee008c0448277001201c410680551cce259c2b3856306da14340278013086a48dc07b40558082098401c806318a6008c044827703ee002403880b104b6083405981b5013e031c228816d017e00940ce86ad02d643543d9959905310106031803900460834020826d0096314c28494ed0093117c04e404183ee018c01180890012012201ec0550082019c21c803c80c700e41068bf301b2314a01cc0210047008c0318277186e005401c87b280c7018c2ac8023004e02240438c3901421034b0380b580ca193c28d40a1804e0a1c12381ad18322bbc5fa8c37040a2d6c9cb9366810f008c0cf40639326008e01182770191008e044820d00c6156406e80b50046021c032855702b5008e013805d0142038c14380d7048e30641808aef17ea008c61740b580c604945a24063ab5a08343898b4504da018cb3380b501ea046a044c44101d208545f980e908560a0c13a826b041a02f4060808901a217540778025094603c2074c26b04ea01a4106954f004e30641808aef040a11040cf8c3700961c9443687ed0a52463c61794ed185a027422980e881bf450c2ca8b94814f0f7c8664093839a0b441d1825b00ca29fc04a804b008e00d447d800529821d0ca5b80d50cae144c43988790cee16342ca862922c2241c15686c7266e31cc4164049812a23ec049403584b60254025800503f100c608b8035006210e4024409394fe01940238743000a450c2ca866e801f0a6c1d1825b00ca025402380f900d6017c06f804b084208a43dd80a7012621f4026800e821743e41228fc080df41c4835806f1f3d00fe4ed90e0805309d40144039807200fa005c00b007d01f6153807c8143546c01f4099813200fa040c081036600fa029c2a700a500461538010800f0a9c003401d854e)) (q (ReplayFast.packedGroup 5 0x7240008139005608f42ac800d001231ac622836301f1002600280070006156400684df000204e4015823d004e1e540048065014a193c0794009800a080c001800709aa137c000823d0ab2009c1b180a5189e05e4320400780060a2c001808d000e00140018139005602d40134007800a000c11e83310001000e002800306e20184003835d0a5600741804007800a01840018371000e001400882e50a4e0ac2003c301000700140048007004e018400881730016000c13a827708ce10dc0078429254e314c223822c801f05cc0278c6480070014005800900c2004410180d503ee000c00380270032003c083852b094231ac07f961f0ac6074a007c00500120184008800b03ee000c54480070002318c63283632c3e01ac2b18042801700240fb80030041002600281f70006002420e800a801300140048061004e07dc0018417002a20f2005c9930013001c00483c31871001e0028017001e009c3ca873b03ee00040308003000e19dc06a81730406002c13a827704c2006a005c0050016003c0fb8003002e1cec030800702e6000400c8c53003e09b427e83bd0125007e002873b000e080c06a80270f2a0a1c12384a123ca1f3c327817914fe1d0c6534017800a003c00581f700c2000c03e8992801f00142b4800b800a0004007827704ea005c0058415004e1e5439d8061000e098433b80d502e6080c00dcc5308ce088421b8447077a0394544854d003612fc116401b83ee00046318c4b18b61b0421a9365019627b401f400f800a005c0058415004e1e5439d81f700020184003817300322a24629801b0bfa09b427e9183077a0a24007401b800a005c39d8061000e05cc00584150032080c06a80270cee0f043ca800101ce091c250891d23ca1f3c416864f02f22104a398059099a0b440828466803300140b9800104d608541de822118a5005e00280170016105420b873b000220f42c8816507a609f405c8339080a07d200bc993001700140058277082a1c4a005c73b0012002c0b9800d80ea0012005c005082a0024310841909621cecb228979001a001420a841700020184003800b00e60a1a005c001042a0d545fe852717f500260058008802b01a44008c328017001420c84152c8a003478c841703221c4c38882830c2e1b7c53c82cf0219002600284150832005403f4001800a09e400280090fd601840eb83c1034a15640698001073a305c06a818d0fee02dc62284df0119000600280090fd6075c0698027027200ac03081a5047a000426f805303f6006400b806901d617f413684ed001623f432780851811005e01387950cee096c00b84ed176e1c0437c864f02d2) (q (ReplayFast.packedGroup 1 0x1e54004892111f2018433b86950602193c26f81c0801300142ac839d047a0d743608027243a16a438e864f059615240e04007800a000c00384df0fd6) (ReplayFast.packedGroup 0 0x13000a000c2ac802700021fac1e08007073a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34040 : (runProg 6 (evenMask 217) (s34040,get4 s34040 0) p34040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h74 h84 h86 h88 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u106 (R u74 Z2169 74) 106) 110)
  have u108 := (R u110 (R u106 (R u74 Z2175 74) 106) 110)
  have u98 := (R u110 (R u106 (R u74 Z2180 74) 106) 110)
  have u122 := (R u110 (R u106 (R u74 Z2181 74) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7191,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4400,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5350 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,Z6091,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z181 84),Z3644,(R Z7397 u122 122),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4733,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1912,Z5477,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6340,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3842,Z7703,(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,Z4955,Z1292,Z1292⟩,⟨Z2099,(R Z5708 u36 36),Z2099,Z2099⟩,⟨Z3086,(R Z6564 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z602 74),Z4104,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u84 Z1431 84),Z5094,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2478 u40 40) u46 46),Z5869,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3255 127),(R Z6846 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,Z7230,(R u65 Z27 65)⟩,⟨Z810,Z4480,Z810,Z810⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5368 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z6188,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7568 u98 98),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R (R Z4790 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z1953 104),Z5531,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u104 Z2897 104),Z6438,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z423 1),Z3877,(R (R Z7742 u98 98) u105 105),(R u1 Z423 1)⟩,⟨(R u74 Z1326 74),Z4989,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2238 u105 105) u108 108),Z5748,(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨(R u63 Z3136 63),(R Z6627 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1467,(R Z5148 u36 36),Z1467,Z1467⟩,⟨(R u113 Z2528 113),Z5978,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z6922 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3566,(R (R Z7256 u98 98) u122 122),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z904 84),Z4592,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1788 u36 36),(R (R Z5387 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6230 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z288,Z3741,(R (R Z7596 u98 98) u122 122),Z288⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4866 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2004 104),Z5555,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,Z6486,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z499 74),Z3996,(R Z7852 u122 122),(R u74 Z499 74)⟩,⟨Z1371,(R Z5019 u36 36),Z1371,Z1371⟩,⟨(R u110 Z2330 110),(R Z5785 u36 36),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3186,Z6714,Z3186,Z3186⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z4272 u22 22) u86 86),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1500,(R (R Z5314 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6020,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R Z6982 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R Z7322 u98 98),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4680,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z1851 104),(R (R Z5412 u22 22) u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2793,Z6264,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z328 79),Z3797,(R (R Z7651 u98 98) u122 122),(R u79 Z328 79)⟩,⟨Z1256,Z4919,Z1256,Z1256⟩,⟨(R u104 Z2068 104),(R Z5608 u36 36),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3049 127),(R Z6532 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4057 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1407,Z5056,Z1407,Z1407⟩,⟨(R u110 Z2390 110),Z5823,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3235 63),Z6806,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4308 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1533,(R (R Z5331 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2606 49),Z6054,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,(R Z7010 u105 105),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7199,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4424,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1606,(R (R Z5354 u22 22) u86 86),Z1606,Z1606⟩,⟨(R (R Z2671 u20 20) u36 36),Z6096,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z186 84),Z3651,(R Z7422 u122 122),(R u84 Z186 84)⟩,⟨Z1023,Z4747,Z1023,Z1023⟩,⟨Z1919,Z5498,Z1919,Z1919⟩,⟨Z2859,(R Z6347 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3848,Z7710,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1299,Z4965,Z1299,Z1299⟩,⟨Z2189,(R Z5716 u36 36),Z2189,Z2189⟩,⟨Z3106,Z6572,Z3106,Z3106⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z5105 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2510 49),Z5890,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6904,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7237 u122 122),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4500,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5372 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6195 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7576,(R u65 Z238 65)⟩,⟨Z1141,(R (R Z4795 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1960,Z5536,Z1960,Z1960⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6447 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3881,(R (R (R Z7758 u98 98) u105 105) u122 122),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1341,(R Z5002 u36 36),Z1341,Z1341⟩,⟨(R u44 Z2252 44),(R Z5757 u36 36),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3152 127),(R Z6667 u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4188,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1479,Z5159,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z5988,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6959,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,(R Z7264 u122 122),(R u1 Z89 1)⟩,⟨Z934,Z4604,Z934,Z934⟩,⟨Z1797,(R (R Z5392 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2753,Z6236,Z2753,Z2753⟩⟩,⟨⟨(R Z297 u86 86),Z3761,(R Z7631 u122 122),(R Z297 u86 86)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4890,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2010 104),Z5563,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,(R Z6492 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4016,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1389,Z5030,Z1389,Z1389⟩,⟨(R u110 Z2376 110),Z5791,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3200 u46 46),Z6723,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4278 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1506,(R (R Z5318 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2549 49),(R Z6026 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6989,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7341,Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4693,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1871,(R (R Z5416 u22 22) u86 86),Z1871,Z1871⟩,⟨(R Z2803 u86 86),Z6286,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R Z7661 u105 105),(R u79 Z341 79)⟩,⟨Z1262,(R (R Z4939 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u104 Z2072 104),Z5639,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3057 127),(R Z6538 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4064,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1418 u20 20),(R (R Z5076 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 Z2394 110),Z5833,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3241 63),Z6818,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4332 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1545,(R (R Z5336 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2610 49),Z6060,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R Z7025 u105 105),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7218,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4436,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1630 u24 24),(R (R Z5359 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2682 84),Z6170,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3666,(R Z7428 u105 105),(R u1 Z199 1)⟩,⟨(R Z1048 u22 22),(R Z4758 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1924,Z5509,Z1924,Z1924⟩,⟨(R Z2881 u24 24),Z6408,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7730,(R u88 Z393 88)⟩,⟨(R Z1309 u10 10),Z4973,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u44 Z2197 44),Z5723,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6596,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4128 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1439,Z5112,Z1439,Z1439⟩,⟨(R u49 Z2516 49),Z5954,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,Z6908,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z7245,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4556 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1735 u36 36),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2718 49),Z6202,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z249,Z3726,Z7585,Z249⟩,⟨(R u88 Z1156 88),(R Z4803 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 Z1970 110),Z5541,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u49 Z2921 49),(R Z6454 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7774,(R u65 Z449 65)⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z5762 u36 36),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u127 Z3163 127),Z6702,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R (R Z4257 u22 22) u86 86),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨Z1490,Z5166,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z5996,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z6971,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3585,(R Z7281 u105 105),(R u1 Z103 1)⟩,⟨(R Z941 u20 20),Z4620,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1808,(R (R Z5396 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2774,Z6248,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z302 15),Z3765,Z7640,(R u15 Z302 15)⟩,⟨Z1235,Z4899,Z1235,Z1235⟩,⟨(R u104 Z2059 104),Z5577,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3018,Z6497,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),Z4030,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,Z5043,Z1394,Z1394⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5803,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3211 110),Z6752,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4294 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1513,(R (R Z5323 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2571 113),Z6035,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3351,(R Z6993 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3620,Z7351,(R Z163 u36 36)⟩,⟨(R u84 Z1005 84),Z4708,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1886,Z5427,Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6304,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z3823,(R Z7688 u98 98),Z349⟩,⟨Z1282,(R (R Z4943 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u104 Z2077 104),(R Z5663 u36 36),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3068,(R (R Z6546 u98 98) u105 105),Z3068,Z3068⟩⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,⟨Z1423,(R (R Z5080 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6828 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4352,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1550 u86 86),(R (R Z5340 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3403,(R Z7036 u122 122),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7226 u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),Z4460,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u88 Z1647 88),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2689 84),Z6182,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R (R Z7452 u98 98) u122 122),(R u1 Z213 1)⟩,⟨Z1065,(R (R Z4786 u22 22) u86 86),Z1065,Z1065⟩,⟨Z1943,Z5517,Z1943,Z1943⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6412 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3873,(R (R Z7735 u98 98) u105 105),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u74 Z1317 74),Z4980,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2204,Z5739,Z2204,Z2204⟩,⟨Z3124,(R Z6608 u105 105),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4154,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R Z5138 u36 36),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z5963,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6915,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R Z7249 u98 98),(R u1 Z45 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4576 u36 36),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1782,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6222,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3733,(R Z7589 u98 98),(R Z268 u22 22)⟩,⟨(R u88 Z1162 88),Z4822,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1993,(R Z5547 u36 36),Z1993,Z1993⟩,⟨(R u49 Z2932 49),Z6464,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3978,(R Z7806 u105 105),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1364,(R Z5012 u36 36),Z1364,Z1364⟩,⟨(R Z2317 u46 46),(R Z5777 u36 36),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3175,(R Z6708 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4263 u22 22) u86 86),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1495,Z5188,Z1495,Z1495⟩,⟨Z2541,(R Z6007 u105 105),Z2541,Z2541⟩,⟨Z3317,(R Z6976 u105 105),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R Z7292 u122 122),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),Z4640,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1814,(R (R Z5407 u22 22) u86 86),Z1814,Z1814⟩,⟨(R Z2778 u22 22),(R Z6254 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3773,(R Z7644 u98 98),(R u15 Z314 15)⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨(R u104 Z2063 104),Z5599,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3036 63),Z6522,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4044,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1400,Z5049,Z1400,Z1400⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5810,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3223 110),(R Z6763 u122 122),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4300 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1527,(R (R Z5327 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u49 Z2595 49),Z6043,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R (R Z7000 u98 98) u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3637,(R Z7359 u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z4720,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1896,Z5463,Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6312 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z7695 u98 98),(R Z374 u24 24)⟩,⟨Z1287,(R (R Z4948 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u104 Z2081 104),Z5696,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3080,(R Z6559 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u44 Z585 44),Z4088,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1427,(R (R Z5085 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5862,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6837,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R Z4384 u36 36),Z758,Z758⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5344 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6072,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7177,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7192 u98 98),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4404,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5351 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z6092,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u84 Z183 84),Z3645,Z7411,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4735 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1913,Z5478,Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6342,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3843,(R Z7704 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,Z4960,Z1293,Z1293⟩,⟨(R Z2104 u42 42),(R Z5711 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3087 44),(R (R Z6566 u98 98) u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u74 Z603 74),Z4108,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1432,Z5096,Z1432,Z1432⟩,⟨(R u110 (R u104 Z2494 104) 110),Z5875,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3256 127),(R (R Z6847 u98 98) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7232 u105 105),(R u65 Z28 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5369 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,Z6190,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z232 65),Z3697,Z7569,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R (R Z4791 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z1954 104),(R Z5532 u36 36),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u88 Z2898 88),Z6440,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3878,(R Z7745 u98 98),(R u1 Z424 1)⟩,⟨(R u74 Z1328 74),Z4991,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2240 u108 108),Z5749,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),(R Z6628 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,Z4176,Z669,Z669⟩,⟨Z1470,(R Z5153 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z5980,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z6930,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7257,(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4597,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1789 u36 36),(R (R Z5388 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6231 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R Z7604 u122 122),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4870,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2006 104),Z5556,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2980,Z6488,Z2980,Z2980⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4000,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1382,Z5023,Z1382,Z1382⟩,⟨(R u110 Z2331 110),(R Z5786 u36 36),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3195,Z6719,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z714 74),(R (R (R Z4274 u22 22) u36 36) u86 86),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1501,(R (R Z5315 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z6022,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6983,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7331 u122 122),(R u65 Z129 65)⟩,⟨(R u84 Z998 84),Z4684,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1854,(R (R Z5413 u22 22) u86 86),Z1854,Z1854⟩,⟨Z2800,(R Z6272 u105 105),Z2800,Z2800⟩⟩,⟨⟨(R u79 Z331 79),Z3799,Z7652,(R u79 Z331 79)⟩,⟨Z1257,Z4920,Z1257,Z1257⟩,⟨(R u104 Z2069 104),(R Z5615 u36 36),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3050 127),(R Z6534 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4058 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1410,(R (R Z5073 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u110 (R u106 Z2391 106) 110),Z5824,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3237 63),Z6807,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4310 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1538,(R (R Z5332 u22 22) u86 86),Z1538,Z1538⟩,⟨(R u49 Z2607 49),Z6055,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,Z7013,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7215,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4426,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1627 u24 24),(R (R Z5355 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6098 u122 122),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z187 84),Z3661,Z7423,(R u84 Z187 84)⟩,⟨Z1038,Z4749,Z1038,Z1038⟩,⟨Z1920,Z5504,Z1920,Z1920⟩,⟨Z2860,(R Z6348 u122 122),Z2860,Z2860⟩⟩,⟨⟨Z390,Z3854,(R Z7711 u122 122),Z390⟩,⟨Z1301,Z4966,Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z5719,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,(R Z6579 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z619 15),Z4120,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1436,Z5106,Z1436,Z1436⟩,⟨(R u49 Z2511 49),(R Z5915 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6905,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7238 u98 98),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4508,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5373 u22 22) u36 36) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6196 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R Z7577 u122 122),(R u65 Z239 65)⟩,⟨Z1142,(R (R Z4796 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u110 (R u104 Z1964 104) 110),Z5538,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6448 u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3882,(R Z7766 u98 98),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1343,Z5003,Z1343,Z1343⟩,⟨(R u44 Z2261 44),(R Z5758 u36 36),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),(R Z6668 u105 105),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R (R Z4253 u22 22) u86 86),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨Z1480,Z5161,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R Z5990 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z6960,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R Z7266 u105 105),(R u1 Z90 1)⟩,⟨Z935,Z4608,Z935,Z935⟩,⟨Z1798,(R (R Z5393 u22 22) u86 86),Z1798,Z1798⟩,⟨Z2755,Z6242,Z2755,Z2755⟩⟩,⟨⟨(R Z298 u86 86),Z3762,(R Z7632 u122 122),(R Z298 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4892,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2029,Z5572,Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R Z6494 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4018,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1390,Z5032,Z1390,Z1390⟩,⟨(R u110 Z2377 110),Z5792,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3201 u46 46),Z6729,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4282 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1507,(R (R Z5319 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2550 49),(R Z6027 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z6990,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R Z7343 u98 98),Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4696,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1873,(R (R Z5417 u22 22) u86 86),Z1873,Z1873⟩,⟨(R Z2804 u86 86),Z6288,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7665,(R u79 Z343 79)⟩,⟨Z1264,(R (R Z4940 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u104 Z2073 104),Z5641,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3061 127),(R Z6539 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1420 u20 20),(R (R Z5077 u22 22) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u110 Z2398 110),Z5853,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3242 63),(R Z6819 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4336,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1547 u86 86),(R (R Z5337 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2621 113),(R Z6062 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R Z7026 u105 105) u122 122),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7219,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4448,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1631 u24 24),(R (R Z5360 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2683 84),Z6172,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R Z7433 u122 122),(R u1 Z200 1)⟩,⟨Z1049,Z4764,Z1049,Z1049⟩,⟨Z1930,Z5510,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6409 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z3861,(R Z7731 u122 122),(R u104 Z394 104)⟩,⟨(R Z1311 u10 10),Z4975,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u44 Z2198 44),Z5724,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6599 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4136,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u84 Z1440 84),Z5114,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2517 49),Z5955,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),Z6909,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z7246,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4560 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5378 u22 22) u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),Z6204,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3729,Z7586,Z258⟩,⟨(R u88 Z1158 88),Z4807,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,(R Z5542 u36 36),Z1977,Z1977⟩,⟨(R u49 Z2926 49),(R Z6455 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u74 Z486 74),Z3886,(R Z7775 u122 122),(R u74 Z486 74)⟩,⟨Z1356,Z5008,Z1356,Z1356⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),(R Z5764 u36 36),(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z4258 u22 22) u86 86),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z5998,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z6972 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3586,(R (R Z7282 u105 105) u122 122),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z4628,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1809,(R (R Z5404 u22 22) u86 86),Z1809,Z1809⟩,⟨(R Z2775 u22 22),Z6249,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3767,Z7641,(R u15 Z305 15)⟩,⟨Z1236,(R (R Z4905 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u104 Z2060 104),Z5578,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3024 63),Z6500,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4032,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1395,Z5045,Z1395,Z1395⟩,⟨(R u110 Z2383 110),Z5805,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u110 Z3213 110),Z6753,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4297 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,(R (R Z5324 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2574 113),Z6036,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3352,(R (R Z6995 u98 98) u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3632,(R Z7352 u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4712,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1892,Z5439,Z1892,Z1892⟩,⟨(R u63 Z2811 63),Z6308,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3826,(R Z7689 u98 98),Z353⟩,⟨Z1283,(R (R Z4944 u22 22) u86 86),Z1283,Z1283⟩,⟨(R u104 Z2078 104),Z5674,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,(R (R Z6547 u98 98) u105 105),Z3071,Z3071⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨Z1424,(R (R Z5082 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5857,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6829 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4356,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1551 u86 86),(R (R Z5341 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2633 113),Z6068,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7227,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4462,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u88 Z1650 88),(R (R Z5364 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2690,Z6184,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R Z7460 u122 122),(R u65 Z221 65)⟩,⟨Z1069,(R (R Z4787 u22 22) u86 86),Z1069,Z1069⟩,⟨(R (R Z1948 u40 40) u46 46),Z5519,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2886,Z6416,Z2886,Z2886⟩⟩,⟨⟨Z406,Z3874,(R Z7738 u98 98),Z406⟩,⟨Z1319,(R Z4981 u36 36),Z1319,Z1319⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z6618,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4156,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1456,Z5139,Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z5964,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6916 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R (R Z7251 u98 98) u105 105),(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4580 u36 36),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1783,(R (R Z5382 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6224,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z269,Z3735,(R (R Z7591 u98 98) u105 105),Z269⟩,⟨(R u88 Z1165 88),Z4855,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1998 u40 40),(R Z5548 u36 36),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6472 u105 105),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z3980,(R (R Z7807 u105 105) u122 122),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1366,(R Z5013 u36 36),Z1366,Z1366⟩,⟨(R Z2318 u46 46),(R Z5779 u36 36),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3177,(R Z6710 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z705,(R (R Z4266 u22 22) u86 86),Z705,Z705⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6008 u105 105),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R Z7297 u98 98),(R u65 Z118 65)⟩,⟨(R u84 Z952 84),Z4644,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1815,(R (R Z5408 u22 22) u86 86),Z1815,Z1815⟩,⟨(R Z2779 u22 22),(R Z6255 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R (R Z7646 u98 98) u105 105),(R u15 Z315 15)⟩,⟨Z1247,(R Z4911 u36 36),Z1247,Z1247⟩,⟨(R u104 Z2064 104),Z5602,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3037 63),Z6524,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4046,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1401,Z5051,Z1401,Z1401⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5811,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3225 u122 122),Z6767,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4302 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1529,(R (R Z5328 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2596 49),Z6044,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,Z7001,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z172,Z3639,(R Z7360 u98 98),Z172⟩,⟨(R u84 Z1011 84),Z4724,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1897,(R Z5464 u36 36),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6316,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3830,(R (R Z7696 u98 98) u122 122),(R Z375 u40 40)⟩,⟨Z1288,(R (R Z4949 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u104 Z2082 104),Z5700,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3082,(R Z6560 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z593 74),Z4092,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u84 Z1428 84),(R (R Z5086 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5863,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6838 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4386,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5346 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R Z6079 u105 105),Z2645,Z2645⟩,⟨Z3458,Z7186,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7193,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4408,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),Z6094,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z3647,Z7412,(R u84 Z184 84)⟩,⟨(R u84 Z1016 84),Z4740,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1917,Z5495,Z1917,Z1917⟩,⟨(R u127 Z2852 127),Z6344,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3845,(R Z7706 u105 105),(R u88 Z382 88)⟩,⟨Z1295,Z4962,Z1295,Z1295⟩,⟨(R Z2107 u42 42),(R Z5713 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3091 44),(R (R Z6567 u98 98) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u74 Z605 74),Z4112,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1433,Z5101,Z1433,Z1433⟩,⟨(R u110 (R u104 Z2495 104) 110),Z5886,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3257 127),Z6861,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,Z7235,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5370 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6192,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3699,Z7570,(R u65 Z233 65)⟩,⟨Z1075,(R (R Z4793 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u110 Z1958 110),Z5533,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u104 Z2899 104),(R Z6445 u122 122),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R (R Z7747 u98 98) u122 122),(R u1 Z426 1)⟩,⟨(R u74 Z1331 74),Z4996,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u44 Z2248 44),Z5752,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3140 63),(R Z6663 u105 105),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨Z1471,(R Z5155 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z5982,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z6936 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3574,(R Z7259 u105 105),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z915 u86 86),Z4599,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1791,(R (R Z5389 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6232 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3758,(R Z7611 u122 122),Z295⟩,⟨(R u88 Z1218 88),Z4877,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2007 104),Z5558,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2983,(R Z6490 u122 122),Z2983,Z2983⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4012 u36 36),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1383,Z5025,Z1383,Z1383⟩,⟨(R Z2347 u105 105),(R Z5788 u36 36),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3198 u46 46),Z6720,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R (R (R Z4275 u22 22) u36 36) u86 86),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z1503,(R (R Z5316 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7332,(R u65 Z130 65)⟩,⟨(R u84 Z999 84),Z4688,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1863 104),(R (R Z5414 u22 22) u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2801 u86 86),Z6282,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3800,Z7658,(R u79 Z335 79)⟩,⟨Z1259,(R (R Z4937 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u104 Z2070 104),(R Z5616 u36 36),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3051 127),(R Z6535 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4059 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,(R (R Z5074 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5826,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3238 63),(R Z6808 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4316,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1539,(R (R Z5334 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u49 Z2608 49),Z6056,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,Z7014,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7216,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4428,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1628 u24 24),(R (R Z5357 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6099 u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z189,Z3663,(R Z7424 u98 98),Z189⟩,⟨(R Z1044 u22 22),(R (R Z4752 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1922,Z5505,Z1922,Z1922⟩,⟨Z2870,Z6404,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z391 88),Z3855,(R Z7720 u105 105),(R u88 Z391 88)⟩,⟨Z1303,Z4968,Z1303,Z1303⟩,⟨(R u44 Z2192 44),Z5721,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6580 u105 105),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4126 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1437 84),Z5109,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2514 49),Z5942,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6906,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,Z7239,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4546,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5374 u22 22) u36 36) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2713 49),Z6198,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z244,Z3706,(R Z7578 u98 98),Z244⟩,⟨(R Z1153 u24 24),(R (R Z4797 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5539,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨Z2912,Z6452,Z2912,Z2912⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3883,(R (R Z7767 u98 98) u122 122),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1344,Z5004,Z1344,Z1344⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z5759 u36 36),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u127 Z3154 127),(R (R Z6669 u105 105) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4254 u22 22) u86 86),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1481,Z5163,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z5991 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6961 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,Z7270,(R u1 Z91 1)⟩,⟨(R Z938 u20 20),Z4612,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1799,(R (R Z5394 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2764,Z6244,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u86 86),Z3763,(R Z7633 u98 98),(R Z299 u86 86)⟩,⟨(R u88 Z1228 88),Z4894,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2057 104),Z5573,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2990 u42 42),(R Z6495 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u74 Z506 74),Z4020,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1392,Z5034,Z1392,Z1392⟩,⟨(R u110 (R u106 Z2379 106) 110),Z5793,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R Z3202 u46 46),Z6749,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4290 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R (R Z5321 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z6028 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,(R Z6991 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z7344,Z152⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4700,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1874,Z5419,Z1874,Z1874⟩,⟨(R Z2805 u86 86),(R Z6290 u122 122),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3816,Z7685,(R u79 Z344 79)⟩,⟨Z1265,(R (R Z4941 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u104 Z2074 104),Z5659,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3062 127),(R Z6540 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1421,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1421,Z1421⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z6826,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4340,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1548 u86 86),(R (R Z5338 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2622 113),(R Z6063 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z7034,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7221 u105 105),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z4452,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u88 Z1643 88),(R (R Z5361 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2687,Z6174,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7436,(R u1 Z201 1)⟩,⟨Z1063,(R (R Z4784 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1931,(R Z5511 u36 36),Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6410 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3866,(R Z7732 u122 122),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1314 u10 10),Z4976,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u44 Z2199 44),Z5726,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3122 u108 108),(R Z6600 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4140,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1443,Z5134,Z1443,Z1443⟩,⟨(R u49 Z2518 49),Z5956,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6911 u105 105),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z7247 u122 122),(R u1 Z41 1)⟩,⟨Z864,(R Z4568 u36 36),Z864,Z864⟩,⟨(R Z1737 u42 42),(R (R (R Z5379 u22 22) u36 36) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2727 113),(R Z6210 u105 105),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z260,Z3730,(R Z7587 u122 122),Z260⟩,⟨(R u88 Z1159 88),Z4811,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1989,(R Z5543 u36 36),Z1989,Z1989⟩,⟨(R u49 Z2927 49),(R Z6456 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z3911 u22 22) u86 86),(R (R Z7786 u105 105) u122 122),(R u74 Z488 74)⟩,⟨Z1357,Z5010,Z1357,Z1357⟩,⟨Z2295,(R Z5774 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6706 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4259 u22 22) u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1493,Z5179,Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z5999,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),Z6973,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7290,(R u65 Z115 65)⟩,⟨(R u84 Z949 84),Z4632,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1812,(R (R Z5405 u22 22) u86 86),Z1812,Z1812⟩,⟨(R Z2776 u22 22),Z6250,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7642 u122 122),(R u15 Z308 15)⟩,⟨Z1238,Z4906,Z1238,Z1238⟩,⟨(R u104 Z2061 104),Z5581,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3025 63),Z6504,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4036,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,Z5046,Z1397,Z1397⟩,⟨(R u110 Z2384 110),Z5807,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3217 110),(R Z6754 u98 98),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4298 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,(R (R Z5325 u22 22) u86 86),Z1519,Z1519⟩,⟨(R (R Z2593 u98 98) u122 122),Z6040,(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3353,(R Z6998 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3633,(R Z7353 u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4713,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1893,Z5450,Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R Z6310 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3827,(R (R Z7691 u98 98) u105 105),Z354⟩,⟨Z1285,(R (R Z4946 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u104 Z2079 104),Z5678,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u44 Z3074 44),(R (R Z6548 u98 98) u105 105),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4084 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1425 84),(R (R Z5083 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5858,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6833 u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4364,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1552 u86 86),(R (R (R Z5342 u22 22) u36 36) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2634 113),Z6070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7175,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7228 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4464,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1655,(R (R Z5365 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u84 Z2691 84),Z6185,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R (R Z7478 u105 105) u122 122),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R (R Z4788 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5521,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u104 Z2888 104),Z6420,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R Z7739 u98 98),(R u1 Z420 1)⟩,⟨(R u74 Z1320 74),Z4985,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R Z2236 u105 105) u108 108),Z5745,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨(R u63 Z3127 63),Z6620,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4160,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1464,Z5144,Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6920,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3561,(R Z7254 u98 98),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z888 u20 20),(R Z4584 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1786 u36 36),(R (R Z5384 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6226,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3738,(R Z7594 u98 98),(R Z270 u22 22)⟩,⟨Z1181,(R Z4859 u36 36),Z1181,Z1181⟩,⟨(R Z2001 u40 40),(R Z5550 u36 36),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),Z6482,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z3986 u22 22) u86 86),Z7815,(R u74 Z497 74)⟩,⟨Z1369,(R Z5017 u36 36),Z1369,Z1369⟩,⟨(R Z2319 u46 46),(R Z5783 u36 36),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3182,(R Z6711 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4267 u22 22) u86 86),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1497,Z5192,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6018,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7320,(R u65 Z126 65)⟩,⟨Z961,Z4648,Z961,Z961⟩,⟨Z1817,(R (R Z5409 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2781,(R Z6256 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z318 15),Z3793,(R Z7649 u98 98),(R u15 Z318 15)⟩,⟨Z1248,Z4915,Z1248,Z1248⟩,⟨(R u104 Z2065 104),Z5604,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3042,Z6526,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z5052,Z1404,Z1404⟩,⟨(R u110 Z2388 110),Z5812,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3232 63),Z6768,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4305 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1530,(R (R Z5329 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2597 49),Z6050,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3641,(R (R Z7361 u98 98) u122 122),(R u84 Z175 84)⟩,⟨(R u84 Z1012 84),Z4728,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1900,(R Z5465 u36 36),Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z6328 u105 105),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3831,Z7697,(R (R Z376 u24 24) u40 40)⟩,⟨Z1289,(R (R Z4950 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2095,Z5704,Z2095,Z2095⟩,⟨(R u44 Z3083 44),(R Z6562 u98 98),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u74 Z594 74),Z4098,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u84 Z1429 84),(R (R Z5087 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5864,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6840 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4388,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5348 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z6080 u105 105),Z2647,Z2647⟩,⟨Z3460,(R Z7187 u122 122),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,(R Z7196 u105 105),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4420,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6095,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z185,Z3649,(R Z7413 u98 98),Z185⟩,⟨(R u84 Z1020 84),Z4742,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1918,Z5497,Z1918,Z1918⟩,⟨Z2855,(R Z6346 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u104 Z383 104),Z3847,Z7709,(R u104 Z383 104)⟩,⟨Z1297,Z4964,Z1297,Z1297⟩,⟨(R Z2108 u42 42),(R Z5715 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,(R (R Z6568 u98 98) u122 122),Z3093,Z3093⟩⟩,⟨⟨(R Z616 u108 108),Z4114,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u84 Z1434 84),Z5104,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2509 49),Z5887,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z6883 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,Z7236,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4498,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5371 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6194 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R Z7572 u105 105),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z4794 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u110 Z1959 110),Z5534,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6446 u122 122),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z429 u10 10),Z3880,(R (R Z7757 u98 98) u105 105),(R Z429 u10 10)⟩,⟨(R Z1336 u122 122),Z5001,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u44 Z2249 44),(R Z5756 u36 36),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3151 127),(R Z6664 u105 105),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨Z1478,(R Z5156 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z5986,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6944,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7263,Z88⟩,⟨Z917,Z4600,Z917,Z917⟩,⟨Z1796,(R (R Z5391 u22 22) u86 86),Z1796,Z1796⟩,⟨Z2750,Z6234,Z2750,Z2750⟩⟩,⟨⟨(R Z296 u86 86),Z3759,(R (R Z7622 u105 105) u122 122),(R Z296 u86 86)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4889,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2009 104),Z5560,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2986 u42 42),(R Z6491 u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4014,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1388,Z5027,Z1388,Z1388⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5790,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3199,(R Z6721 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z1504,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z6986 u105 105),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7333 u98 98),Z139⟩,⟨(R u84 Z1000 84),Z4692,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5415 u22 22) u86 86),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2802 u86 86),Z6284,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R Z7659 u122 122),(R u79 Z340 79)⟩,⟨Z1260,(R (R Z4938 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u104 Z2071 104),Z5623,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3056 127),(R Z6536 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4060 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1416 u20 20),(R (R Z5075 u22 22) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5828,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3240 63),(R Z6817 u122 122),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4320,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1542,(R (R Z5335 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2609 49),Z6058,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R Z7015 u122 122),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z7217 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z4432 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1629,(R (R Z5358 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2681,(R Z6100 u122 122),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3665,Z7425,Z194⟩,⟨(R Z1046 u22 22),Z4757,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1923,Z5508,Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6406,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3859,(R (R Z7722 u105 105) u122 122),(R u104 Z392 104)⟩,⟨Z1306,(R Z4969 u36 36),Z1306,Z1306⟩,⟨(R u44 Z2193 44),Z5722,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3119 u122 122),Z6592,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4127 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1438 84),Z5111,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),(R Z5950 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z6907 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7240,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4548,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5376 u22 22) u36 36) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),Z6200,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z247,Z3725,Z7580,Z247⟩,⟨(R Z1154 u24 24),(R (R Z4798 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z1966 104),Z5540,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u49 Z2920 49),(R Z6453 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R (R Z7768 u98 98) u122 122),(R u65 Z446 65)⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z5760 u36 36),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u127 Z3162 127),(R (R Z6672 u105 105) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4255 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1482,Z5164,Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z5992 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),(R Z6970 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R Z7271 u122 122),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),Z4616,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1800,(R (R Z5395 u22 22) u86 86),Z1800,Z1800⟩,⟨Z2767,Z6246,Z2767,Z2767⟩⟩,⟨⟨Z300,Z3764,Z7635,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4895,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2058 104),Z5575,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2991 u42 42),(R Z6496 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5802,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R Z3203 u46 46),Z6751,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4292 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1512,(R (R Z5322 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2568 113),Z6034,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3341,(R Z6992 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,Z7350,(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z4704,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,Z5420,Z1885,Z1885⟩,⟨Z2806,(R Z6292 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R Z7687 u122 122),(R u79 Z346 79)⟩,⟨Z1268,(R (R (R Z4942 u22 22) u36 36) u86 86),Z1268,Z1268⟩,⟨(R u104 Z2076 104),Z5661,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R (R Z6545 u98 98) u105 105),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1422 84),(R (R Z5079 u22 22) u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5855,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3245 63),Z6827,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4348,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1549,(R (R Z5339 u22 22) u86 86),Z1549,Z1549⟩,⟨(R u113 Z2623 113),(R Z6064 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7035 u122 122),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7224,(R u65 Z22 65)⟩,⟨(R u79 Z790 79),Z4456,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u88 Z1646 88),(R (R Z5362 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2688 84),Z6176,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3672,(R Z7450 u98 98),(R u1 Z211 1)⟩,⟨Z1064,(R (R Z4785 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1934,Z5515,Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6411 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3868,(R Z7733 u98 98),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1315,Z4977,Z1315,Z1315⟩,⟨Z2203,Z5730,Z2203,Z2203⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6607 u105 105),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4152 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨(R u49 Z2520 49),Z5962,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),Z6914,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7248 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4572 u36 36),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1765,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6212 u105 105),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z262,Z3732,(R Z7588 u98 98),Z262⟩,⟨(R u88 Z1161 88),Z4814,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1990,(R Z5545 u36 36),Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z6460,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z3976,Z7794,(R u106 (R u74 Z489 74) 106)⟩,⟨Z1361,Z5011,Z1361,Z1361⟩,⟨Z2313,(R Z5775 u36 36),Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R Z6707 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4262 u22 22) u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1494,Z5181,Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6000,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,Z6974,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7291 u122 122),(R u65 Z116 65)⟩,⟨(R u84 Z950 84),Z4636,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1813,(R (R Z5406 u22 22) u86 86),Z1813,Z1813⟩,⟨(R Z2777 u22 22),Z6252,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7643 u98 98),(R u15 Z309 15)⟩,⟨Z1241,Z4909,Z1241,Z1241⟩,⟨(R u104 Z2062 104),(R Z5598 u36 36),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3031 63),(R Z6512 u105 105),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,Z5047,Z1398,Z1398⟩,⟨(R u110 (R u106 Z2385 106) 110),Z5809,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u110 Z3219 110),Z6762,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4299 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1522 u22 22),(R (R Z5326 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2594,Z6042,Z2594,Z2594⟩,⟨Z3355,(R Z6999 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3635,(R Z7354 u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4716,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1894,Z5462,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6311 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,Z3828,(R Z7694 u98 98),Z364⟩,⟨Z1286,(R (R Z4947 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u104 Z2080 104),Z5694,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u44 Z3079 44),(R Z6558 u98 98),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u44 Z583 44),Z4086,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1426,(R (R Z5084 u22 22) u86 86),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5859,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z6836,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4368,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1553,(R (R Z5343 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6071,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7176,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z7229,(R u65 Z26 65)⟩,⟨(R u79 Z794 79),Z4468,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1659,(R (R Z5367 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u84 Z2692 84),Z6186,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7567,(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z5528,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6428 u105 105),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z421 1),Z3876,(R (R Z7740 u98 98) u122 122),(R u1 Z421 1)⟩,⟨(R u74 Z1322 74),Z4987,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2237 u105 105) u108 108),Z5747,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨(R u63 Z3128 63),Z6622,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z5970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6921,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7255 u98 98),(R u65 Z64 65)⟩,⟨(R Z889 u22 22),(R Z4588 u36 36),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1787 u36 36),(R (R Z5386 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6228,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3739,(R Z7595 u98 98),(R Z272 u22 22)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4864 u36 36),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2002 u40 40),Z5553,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2972,Z6484,Z2972,Z2972⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z3992,(R Z7817 u122 122),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1370,(R Z5018 u36 36),Z1370,Z1370⟩,⟨(R u110 Z2329 110),(R Z5784 u36 36),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3184,(R Z6712 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4270 u22 22) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1499,(R (R Z5313 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6019,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z6981 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7321,(R u65 Z127 65)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨(R u104 Z1850 104),(R (R Z5410 u22 22) u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2790,Z6260,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R Z7650 u98 98),(R u15 Z320 15)⟩,⟨Z1254,Z4917,Z1254,Z1254⟩,⟨(R u104 Z2067 104),Z5606,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3045 127),(R Z6530 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4052,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1406,Z5053,Z1406,Z1406⟩,⟨(R u110 Z2389 110),Z5814,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3234 63),(R Z6783 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4306 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1532,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2598 49),Z6052,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R Z7008 u122 122),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3642,Z7368,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4732,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1901,(R Z5469 u36 36),Z1901,Z1901⟩,⟨(R u127 Z2847 127),Z6338,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3832,Z7702,(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,(R (R Z4951 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2096,Z5707,Z2096,Z2096⟩,⟨(R u44 Z3085 44),(R Z6563 u98 98),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,⟨Z1430,(R Z5092 u36 36),Z1430,Z1430⟩,⟨Z2454,Z5865,Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z6845 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4392,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5349 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z6090,Z2652,Z2652⟩,⟨Z3462,Z7190,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34040 ok34040)
