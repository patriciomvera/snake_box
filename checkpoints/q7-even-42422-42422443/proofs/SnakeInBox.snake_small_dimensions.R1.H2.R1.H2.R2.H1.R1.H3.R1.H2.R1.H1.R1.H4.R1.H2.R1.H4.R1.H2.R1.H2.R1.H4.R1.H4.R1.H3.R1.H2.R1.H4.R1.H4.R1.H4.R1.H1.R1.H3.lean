import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s31108 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 9003074038853966594068) (lf 90117)) (node (lf 352291) (lf 1135030262339436640) (lf 9003074068540780544074) (lf 352291)) (node (lf 130306155323533) (lf 860264503768612872) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679251) (lf 1062977062656868447) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 100066497314832) (lf 129749620555812) (lf 5033517067)) (node (lf 1089973376418857106) (lf 136347495825424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728709) (lf 1004393986301149204) (lf 1728709) (lf 1728709)) (node (lf 1121531563521933496) (lf 7453313342881852227592) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268876933) (lf 1008913529384468508) (lf 8560136024794692288562) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 819740898383806492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980222109) (lf 134155384815652) (lf 16980222109) (lf 16980222109)) (node (lf 2105473) (lf 1098955282677268492) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 112155286855744) (lf 9003074058645175894072) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 8265060179407863906358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 7231871355800711905300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3342701) (lf 882803388063301668) (lf 1335443)) (node (lf 1515687) (lf 1008889885857349648) (lf 1515687) (lf 1515687)) (node (lf 131405532717255) (lf 882810539452432392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566579) (lf 8707493781512778776584) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887797112474035109892) (lf 13087146000) (lf 8707709970787567370278) (lf 9887797112474035109892)) (node (lf 7852204069) (lf 981868287690653720) (lf 7852204069) (lf 7852204069)) (node (lf 65426781003799) (lf 945837291984273428) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 117658683621422) (lf 8560199075189475590194) (lf 14429642899)) (node (lf 8389107771) (lf 918820093407363100) (lf 8389107771) (lf 8389107771)) (node (lf 17248821457) (lf 1004403883382341674) (lf 17248821457) (lf 17248821457)) (node (lf 3187075) (lf 9002839847275296391180) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 927853686511222860) (lf 8707773033276978577468) (lf 10537312397)) (node (lf 7046995977) (lf 1008918473160097856) (lf 7046995977) (lf 7046995977)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8560090972305744085012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 1044936275599491108) (lf 13221568645)) (node (lf 12550758539) (lf 7516569616) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 1044957718224109576) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896983) (lf 765686706262540296) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706443) (lf 918841536568459288) (lf 7231952432688632627242) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 963853888912883736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 105015306240036) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050861) (lf 9002947931467330224136) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252200188107194376) (lf 107214598045750) (lf 846777890921480248) (lf 84628054252200188107194376)) (node (lf 1564855) (lf 102258876825646) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7453376395475658784780) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 963883583041880142) (lf 7748542345840383574084) (lf 1319063)) (node (lf 129206509461643) (lf 8043708269816829296716) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 936859779543466058) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293509) (lf 7748479269057321205780) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 10939293712) (lf 1062957271447273508) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 927853678659469328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097870) (lf 891789698409218060) (lf 15034097870) (lf 15034097870)) (node (lf 66528305946681) (lf 7674611221371986198536) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 9002956957358282653738) (lf 12013707411)) (node (lf 66524816023607) (lf 8265123213309972791320) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101288605) (lf 114362027737124) (lf 15101288605) (lf 15101288605)) (node (lf 115457138689183988937637950) (lf 7748299120674179547148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 107214866481210) (lf 9002902921859335503928) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 1117004865827602478) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 1004418177973239864) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 1044912086343942156) (lf 3408159) (lf 3408159))) (node (node (lf 2214830097) (lf 1117010366271782998) (lf 9003074065242245660740) (lf 2214830097)) (node (lf 59928551661581) (lf 981902374027870294) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 115455096979538) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 8560181044298291658772) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1098969576328445988) (lf 1106053)) (node (lf 1466531) (lf 138549404860528) (lf 8707908152260916215888) (lf 1466531)) (node (lf 15906480269) (lf 1004384089891045384) (lf 15906480269) (lf 15906480269)) (node (lf 8255332435) (lf 1099008064269221996) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624254603) (lf 13086752784) (lf 1099008059235991588) (lf 13624254603)) (node (lf 3825623061) (lf 6715317487938654404632) (lf 3825623061) (lf 3825623061)) (node (lf 14161584277) (lf 1004403881905946644) (lf 14161584277) (lf 14161584277)) (node (lf 8389615707) (lf 8707691939896383438856) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 1116999920441557020) (lf 7453367409167124955186) (lf 1677910035)) (node (lf 102816351084699) (lf 7527109337371195686940) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 860290894061338662) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 6789203536828359393292) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478020867438799912972) (lf 117660831105088) (lf 7748515319844572790844) (lf 10478020867438799912972)) (node (lf 4765294601) (lf 1116992771199991862) (lf 4765294601) (lf 4765294601)) (node (lf 15638257831) (lf 936856481008582724) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 7674611227969055965204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3441009) (lf 945853783786012708) (lf 872488965)) (node (lf 15637733513) (lf 85764994203664) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092566125297806) (lf 891787499385962504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681444) (lf 6567707497755597504520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758603405) (lf 138551552344080) (lf 9002893904764476096550) (lf 13758603405)) (node (lf 7852236821) (lf 1134990677302951960) (lf 7852236821) (lf 7852236821)) (node (lf 999917328870719638) (lf 122605479329812) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619436) (lf 7748524298456525225992) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1253401) (lf 123151745138723) (lf 8560226096787239862322) (lf 1253401)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 93464864423978) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7748479264659274694668) (lf 3252619) (lf 3252619))) (node (node (lf 270363) (lf 981896882039767116) (lf 9002947960054632546364) (lf 270363)) (node (lf 7047159817) (lf 1008923970718318656) (lf 7047159817) (lf 7047159817)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 7231952420594004721684) (lf 3522875) (lf 3522875)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 909830483788398628) (lf 882786900221427845)) (node (lf 1400973) (lf 927841584031383568) (lf 1400973) (lf 1400973)) (node (lf 5436448785) (lf 1098953083654496264) (lf 5436448785) (lf 5436448785)) (node (lf 16712130803) (lf 882780298319003656) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907356971112272592904) (lf 981874339165716504) (lf 9002839863767970807850) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 1134990677303099416) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694859) (lf 105015977410596) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980484285) (lf 8707908112678497615880) (lf 16980484285) (lf 16980484285))) (node (node (lf 88520954912905) (lf 963877534855512118) (lf 7453367412465659838520) (lf 88520954912905)) (node (lf 11806492703664705601568) (lf 1116994970222805038) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 122607492595762) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8707754992490189996044) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 9002920942854914785348) (lf 1269911)) (node (lf 8634058123378647646346) (lf 9150548943038434689100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 1044946177043005514) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260743) (lf 9002857866071852417044) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 10939293760) (lf 1044943972181000228) (lf 13745036271623)) (node (lf 7717969971) (lf 112157702848528) (lf 7717969971) (lf 7717969971)) (node (lf 63228026183699) (lf 105012756414476) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950812216) (lf 6936777487219280986120) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 89620667170844) (lf 6936804531906789441586) (lf 14161436819)) (node (lf 8120639513) (lf 9298167903037351002136) (lf 8120639513) (lf 8120639513)) (node (lf 16980336845) (lf 122609640030244) (lf 16980336845) (lf 16980336845)) (node (lf 2105567) (lf 9002677717688710758412) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 9002920936257845018680) (lf 10537361555)) (node (lf 1026932878448541828) (lf 123152819290158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1062950674377728056) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 9003056020057410568204) (lf 3178789) (lf 3178789))) (node (node (lf 4362346521) (lf 1008926174237950042) (lf 936857580050448454) (lf 4362346521)) (node (lf 130306155323595) (lf 9150593984532266614870) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 8560199058696801173524) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 882798990016725028) (lf 1597573)) (node (lf 56628540203047) (lf 83565970915344) (lf 1062977062656868440) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 860278797419986952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 630578717038575624) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 113262784528400) (lf 6936777503711955402790) (lf 13624369291)) (node (lf 7852236851) (lf 8043483061248158040088) (lf 7852236851) (lf 7852236851)) (node (lf 2007189) (lf 882786897200971796) (lf 2007189) (lf 2007189)) (node (lf 16980599019) (lf 7674692286165279014920) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 107214597963822) (lf 8560172053591711318066) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 918820090991345692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002812825677532119052) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361549) (lf 123158389325888) (lf 9002893916859104002108) (lf 10537361549)) (node (lf 7047159879) (lf 981886979388473402) (lf 7047159879) (lf 7047159879)) (node (lf 16577781927) (lf 107758515585092) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 6789203541226405904404) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1098976173398310948) (lf 1409392645)) (node (lf 15637880969) (lf 1008892084880637968) (lf 15637880969) (lf 15637880969)) (node (lf 5436465229) (lf 936853734980976648) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 7305577260705321746440) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 819744752580083736) (lf 9003074048749571244070) (lf 1140973575)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1062930883168428052) (lf 6510288983) (lf 6510288983)) (node (lf 14020102025498824900668) (lf 9002902895471056437256) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 48932092846101) (lf 10939662382) (lf 1044932977064869938) (lf 48932092846101)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1098971775352168490) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 112163273179212) (lf 8707908141265799938108) (lf 221207)) (node (lf 99740291179273090748661770) (lf 1117012562409111616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1044943978019749958) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 828743701202665492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 1062952873400696868) (lf 2617368583)) (node (lf 1548429) (lf 102258876825616) (lf 1548429) (lf 1548429)) (node (lf 7584096337) (lf 105012755988492) (lf 7584096337) (lf 7584096337)) (node (lf 16577880279) (lf 74772696563720) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512712200) (lf 89620399128600) (lf 9002857878166480322602) (lf 10035389081661512712200)) (node (lf 9076653869361651925142) (lf 8265060162915189489688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844702937114) (lf 107758515421220) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056863) (lf 6124985642184786214924) (lf 1056863) (lf 1056863))) (node (node (lf 6789122479188201341064) (lf 1008913531129298998) (lf 8560172056890246201400) (lf 6789122479188201341064)) (node (lf 581699) (lf 119852807749678) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 846777891391242296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 8560199054298754662412) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 9002947964452679057476) (lf 1237135)) (node (lf 59928820162635) (lf 9298140910026889052236) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726093) (lf 1098989367538212938) (lf 15906726093) (lf 15906726093)) (node (lf 3244363) (lf 7748515297854340235284) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 10939662403) (lf 1044946171204288548) (lf 9739988966106397196292)) (node (lf 32439284424723) (lf 113257214492688) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512453668770955282) (lf 1062926485121916940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775456441) (lf 7674647250169005228040) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329107) (lf 918820090991370268) (lf 7748461271151486107698) (lf 1946329107)) (node (lf 136901614297241) (lf 837755296490569756) (lf 136901614297241) (lf 136901614297241)) (node (lf 2072801) (lf 127556167467044) (lf 2072801) (lf 2072801)) (node (lf 2056415) (lf 882782497342259212) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 8707800052675719594040) (lf 12550627467)) (node (lf 56630687883271) (lf 138546787516462) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676933) (lf 882810542942093372) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 846758097832935444) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 1117012565295038554) (lf 1098987168514900038) (lf 6510092321)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 127558314950744) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 8560226080294565445652) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1044928579017981988) (lf 1597575)) (node (lf 10847144912192639614982) (lf 918817891967762448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858300559) (lf 860288693024784392) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 7453115184498247565320) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 119859854393360) (lf 7231952430489609371686) (lf 15944059559947)) (node (lf 4094107685) (lf 83567179055128) (lf 4094107685) (lf 4094107685)) (node (lf 48934106587207) (lf 1004411578487455764) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 7305793433487435923464) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 13086752814) (lf 8560181060790966075442) (lf 10268893319)) (node (lf 4362575931) (lf 1116978477548437532) (lf 4362575931) (lf 4362575931)) (node (lf 12986944728738332016672) (lf 122606687289382) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249050849) (lf 7674674273965792755724) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813397) (lf 136352529055808) (lf 8560181066288524214332) (lf 10805813397)) (node (lf 7047094341) (lf 1135009369000771642) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 1044957722250641476) (lf 8121098345) (lf 8121098345)) (node (lf 3424567) (lf 7453286327881157722132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 909828284765110308) (lf 4630683653)) (node (lf 58827831894059) (lf 4295344144) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 74773166751752) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982863588) (lf 8559955857719852957704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723147) (lf 107212584779800) (lf 801734198066298922) (lf 5301723147)) (node (lf 30239992635415) (lf 7527109335172172431384) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 105014500835364) (lf 5973401625) (lf 5973401625)) (node (lf 16980599021) (lf 9002920909869565952008) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054144109948558278664) (lf 138551552344110) (lf 9003056040948131495986) (lf 84628054144109948558278664)) (node (lf 516155) (lf 100059853537326) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 846774592856358962) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 882782498684698636) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 1135019264605519907) (lf 891820484265033796) (lf 778263)) (node (lf 129206509478091) (lf 136347495825472) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 1062972120894373958) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 7231970434992514236436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 936856480001851428) (lf 10134560903)) (node (lf 129754989936780) (lf 123151745286160) (lf 129754989936780) (lf 129754989936780)) (node (lf 123709085573325) (lf 1004400582834143244) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577650871) (lf 747672310840082440) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 1134996726496591896) (lf 9002893906963499352106) (lf 3422773267)) (node (lf 4362543159) (lf 8265105198911463276568) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 122608834625572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007679) (lf 7231790286609372577804) (lf 1007679) (lf 1007679))) (node (node (lf 828750302635278472) (lf 1116999922186387510) (lf 7674737348549831868472) (lf 828750302635278472)) (node (lf 1630403) (lf 138546787123246) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1004410481391730744) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 8560226075896518934540) (lf 3473693) (lf 3473693))) (node (node (lf 1826959) (lf 1008923975214694486) (lf 1062957271447437380) (lf 1826959)) (node (lf 59928551710733) (lf 1135019264605814860) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484301) (lf 1044949475577888848) (lf 16980484301) (lf 16980484301)) (node (lf 3391821) (lf 9002893894868871446548) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 89620666875920) (lf 1062963868517138468) (lf 1138699)) (node (lf 133602945163411) (lf 119854284357648) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134419) (lf 105013292859412) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 9002812823478508863496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876947) (lf 963877533110681628) (lf 9002839868166017318962) (lf 10268876947)) (node (lf 32439015923739) (lf 1008892084880785436) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980385949) (lf 129749620613156) (lf 16980385949) (lf 16980385949)) (node (lf 2023615) (lf 945832893064970252) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 1062950674377670712) (lf 1286173)) (node (lf 1035945575865442498) (lf 1008906378532094006) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 1098983325056270396) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 81369766330388) (lf 3227943) (lf 3227943))) (node (node (lf 123156108116120) (lf 123156241973344) (lf 1044946171204403274) (lf 123156108116120)) (node (lf 130306155323589) (lf 1135043453861691504) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577380161132323209296) (lf 134153237332056) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3391835) (lf 1062930883168370708) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 828753594659684388) (lf 155653)) (node (lf 417827) (lf 1135030264486920288) (lf 1044949469739286608) (lf 417827)) (node (lf 15906480325) (lf 630578720997998600) (lf 15906480325) (lf 15906480325)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 107214597963792) (lf 134148203937828) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 138546787516432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007251) (lf 860285395295158292) (lf 2007251) (lf 2007251)) (node (lf 1153058410315186360) (lf 7674674271766769500168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 89620667564060) (lf 8707709977384637136946) (lf 10537312389)) (node (lf 103916399648939) (lf 7527091322972686172188) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266031079580) (lf 860285396503117862) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 8658067577) (lf 6936723446222775697420) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 112163272884288) (lf 7305793462074738245692) (lf 10477894764999764770828)) (node (lf 5436399685) (lf 8265123229802647207990) (lf 5436399685) (lf 5436399685)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 6789167512429386874900) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3285391) (lf 891810587452260388) (lf 1597587)) (node (lf 1368201) (lf 83570400100368) (lf 1368201) (lf 1368201)) (node (lf 113813078204559) (lf 882780300131205128) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 9002641686692668473352) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537246859) (lf 136350381572112) (lf 9002857875967457067046) (lf 10537246859)) (node (lf 7852204053) (lf 1008889885857529880) (lf 7852204053) (lf 7852204053)) (node (lf 103367511432038939215052822) (lf 1004418175557320724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 8707745983091911983112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 117660831105070) (lf 9002920932959310135346) (lf 12282159239)) (node (lf 68723570860061) (lf 9150503880653881835548) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 882798991828877354) (lf 15101206689) (lf 15101206689)) (node (lf 3195139) (lf 7231970430594467725324) (lf 3195139) (lf 3195139))) (node (node (lf 12684861589) (lf 963882481382768716) (lf 936852082492309564) (lf 12684861589)) (node (lf 7047159889) (lf 112157702848576) (lf 7047159889) (lf 7047159889)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 8707664924895688933396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1062950674377408548) (lf 10000375941)) (node (lf 15772115115) (lf 136347495284752) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 1062954524547579912) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896951) (lf 801715503818375176) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 927848735823216664) (lf 7305739408983605051434) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1008889885857677336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 122607492284452) (lf 8120901657) (lf 8120901657)) (node (lf 16980549869) (lf 1044909887320686600) (lf 16980549869) (lf 16980549869))) (node (node (lf 84122774184073) (lf 918834390481076278) (lf 8560136028093227171896) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 918836583665713198) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 891817741525762098) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 7748524300655548481548) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 981897979403911246) (lf 909834882774548548) (lf 1319055)) (node (lf 8634058124478226456770) (lf 927853680941187148) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930661) (lf 1004417079669555274) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 846758099712180244) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 89620667195420) (lf 1098986069003108388) (lf 13356032135)) (node (lf 1466419) (lf 963882476215304208) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 909804096918732812) (lf 15034097868) (lf 15034097868)) (node (lf 66527500640313) (lf 765686709349597192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 1044928579018358826) (lf 14161191059)) (node (lf 66524279136281) (lf 9150566928849641881624) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794253) (lf 114355585286180) (lf 1794253) (lf 1794253)) (node (lf 2105595) (lf 666609716570521612) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 918836589504331834) (lf 909828285704781880) (lf 6107144219)) (node (lf 15369609413) (lf 1135019264605519918) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 105015709204536) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1062926485121859596) (lf 3473695) (lf 3473695))) (node (node (lf 4362346525) (lf 1117010368419266646) (lf 909835982286176326) (lf 4362346525)) (node (lf 12249124497688531337228) (lf 9150566962934502342742) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 122609640079442) (lf 7584211023) (lf 7584211023)) (node (lf 3539279) (lf 9002902902068126203924) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 801734195516096548) (lf 1138821)) (node (lf 1315106069256880132) (lf 1135043456478969976) (lf 9003056057440805912656) (lf 1315106069256880132)) (node (lf 8707800064226900869260) (lf 105012487553032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7718199347) (lf 1099008059235991647) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 112161125400592) (lf 6936741474914936373286) (lf 11476787339)) (node (lf 7852204083) (lf 702645109048705048) (lf 7852204083) (lf 7852204083)) (node (lf 16443400341) (lf 860290892853379092) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 9002839845076273135624) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 1134996726765027356) (lf 7674728338052042227762) (lf 1677910023)) (node (lf 138001260109979) (lf 8264979100320919928860) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 882810541465698342) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 6936777489418304241676) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 119857706909760) (lf 882808886963765308) (lf 86322065875085)) (node (lf 5973352519) (lf 9298276005921082507318) (lf 5973352519) (lf 5973352519)) (node (lf 16040911047) (lf 1004417079266902084) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 7748398204264028389396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 97862440861732) (lf 1409359877)) (node (lf 1515657) (lf 837755296490422288) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125265038) (lf 1004411577682149384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 6789068426640514777096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095354028164) (lf 878287699444989976) (lf 891803991590617126) (lf 918820095354028164)) (node (lf 7852040213) (lf 819738699360550936) (lf 7852040213) (lf 7852040213)) (node (lf 1108007568553951382) (lf 1044940126843371540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 891787498916200456) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301653) (lf 123156241842222) (lf 9002947954557074407474) (lf 31337759301653)) (node (lf 8389107741) (lf 9298122869240100470812) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 122606955724842) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 846753701665669132) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 1008918477656555596) (lf 8560235109484052758588) (lf 270359)) (node (lf 50033081294923) (lf 1117010363385823296) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 108864469663814) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3416479) (lf 936852081955274788) (lf 1105927)) (node (lf 1941675) (lf 1008906378532012048) (lf 1941675) (lf 1941675)) (node (lf 62128917192781) (lf 1099000913752653832) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 891787497707962376) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389073414974177288) (lf 981891931351760920) (lf 7674692304856976687146) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 7600977376260437671960) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033349713947) (lf 103360468844580) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131196) (lf 9003056017858387312648) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715631349909) (lf 981884785264377910) (lf 7674728341350577111096) (lf 101715631349909)) (node (lf 11806492703664705568800) (lf 1135009369000722478) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1044940128856637490) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 9002902897670079692812) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 113260637323342) (lf 936856480538820676) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8265123241897275113548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 1044946171204460618) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293511) (lf 7305793440084505690132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 112161125400643) (lf 1098987168514752548) (lf 13745036271621)) (node (lf 3959840787) (lf 1117004865827602448) (lf 3959840787) (lf 3959840787)) (node (lf 12470512453668972421186) (lf 76972190007308) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445145505848) (lf 7231925392399170682888) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 107212853215260) (lf 7231952437086679138354) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 1116976278525575192) (lf 66524816023577) (lf 66524816023577)) (node (lf 14698520733) (lf 12818513956) (lf 14698520733) (lf 14698520733)) (node (lf 2105535) (lf 801717702841630732) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 7748569360841078079544) (lf 10537361547)) (node (lf 6912860231) (lf 1117015860944044078) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 1062972119954849848) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 9003074034455920082956) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 1008926176385433690) (lf 8560226107782356140102) (lf 6509830169)) (node (lf 114912724082829) (lf 9298167937122211463254) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 1098993765584724050) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 8707773011286746021908) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 891806189405683748) (lf 1138823)) (node (lf 56628003266567) (lf 819738698689216528) (lf 1099005860212703320) (lf 56628003266567)) (node (lf 100949364644900102929432590) (lf 1004393985495842824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 6789032397843495747592) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 117658683621392) (lf 7231925408891845099558) (lf 13624500363)) (node (lf 3422855189) (lf 8264843990133075312664) (lf 3422855189) (lf 3422855189)) (node (lf 16443285653) (lf 1004410478975811604) (lf 16443285653) (lf 16443285653)) (node (lf 16980598971) (lf 846751502642413576) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 102265520603182) (lf 9002893911361545863218) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 963856087936139292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 945847187588923430) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 7231952416195958210572) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684861595) (lf 10939662400) (lf 7453376421863937851452) (lf 12684861595)) (node (lf 5973270537) (lf 1008908577555349562) (lf 5973270537) (lf 5973270537)) (node (lf 15503777959) (lf 122608700555332) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 6936777493816350752788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 846777889042399268) (lf 2483134469)) (node (lf 127555698213000) (lf 85769423388688) (lf 127555698213000) (lf 127555698213000)) (node (lf 53331750412365) (lf 945860934235734024) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980582645) (lf 7453151213295266594824) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 878301993096364056) (lf 6789203553321033809962) (lf 3154255887)) (node (lf 31339772796967) (lf 819738702581776408) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 1062972117538930708) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245805) (lf 909801897425715208) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48930482233353) (lf 136350381572142) (lf 1062947375842787378) (lf 48930482233353)) (node (lf 16980091037) (lf 1116978477548830748) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1099000916034355242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 1117004865827602467) (lf 9003056046445689634876) (lf 221199)) (node (lf 99740291233316286277107722) (lf 123152819290176) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 1044943972181205062) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 8560117993903508357140) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 1098981670956531748) (lf 2617434119)) (node (lf 1941693) (lf 1135009369000722448) (lf 1941693) (lf 1941693)) (node (lf 6510223377) (lf 76972189581324) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 1044909887320260616) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 107212585173016) (lf 7674728333653995716650) (lf 1204243)) (node (lf 9076653869361651826838) (lf 918817894384107544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569931) (lf 122608700391460) (lf 14698569931) (lf 14698569931)) (node (lf 1007735) (lf 6567707499954620760076) (lf 1007735) (lf 1007735))) (node (node (lf 720660063086346376) (lf 100066497790006) (lf 8707746009480191049784) (lf 720660063086346376)) (node (lf 614467) (lf 123151745286190) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1004406083345154104) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8707773006888699510796) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 1135020368882270286) (lf 8707809066472044118084) (lf 1564823)) (node (lf 44535388921869) (lf 1008918474234003532) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590605) (lf 1099000918181838922) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260747) (lf 882786896731209748) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10268778631) (lf 136350381572163) (lf 1062960569982205988) (lf 10268778631)) (node (lf 92487031319406406267060242) (lf 981902372551442448) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102158438020456222074355730) (lf 1098983321835044876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283625) (lf 7748434226463977652232) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946361877) (lf 918841536836894748) (lf 828760193877082162) (lf 1946361877)) (node (lf 16711622809) (lf 85766202310684) (lf 16711622809) (lf 16711622809)) (node (lf 1843357) (lf 127550328922148) (lf 1843357) (lf 1843357)) (node (lf 2056383) (lf 891789696731217932) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 1008913531397734458) (lf 9002947957855609290808) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 1135043453861691438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 882786895388770324) (lf 3326245) (lf 3326245))) (node (node (lf 10805813401) (lf 1117012567442522202) (lf 9003056051943247773766) (lf 10805813401)) (node (lf 15906480331) (lf 9298167939321234718810) (lf 15906480331) (lf 15906480331)) (node (lf 111225898279995991999184976) (lf 129755190755416) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3211609) (lf 8707800032884510294036) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1098971775351734308) (lf 1204363)) (node (lf 12282290311) (lf 927825091356721168) (lf 12282290311) (lf 12282290311)) (node (lf 131405666967751) (lf 828737104602660872) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 7674476113383164837896) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 123156241842192) (lf 828753596807315494) (lf 15944059559941)) (node (lf 4094107669) (lf 918817891967942680) (lf 4094107669) (lf 4094107669)) (node (lf 65426915254355) (lf 909808494965243924) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846250171) (lf 7453367386077380771848) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 112161125400622) (lf 9002902918560800620594) (lf 12282175639)) (node (lf 35738222026781) (lf 1134992876326354972) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450662432) (lf 1098983323579875366) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018081) (lf 828739303156154380) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805813389) (lf 138549404860480) (lf 7674755365147364638780) (lf 10805813389)) (node (lf 5436383241) (lf 9298167921729048674362) (lf 5436383241) (lf 5436383241)) (node (lf 16712016103) (lf 1062957271447494724) (lf 16712016103) (lf 16712016103)) (node (lf 3473719) (lf 7674647256766074994708) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 936849882931986468) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 112155286683664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965263) (lf 122604674023432) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 8707529810309797806088) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 918817891967852568) (lf 8560090984400371990570) (lf 3154239495)) (node (lf 65424633258023) (lf 9297996766251510611992) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 122606686879780) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 936823495189987336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 837769597188259894) (lf 9003074055346641010738) (lf 84628054252200188107210772)) (node (lf 516151) (lf 918834384642424878) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1004406082942500914) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 8560172032700990390284) (lf 3195149) (lf 3195149))) (node (node (lf 778255) (lf 1135019267223158860) (lf 8560181070686570725444) (lf 778255)) (node (lf 113813212455051) (lf 138546787516480) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 1098987173548294214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 7305757411287486660628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 945863679390810148) (lf 11208302727)) (node (lf 25841409253391) (lf 7516717072) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329751244) (lf 828739303625916428) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 9002758780282980319240) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 1135014318682636312) (lf 891806190613872682) (lf 5570453523)) (node (lf 3825655833) (lf 963853890657894424) (lf 3825655833) (lf 3825655833)) (node (lf 1843419) (lf 111063492804644) (lf 1843419) (lf 1843419)) (node (lf 974959) (lf 7305577262904345001996) (lf 974959) (lf 974959))) (node (node (lf 828750302635262088) (lf 1135007172595253302) (lf 891813887195267128) (lf 828750302635262088)) (node (lf 1663171) (lf 981896874993221678) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1004411580903374904) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 9002947933666353479692) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 1098986069003272260) (lf 8191210140627507527822)) (node (lf 59928820162629) (lf 9298276018015710412876) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 1044949469739343952) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359055) (lf 7453376399873705295892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 107212852920336) (lf 1098992666072973348) (lf 2885787659)) (node (lf 837769598262853778) (lf 123152819290128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16309182611) (lf 81370236092436) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315284712) (lf 6936804508817045258248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 981874339434151964) (lf 7231970451485188653106) (lf 10537312403)) (node (lf 67623924949035) (lf 85769423536156) (lf 67623924949035) (lf 67623924949035)) (node (lf 2072781) (lf 129757338239012) (lf 2072781) (lf 2072781)) (node (lf 1958111) (lf 76971719819276) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 1098979471933505592) (lf 15944730714125)) (node (lf 963883583311200390) (lf 100063074844726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 1098981670956818492) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1044916484390027284) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 123158389456992) (lf 1062960569982320714) (lf 1335331)) (node (lf 114912724033677) (lf 14965792804) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188991568) (lf 134148203995224) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3473755) (lf 1098959680724205588) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 846767993437601828) (lf 155659)) (node (lf 1368227) (lf 136350381572208) (lf 1062963868517204048) (lf 1368227)) (node (lf 13758931085) (lf 860268901815189512) (lf 13758931085) (lf 13758931085)) (node (lf 7986896979) (lf 1099005860212703327) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403029131) (lf 102265520603152) (lf 1062977062656868388) (lf 10403029131)) (node (lf 4094107699) (lf 1135043453861691408) (lf 4094107699) (lf 4094107699)) (node (lf 1728661) (lf 1004400583371014164) (lf 1728661) (lf 1728661)) (node (lf 1153058410180968632) (lf 828737104132898824) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 702645114753925252) (lf 107212853608476) (lf 9002857882564526833714) (lf 702645114753925252)) (node (lf 103916399648923) (lf 9297978754052024352796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 860288695038050342) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 9002758782482003574796) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962132) (lf 113260637044800) (lf 7453367414664683094076) (lf 10478020867438799962132)) (node (lf 5973270597) (lf 1008906379606097974) (lf 5973270597) (lf 5973270597)) (node (lf 16577798375) (lf 909834883244310596) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 7231889370199221420052) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 909824986230177828) (lf 7158066364012550996100)) (node (lf 1908903) (lf 1116976278524854288) (lf 1908903) (lf 1908903)) (node (lf 8781650092566125297862) (lf 1004410478170505224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131109) (lf 666607514057605128) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758472331) (lf 136352529055760) (lf 7674728331454972461094) (lf 13758472331)) (node (lf 4093943829) (lf 83570400280600) (lf 4093943829) (lf 4093943829)) (node (lf 135804116066455) (lf 105013293285396) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558125) (lf 9002893888271801679880) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 119857706909742) (lf 7748569357542543196210) (lf 14429642887)) (node (lf 4362575901) (lf 9298077833243826683932) (lf 4362575901) (lf 4362575901)) (node (lf 141302345375905) (lf 1004410480452206634) (lf 141302345375905) (lf 141302345375905)) (node (lf 3219847) (lf 7305757406889440149516) (lf 3219847) (lf 3219847))) (node (node (lf 12684861581) (lf 963882483530252364) (lf 8560226102284798001212) (lf 12684861581)) (node (lf 5973352457) (lf 1117004865827602496) (lf 5973352457) (lf 5973352457)) (node (lf 7315742763) (lf 936857586962661446) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 9002812830075578630164) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1098979471933243428) (lf 13221601413)) (node (lf 1053944578863022218) (lf 138546786975760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223437) (lf 1062924286098661384) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 828737101985251336) (lf 7986798679) (lf 7986798679))) (node (node (lf 113259295359110) (lf 963859940656201752) (lf 828755795830571050) (lf 113259295359110)) (node (lf 93696104730988573316399126) (lf 83570400428056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987498008) (lf 105015708942372) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139104664527037) (lf 1062924286098604040) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462613) (lf 918841538581725238) (lf 9002857885863061717048) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 1008908577555300398) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 105015306551346) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 891789697939456012) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 981897981551394894) (lf 8560199085085080240196) (lf 1564833)) (node (lf 8043708269824413548682) (lf 8043744298613848326220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722662989) (lf 945866978798223434) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162439) (lf 8560136008302017871892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 10939293742) (lf 909835981346619428) (lf 7305658333200028598407)) (node (lf 3959873587) (lf 981896874993221648) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 936825694683004940) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943320) (lf 9002776794681489833992) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 1098971775352111146) (lf 12013723795)) (node (lf 4362543129) (lf 1008889886931681304) (lf 4362543129) (lf 4362543129)) (node (lf 2072795) (lf 115461539381284) (lf 2072795) (lf 2072795)) (node (lf 2105591) (lf 8559955859918876213260) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 918841538850160698) (lf 8560199078488010473528) (lf 3959644179)) (node (lf 13758931077) (lf 1008926169741606958) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 122607895248952) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1098955282677694476) (lf 3490079) (lf 3490079))) (node (node (lf 6509830173) (lf 1135024764781297750) (lf 8707773038774536716358) (lf 6509830173)) (node (lf 114912724082885) (lf 9298140915524447191126) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 7674755343157132083220) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 828755793682972708) (lf 1204357)) (node (lf 1368103) (lf 1135043458626453624) (lf 9003074071839315427408) (lf 1368103)) (node (lf 1695823) (lf 74773166325768) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 112163272884240) (lf 9002776811174164250662) (lf 13624270987)) (node (lf 4094058533) (lf 7526974227183351070744) (lf 4094058533) (lf 4094058533)) (node (lf 2007237) (lf 1004406080929234964) (lf 2007237) (lf 2007237)) (node (lf 8255135803) (lf 7231970428395444469768) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 7748515314347014651954) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 837755300114546716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 882796792805621798) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 801717705391882252) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 119859854393408) (lf 8560172059089269456956) (lf 103914386186389)) (node (lf 7047094343) (lf 918836583665762362) (lf 7047094343) (lf 7047094343)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 765693306419363860) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1044932977064558628) (lf 2483101701)) (node (lf 1908921) (lf 85766202163216) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 909801897895477256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 6936642379230459625480) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 89620398587928) (lf 936839987864404006) (lf 1171471)) (node (lf 11363716799950966112292) (lf 7527091320773662916632) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1108007568553853078) (lf 1044916484390510612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619388) (lf 8560181037701221892104) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 31337759285257) (lf 123151745310766) (lf 945853784188928050) (lf 31337759285257)) (node (lf 12685107357) (lf 8265123215508996046876) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 1044940128319766570) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 8560136003903971360780) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1008918479804039244) (lf 1044938474623008828) (lf 270351)) (node (lf 99740291233317385855918146) (lf 1135024762163740736) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 108858027212870) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 7453313349478921994260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 103359999082532) (lf 2617319431)) (node (lf 15906349227) (lf 100063074762768) (lf 15906349227) (lf 15906349227)) (node (lf 53331750395921) (lf 860268902083624972) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130775) (lf 909801896485879816) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728588) (lf 1008895936929988632) (lf 8560136020396645777450) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 7896125281440327368728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 122608163455012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1056891) (lf 9003074032256896827400) (lf 1056891) (lf 1056891))) (node (node (lf 101715094446217) (lf 981891933365026870) (lf 7748515317645549535288) (lf 101715094446217)) (node (lf 1597507) (lf 112155286831150) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1098983324385181746) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 7748542315054057996300) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 113262784806990) (lf 8560226106682844512324) (lf 1564827)) (node (lf 1679437) (lf 981896876469731404) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1062960569982378058) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 7453367392674450538516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1140924421) (lf 113260637044803) (lf 945866977925742628) (lf 1140924421)) (node (lf 7718002739) (lf 1135019264605519888) (lf 7718002739) (lf 7718002739)) (node (lf 12470404365078690807826) (lf 1044940126306500620) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554793) (lf 7305712368694143107080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 918820090991108124) (lf 7305739413381651562546) (lf 1220629)) (node (lf 12416639129) (lf 1134990677303492632) (lf 12416639129) (lf 12416639129)) (node (lf 16980336797) (lf 6376063012) (lf 16980336797) (lf 16980336797)) (node (lf 2056439) (lf 828739301008506892) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 936849883469054008) (lf 12550643867)) (node (lf 5302181895) (lf 1135030259721961518) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 1098983324787834936) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 801722100888141844) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 119857707090010) (lf 1044943972181147718) (lf 4362346513)) (node (lf 13758980293) (lf 1117010363386036310) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877774) (lf 127556167467096) (lf 131407344877774) (lf 131407344877774)) (node (lf 3293523) (lf 9002920916466635718676) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 945849385739436068) (lf 1204359)) (node (lf 10846928735012479320070) (lf 837753097467133968) (lf 1099008059235991640) (lf 10846928735012479320070)) (node (lf 114912858300615) (lf 860285394489851912) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 7231754255613330292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 117660831105040) (lf 9002812839971183280166) (lf 7453250302387237781643)) (node (lf 7852154917) (lf 9150287705672744402968) (lf 7852154917) (lf 7852154917)) (node (lf 134154513055892) (lf 891817739512496148) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 8560136001704948105224) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 10939269166) (lf 7748524321546269409330) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 1008892084880932892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 105014501244966) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 7305739392490930634764) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 13087146048) (lf 7748524327043827548220) (lf 88521223348365)) (node (lf 7047012361) (lf 102262098100282) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 1044942878508122180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 7231925398996240449556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 882806686598234148) (lf 4630618117)) (node (lf 1400875) (lf 1134992876326060048) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 945830694914506760) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114405) (lf 7674512142180183867400) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 878304192119652376) (lf 6936777505910978658346) (lf 5301739535)) (node (lf 31339772698647) (lf 9150404799263056248856) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1098983322371915796) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599029) (lf 8560199052099731406856) (lf 16980599029) (lf 16980599029))) (node (node (lf 48932092846089) (lf 136352529055790) (lf 1098976173398622258) (lf 48932092846089)) (node (lf 138551150198940) (lf 1134992876326748188) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 1004403883919212594) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 1117004868713644108) (lf 7453376426261984362564) (lf 778267)) (node (lf 99740291233317385788735498) (lf 1117015860944044096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 8707691946493453205524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 891820483057057828) (lf 4765048839)) (node (lf 1941645) (lf 112155286831120) (lf 1941645) (lf 1941645)) (node (lf 7583965201) (lf 122604942032908) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 1062924286098178056) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1116982327987077144) (lf 882798991359115306) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9150503878454858579992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846119115) (lf 108864469516324) (lf 16846119115) (lf 16846119115)) (node (lf 1007727) (lf 6789068428839538032652) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278484) (lf 107214598438966) (lf 9002893914660080746552) (lf 828750302635278484)) (node (lf 680003) (lf 7516717102) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 882806686598291512) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9002920912068589207564) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 981902377450422358) (lf 9002956971651933814852) (lf 1826967)) (node (lf 59928551710789) (lf 9150593979034708475980) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484325) (lf 945870277333106768) (lf 16980484325) (lf 16980484325)) (node (lf 3293515) (lf 8560172037099036901396) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10268778629) (lf 89620398407696) (lf 114355115524132) (lf 10268778629)) (node (lf 102816619585683) (lf 1008923970718318608) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 1098955282677751820) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283577) (lf 801715506368626696) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 927831143905607708) (lf 8560118010396182773810) (lf 10182728842672787832836)) (node (lf 136351858475160) (lf 918820090991198236) (lf 136351858475160) (lf 136351858475160)) (node (lf 16980385997) (lf 127558314950692) (lf 16980385997) (lf 16980385997)) (node (lf 2023663) (lf 909804095509135372) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 102265521045562) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 127008023109831) (lf 918834384642506806) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 936852082962071612) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162407) (lf 891794094777729044) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 1135026963804553306) (lf 8707809069770579001418) (lf 15100813469)) (node (lf 13758980237) (lf 1117015860944175200) (lf 13758980237) (lf 13758980237)) (node (lf 13577312605488510992464) (lf 129749620613208) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3277145) (lf 9002947938064399990804) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 828760191729549348) (lf 1335435)) (node (lf 15503646887) (lf 963853888912556048) (lf 15503646887) (lf 15503646887)) (node (lf 114912858267791) (lf 1004403881100640264) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 630578720528236552) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 123158389325840) (lf 9002839861568947552294) (lf 42333143965709)) (node (lf 7852236857) (lf 927825091356901400) (lf 7852236857) (lf 7852236857)) (node (lf 48934106587159) (lf 1004413777510744084) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 7674728314962298044424) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 112163272884270) (lf 7674755359649806499890) (lf 14429659287)) (node (lf 68723839311931) (lf 8043699236229295472668) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 1098969576328912934) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304157634784) (lf 8560117989505461846028) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12684894365) (lf 138551552344128) (lf 7748542341442337062972) (lf 12684894365)) (node (lf 7047159877) (lf 963882476215304256) (lf 7047159877) (lf 7047159877)) (node (lf 16712016101) (lf 1062972120760156228) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 7748434233061047418900) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 945857082320945188) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 119852807602192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 1044940126038065160) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 9002677715489687502856) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 918823944382414872) (lf 9002812842170206535722) (lf 5301723143)) (node (lf 65424633159703) (lf 918817891968090136) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967257) (lf 105014769303588) (lf 8120967257) (lf 8120967257)) (node (lf 17249050869) (lf 8560226073697495678984) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252196339615170568) (lf 878304194132918326) (lf 7231970454783723536440) (lf 84628054252196339615170568)) (node (lf 516143) (lf 100063074762798) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8707745985290935238668) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 1135019264605519939) (lf 8707755023276515573828) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 1135043453861691456) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1098987168514957382) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 7453331363877431509012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 107758045659172) (lf 13355786375)) (node (lf 61026049810471) (lf 136347495432208) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329751244) (lf 1004403881369075724) (lf 123159329751244) (lf 123159329751244)) (node (lf 66528306077785) (lf 6789167505832317108232) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 89620667023388) (lf 9002902914162754109482) (lf 10134659219)) (node (lf 8120639543) (lf 9150548914451132366872) (lf 8120639543) (lf 8120639543)) (node (lf 15101288653) (lf 111057050353700) (lf 15101288653) (lf 15101288653)) (node (lf 974943) (lf 7453151215494289850380) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 8560181064089500958776) (lf 1269787)) (node (lf 1728707) (lf 1008918473160097838) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1004413779926663224) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 8707809035685718540300) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 117658683834454) (lf 8707908145663846449220) (lf 1318945)) (node (lf 44535388872717) (lf 8265123242996786741326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1062963868517261392) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 7674737328758622568468) (lf 3408207) (lf 3408207)))) (node (node (node (lf 5033271307) (lf 10939121680) (lf 1098993765584617508) (lf 5033271307)) (node (lf 1089973376620322978) (lf 1117015860944044048) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605361377491) (lf 122605478903828) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812360888) (lf 7231952413996934955016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657349) (lf 981891931620196380) (lf 7453331380370105925682) (lf 86321931657349)) (node (lf 67623924883483) (lf 1116978477548290076) (lf 67623924883483) (lf 67623924883483)) (node (lf 1679517) (lf 134153237332004) (lf 1679517) (lf 1679517)) (node (lf 1958079) (lf 1044912086343516172) (lf 1958079) (lf 1958079))) (node (node (lf 18143888187405) (lf 112155286831139) (lf 8707908139066776682552) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1116992771199598646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 1099000917242314812) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 1062930883167944724) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 1117015863829921888) (lf 8707908148962381332554) (lf 303139)) (node (lf 15906513101) (lf 107764958093380) (lf 15906513101) (lf 15906513101)) (node (lf 1990771) (lf 134155384815704) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 8707908119275567382548) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 91265370996772) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 136352529055856) (lf 1098992666073038928) (lf 1400995)) (node (lf 130305886822541) (lf 666607518017028104) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896947) (lf 1099005867393450088) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 10939269136) (lf 1099005860212703268) (lf 11476770955)) (node (lf 3825623077) (lf 702645107840745496) (lf 3825623077) (lf 3825623077)) (node (lf 16443400389) (lf 860288693830090772) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 8560117987306438590472) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116982328255512604) (lf 7305793456577180106802) (lf 1237015)) (node (lf 138001394393267) (lf 837755296893321244) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 6567806579146423091212) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478020867438799962124) (lf 117658683621440) (lf 7674728343549600366652) (lf 10478020867438799962124)) (node (lf 7047012421) (lf 9150593966940080570422) (lf 7047012421) (lf 7047012421)) (node (lf 15638257863) (lf 1004413780731969604) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7305676346494193844244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3408241) (lf 936846584397053988) (lf 1089541)) (node (lf 12416508041) (lf 1134990677302771728) (lf 12416508041) (lf 12416508041)) (node (lf 8191291231262545068174) (lf 891817738707189768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566565) (lf 6272559592575707807752) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537246853) (lf 138549404860432) (lf 882796792335859750) (lf 10537246853)) (node (lf 7852236837) (lf 1116976278525034520) (lf 7852236837) (lf 7852236837)) (node (lf 1108007568553951430) (lf 81370236518420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 7674737322161552801800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 119859854393390) (lf 936846584934170674) (lf 14429905047)) (node (lf 8389140541) (lf 8043744272225569259548) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564843680) (lf 105014769680426) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227907) (lf 7674692288364302270476) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 981896879892283468) (lf 8707800054874742849596) (lf 6936696433977169445004)) (node (lf 7047094281) (lf 1135019264605519936) (lf 7047094281) (lf 7047094281)) (node (lf 7181262891) (lf 936857580520210502) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 6936804515414115024916) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 882808885621522468) (lf 13221666949)) (node (lf 1548459) (lf 100059853537296) (lf 1548459) (lf 1548459)) (node (lf 7583965261) (lf 1098983321566609416) (lf 7583965261) (lf 7583965261)) (node (lf 7986667575) (lf 846751500763168776) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 963877532842246168) (lf 8560118005998136262698) (lf 44531361882121)) (node (lf 101717107957927) (lf 1116976278525181976) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 122607894986788) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 1098953083654438920) (lf 16980549821) (lf 16980549821))) (node (node (lf 101715094462601) (lf 963870386754863158) (lf 7305793459875714990136) (lf 101715094462601)) (node (lf 96718788228421268288241696) (lf 102262098051118) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 97862910935090) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8560181039900245147660) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 8707773037675025088580) (lf 1826977)) (node (lf 8634004080183119200394) (lf 8265105227498765598796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 111057050468426) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 8707709960891962720276) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 100066497421366) (lf 108857557303332) (lf 1122313)) (node (lf 3691405331) (lf 1008918473160097808) (lf 3691405331) (lf 3691405331)) (node (lf 63227757748243) (lf 945832893937762316) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 6789203534629336137736) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 9003056036550084984874) (lf 12013756563)) (node (lf 8120705081) (lf 9150593950447406153752) (lf 8120705081) (lf 8120705081)) (node (lf 1794205) (lf 115455096930340) (lf 1794205) (lf 1794205)) (node (lf 2105583) (lf 8707529812508821061644) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 8707773031077955321912) (lf 6107389979)) (node (lf 15369543813) (lf 119854284357678) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 1044940129259290680) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 8707908114877520871436) (lf 3522847) (lf 3522847))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 9002920943954426413126) (lf 2214797329)) (node (lf 14027432139) (lf 1008923971792142422) (lf 14027432139) (lf 14027432139)) (node (lf 7449731119) (lf 1062964968028889170) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 7748542319452104507412) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 846770192460890148) (lf 1335429)) (node (lf 30239724199943) (lf 702645106632753168) (lf 9003056058540317540434) (lf 30239724199943)) (node (lf 44535523139655) (lf 122604673597448) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 113260637044752) (lf 6789203551122010554406) (lf 11476885643)) (node (lf 4094058517) (lf 7895909108658213191704) (lf 4094058517) (lf 4094058517)) (node (lf 1613973) (lf 882810540257738772) (lf 1613973) (lf 1613973)) (node (lf 16980599027) (lf 7305757404690416893960) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 100066497314862) (lf 882803389405626418) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 9297996768450533867548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1004410480183771174) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 8560090967907697573900) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 123156241842240) (lf 8707746011679214305340) (lf 10537361557)) (node (lf 5436399625) (lf 963872580610555962) (lf 5436399625) (lf 5436399625)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 8560054943508725055508) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 1062947375842476068) (lf 4630585349)) (node (lf 1908873) (lf 918820090991050768) (lf 1908873) (lf 1908873)) (node (lf 1712209) (lf 1004413776705437704) (lf 1712209) (lf 1712209)) (node (lf 16980549875) (lf 7231790284410349322248) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 107212584632344) (lf 1098969576328855590) (lf 1140973579)) (node (lf 11363716799950966112276) (lf 7896026202248525037592) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798001593970114710) (lf 1044957719029415956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553852) (lf 8707754990291166740488) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 48929945329673) (lf 123158389325870) (lf 9002956961756329164850) (lf 48929945329673)) (node (lf 16980091067) (lf 1008892085954936860) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 1098983323848310826) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8707709956493916209164) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 112161125695564) (lf 1098981670956761148) (lf 778273)) (node (lf 99739700883462732043010058) (lf 1008926169741606976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 122608834773062) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 7674674278363839266836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 1044938474622779428) (lf 4764803079)) (node (lf 15906201741) (lf 1116992771199516688) (lf 15906201741) (lf 15906201741)) (node (lf 62127843418129) (lf 666609717040283660) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130743) (lf 936823494652755976) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512728584) (lf 1008913529116033048) (lf 8707709972986590625834) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 8043699234030272217112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 107764957872164) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056879) (lf 666609713080860684) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349897) (lf 1008906383028650038) (lf 882806687940509752) (lf 101715631349897)) (node (lf 565315) (lf 117653516058670) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1099000916571226162) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 909804096448970764) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 8707800059272789360708) (lf 1826971)) (node (lf 44535388921925) (lf 9150566957436944203852) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484331) (lf 1098989372571549770) (lf 16980484331) (lf 16980484331)) (node (lf 3162443) (lf 7674728321559367811092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1677860873) (lf 119857706909763) (lf 111056580591652) (lf 1677860873)) (node (lf 7717937171) (lf 1008919572671741968) (lf 7717937171) (lf 7717937171)) (node (lf 12470512451469747699730) (lf 1044912086343999500) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 7453286321284087955464) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677893651) (lf 918823944650850332) (lf 7674674294856513683506) (lf 1677893651)) (node (lf 16711622839) (lf 9298275989428408090648) (lf 16711622839) (lf 16711622839)) (node (lf 1843405) (lf 14965997604) (lf 1843405) (lf 1843405)) (node (lf 2056431) (lf 846753699786424332) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 981891933633462330) (lf 8560226100085774745656) (lf 12550627475)) (node (lf 56630151012359) (lf 136347495825454) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443613413) (lf 1099000916973879352) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 828743699055018004) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 119859854573658) (lf 1062958370959065158) (lf 6509830161)) (node (lf 130305886871749) (lf 1008926170815397978) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 127550328922200) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 936830092259754004) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 93464394285092) (lf 1335431)) (node (lf 10847144907794593103878) (lf 83567178874896) (lf 9003074085033454960744) (lf 10847144907794593103878)) (node (lf 131405666967755) (lf 1004400582565707784) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 7305541231908302716936) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 119857706909712) (lf 6936804525309719674918) (lf 1155085)) (node (lf 7852154901) (lf 819738698689396760) (lf 7852154901) (lf 7852154901)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 9002857859474782650376) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 4496818222) (lf 891810588660383794) (lf 10268893331)) (node (lf 1548349) (lf 85769423683612) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 91265841168422) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 7453313345080875483148) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 136350381572160) (lf 891816086218522684) (lf 103914654638229)) (node (lf 5973352517) (lf 1116994970222854202) (lf 5973352517) (lf 5973352517)) (node (lf 1908841) (lf 1044942872669577284) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 7305712375291212873748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 891813885987192868) (lf 2483200005)) (node (lf 32438747488267) (lf 102258474074128) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523155985) (lf 105012487979016) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980549861) (lf 666607517547266056) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239499) (lf 89620398735384) (lf 7231925411090868355114) (lf 3154239499)) (node (lf 65424767508519) (lf 837753097870065688) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 1099000914557960212) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 8707773004689676255240) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84626873552489231146975240) (lf 138549404860462) (lf 8707908135768241799218) (lf 84626873552489231146975240)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 860290894866645042) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 7748515293456293724172) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 1117004870861127756) (lf 7674737355146901635140) (lf 188431)) (node (lf 120410416455883) (lf 1135030259721961536) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 1062958370959122502) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 909834881834975268) (lf 9597689991)) (node (lf 15906349197) (lf 113254932676624) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192721) (lf 860285394758287372) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 1098953083654012936) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1116999920173121560) (lf 8560172049193664806954) (lf 5570207763)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 108858027065380) (lf 14698504347) (lf 14698504347)) (node (lf 1007711) (lf 6936642381429482881036) (lf 1007711) (lf 1007711))) (node (node (lf 828746454143238280) (lf 1116992774085738550) (lf 7453376419664914595896) (lf 828746454143238280)) (node (lf 1614019) (lf 136347495432238) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 882806688410271800) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 936825694213242892) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1044942872669519940) (lf 1564815)) (node (lf 42336231399437) (lf 1117004865827897420) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 114355585351760) (lf 15906676941) (lf 15906676941)) (node (lf 3342667) (lf 8707745989688981749780) (lf 3342667) (lf 3342667)))) (node (node (node (lf 83572078723204) (lf 107212584452112) (lf 1044949469739221028) (lf 83572078723204)) (node (lf 133603213631667) (lf 1008926169741606928) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 1099000914021089292) (lf 16309215443) (lf 16309215443)) (node (lf 136905641238713) (lf 8560090965708674318344) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86321931657363) (lf 927848736091652124) (lf 8707691962986127622194) (lf 86321931657363)) (node (lf 1531963) (lf 981870486713909276) (lf 1531963) (lf 1531963)) (node (lf 15101173917) (lf 129755190755364) (lf 15101173917) (lf 15101173917)) (node (lf 2023647) (lf 936825693676011532) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 1044936275599753272) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 927841584031465526) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 105015977639996) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 936830091722522644) (lf 3211559) (lf 3211559))) (node (node (lf 15100813465) (lf 1135026965952036954) (lf 9002956974950468698186) (lf 15100813465)) (node (lf 14027432133) (lf 1135030259722092640) (lf 14027432133) (lf 14027432133)) (node (lf 13577380161132323242064) (lf 129757338239064) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359067) (lf 1044916484390453268) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 846774590507466788) (lf 1597579)) (node (lf 1035927981061849222) (lf 981868287690473488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967695) (lf 860290892048072712) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131123) (lf 8559919828922833928200) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887797105876965343236) (lf 10939662352) (lf 7674692302657953431590) (lf 9887797105876965343236)) (node (lf 3825508373) (lf 963853888912736280) (lf 3825508373) (lf 3825508373)) (node (lf 48934106488855) (lf 936830092729516052) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 882780299661443080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 113262784528430) (lf 7748542335944778924082) (lf 12282159251)) (node (lf 4094124061) (lf 8265060165114212745244) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471083827036192) (lf 1099000915765919782) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 927853684363739212) (lf 8560199080687033729084) (lf 103914386137229)) (node (lf 5973254153) (lf 981896874993221696) (lf 5973254153) (lf 5973254153)) (node (lf 136355080093924) (lf 1098986074036666436) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359035) (lf 801722103438393364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 101160975794212) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 123151745138704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 1044909887320743944) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 747672307484622856) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 918817891968114712) (lf 6936804527508742930474) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 927825091357048856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 122606955348004) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719037) (lf 8707800026287440527368) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84628054252200188107210760) (lf 100066497396790) (lf 7674692312553558081592) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 1116992771199516718) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 9002893890470824935436) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 1135019269370642508) (lf 9002902928456405270596) (lf 1319067)) (node (lf 120410416439435) (lf 7896134317226884448332) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 1099000917913403462) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 7674692292762348781588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1044942872669356068) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 138546787123216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027440332) (lf 882782499154460684) (lf 14027440332) (lf 14027440332)) (node (lf 66528306077753) (lf 7231889363602151653384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 107212853067804) (lf 9002947950159027896362) (lf 10403094675)) (node (lf 35737953558553) (lf 9298122867041077215256) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386011) (lf 122609103093796) (lf 16980386011) (lf 16980386011)) (node (lf 909407) (lf 7674512144379207122956) (lf 909407) (lf 909407))) (node (node (lf 1946378259) (lf 102265520652346) (lf 8707755016679445807160) (lf 1946378259)) (node (lf 1613893) (lf 112157702848558) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 945857083193573432) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 9002956940865608237068) (lf 3359007) (lf 3359007))) (node (node (lf 2214830105) (lf 117660831318102) (lf 9003056050843736145988) (lf 2214830105)) (node (lf 59928820162573) (lf 1008919573745631310) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211051) (lf 1098992666073096272) (lf 7584211051) (lf 7584211051)) (node (lf 3457359) (lf 891794095985967124) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885902347) (lf 13086605328) (lf 127550328864804) (lf 2885902347)) (node (lf 1089971177395601554) (lf 1135030259721961488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 860278798225293332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 7305739390291907379208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537345173) (lf 1008895937198424092) (lf 7674692309255023198258) (lf 10537345173)) (node (lf 94905178124558541550665754) (lf 1134992876326207516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072733) (lf 134148203995172) (lf 2072733) (lf 2072733)) (node (lf 9445859000902036996286) (lf 1062926485121433612) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 112161125400640) (lf 9003056044246666379320) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 1135007169977516086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 891820491177246788) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 1098959680723779604) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 1117015865977405536) (lf 9003056054142271029322) (lf 319523)) (node (lf 14027432077) (lf 12818571352) (lf 14027432077) (lf 14027432077)) (node (lf 7986913395) (lf 1062977068226936936) (lf 7986913395) (lf 7986913395)) (node (lf 3539291) (lf 9003056024455457079316) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p31108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c18952d98e06188c35652d7840201ec11e52d5a5aa475c1ca91b8a5ab0e841c491eca5a701ec1ec9246a5a31bb43718682a59f1c1435652cd823a12aa965c33f0c1e184c18a524786a6169c92392c2a59300d41b052c7837e07240a952c5867e183c309830ea5870804040823c86c3157c1b0477f87c2157c2d2834f040201ec01a877e8f8320043e04783837e07240ac474b90021d2a3a6c7ab0e991a7e29f85410d3d1de629b85390d3d1d1622b81ef0e22141c2f2833d01660bdc401880910ae20b43af878910aa1d1441592c104c2033406785f70bf208d42bd804d00f600a42d28555047a1e143c1880110721cbc40a8779000e14cc10c81110c8606f4370815d0d0e0c4a960c5e5067a02cc12f52bf8e0a1a242e386af0bee21244258826a57b1c241a352bb8a0e1c4422b851ca57301ec93852b7a4921da295ac68f0e2e1bfa33cc3590a2a144c1c046718ce219e437f52b3810208ea0adc15b0aca15848f0415ba0c21574831415782ae07040ad52b181d211fa160c33b05814a4e19b929284f30094917827905a14abe8e583e11ead4ab604483c4a5571eb4954c8570f11060e283851d03064a9e40292a590961d52348c11d02b11a3e348868f0aa14a8e2d885eca54306cc066529f82c6134294ec5e50bf14a6e04483c8a5333a7475f83e11c354a5e28381f12526147494ac7b510172034405529383e20d2a948c68d02ce0bfa941c04706d149de30d80e904fd1cde29992830b95082e42287368097012c8bb85690ada15ac81f9179229e45ec93b820aa4b300f4055468587ae1882105c20b1e35012e81f804b091e49647d8404b80964a2474246818d0a1b94340528f8e421db2946c0432517068405552898742453a938c02907be031c04f420b854e49c2025c20b22f2012c310c2551e35012e02583cd041645e42b8914f07ae0f748b1916d070e117c20a915a8097082c8bc804b0ae218848a752578a7614d41be420b8b7a082c2cb92570ae94a1e2999283903a210c408404b841645ec0259283207d4a16247914ea50714f429d82ab052a3ec4879803f01c20092940c34f06c149e62d285c88c0707cc0aa404b809640fc0198f1b0c0649c61289140903f0a9c8bd4603841645ec153903e8097012c02d860321351dd63de87219072207a301c1ff0aa649c2025d03f002a012c02e915b070e453c2b891790ed21c84408877500b6426c0ff857906a2082c8bd85530a7a14e410c82b124f243142d286030a6549fe1c3914ea4f3082c8bd82a7048e4502301c60304fe43ca105d03f0ae6453c01d81fd0ade45e42a9927904151cc63e0873124fb1dc491152798ee21cc43e0903f0ae6453c01d834f0aa649e48b183d506c149e681f8573229e00ec1a7856b22ee154c29d853506c20f6c1c383a122da456c742841500ba0df293bd03f0b7a00cc8bd81fd0aa614f429c834f06be0f842ba9277055643cc7d882a701c20a048a082f70606431403d85a50eff08f43bf87210f760d8293bc56b24e740fc3e7c29522f51ca632c812705a11886310916324ee1f0439887710aa649ca310d27d069e154c29a8079003e004c93c87bb0f7a1c8439487cf1022207c93f91770ad215ac81f917922f607f42d185cb07621884206853306fa0dac8ad527fa4fa49e43dd87210f9e0d3c29a8079003e004c0058d631aca0e1c1d0915b1d0a0df41bf840d01820ec42d385a3218a45e4047856f207e45ec03b811d03b60aac0a48fb0a4fb358c6b28035007200bc78d8fb11d0a499e0429266a4f70e648bb5279869e154c1b05277869e154c0448f1b006a0d8293ac7cf10861eea939c0891e3600d404990c5040249c6105903ea4df0e641cd917724db08bc7425257a07e495c2478fb0a4af15cc92b526b881a117a934c0350402159c10552678026002c041926580ee498e0a4814303b549862b1803906c1497e30c869d0501497632c81270955496e0f281bd0a361d7c42b8802a4b3123492bc2ab22f5495633686730dfd494e022836890770cec086863f058619ac3ca88571075149e2878526a4a30d5c1fc836881bb037c06e81daa4530d5c20a83690a6e0f1a3bec209245110a628a84288e6b1cd43be47cb90021f2a927c6e10bf22154926c8571049492e42187ce8f8b1c843e2524990861dfa3f5c11d03b51cb639687ea8f8f15b491f47258e4a1f1a3c8c7d110721fa23bbc777108a1e42923c3b10faa1e12922c5cb0f9e210c40e52438e0a17e2920c8450eed48fe1ab83fb06d148f6128904e8fab1cc43ea523b8eee21143c0523990861dd291bc8390f0548d64049233905a1d12918c121024a0092917c123023e0092916c119022e0092915c0b3019d0d2619b834896fb038413f4ab5956a2df417482dd15552df655a8b7d05b62b1a55ac2e705b20b9455a522981c2184c13f4bc995aa2f5425a8bc8a2cf48a48b383e1229148a61ec83d722a5489e1c383a1073a3aaa912c3a32319488e0fe820aa443488c9129220a43f487c91382850532409a913d0ff050e412a912d22520a60a1c8825223a4460a7414282992061489614582a1203d48869109223a4460a44153901ca447411414690f8a44340cc87482952289487e877903b051a44fa90ec2ed0236055a90dd21b243a00a40168ecea43b486c71280331c1d486e0158031006e384290cc1f1068d) (ReplayFast.packedGroup 6 0x5029c8c0cd2466202495d538f8b961cfc410538d87561f6c208538b8ca21bfa9c4c3ab270f179c20853858c2a1bfa9c1c5e704bd4e063da880b0a3d1f563ea8764a6ff017403b537d8d360c4a9bdc0b30bca217a99dc32926754de605980cca6ef1c1c28e536386524d8a3f5c5130fd54dd6384937386921abc07ec8350f5d03de07e80f700494dc603780cea6df03fc0ab532183e24c8298ad3150bed4db60f7806f097e147c97e813ea57b1c4495e92baa69b1c4c9a6536b83664d429b4c68d075613429b3d22f05a54d9605f8412a6c7078c9ad53618d3a13629afc15f03094d76323811509454d6e22b9320a6b3046c1685357816a104c1ca85f8a6ab02cc9a85353808602aa9a8c349264e03329a7c5e5269b4cb498b85f6a66b171c38281630d120eac357933509a14d2e9528760a6931abc9a3c75d10a54d160c3875901994d0e0b384d0a683070c0e88152a67f046c169533da57a1472950d2a1030d4cee3848348a673178c20853378b260dfa99ac7ab10a14cce94785caa64707949915331877602522fdc6f5095917d62fd86cf0be94cbe0f2851ca65b078c995c71306914ca635786d50bed4c9e3a387b4a64b1c541a45323a5764a9c0c353218e2a0d2498fd2950a394c7691980cea63720ac2fc5319830e4a9c28e53178f6e20c298ad30d0a3d4c4e3a887b4a6230f64068530f8a3a4c36405882ea6171d2406753098bce0982983c0cf0e9217e23acd2330eb14c1639687bea6071a2426752c983a2056295ec6af256720d4402529fa5764a5e91a80ce8ecf16443b3525b804a03e40aa524780ae01640ed52298e5e1d9290cc1bd1035217e06685f70e931d24418485d8d12203242dc1270cb2497423b82d501d20a0242cc82b0bed215e074861b05011ac641a86b090971ab42ae86ae8e8b0cfc3a24279868209e2424c50724b5181e0ff8606830707940c1483b85c620ea422c337252d210e1f092c8907f02049234735867a1cd241cc33725790d861a78360905b169c959480d8a124a7a400c3e524510d2e19b834a84bf0cf412f423d840208f211fc201047d08ee100823a876b0d4c1da47fd83da48aa28ec5070a390b0e19d82c2843307fc10c421783fe085a10ac1ff0429098619e826087630d4c1d842c586760b1215fc33b057d09ce10182728f730cdc90c4347866e0d1a1a2c33706890d0e19b834288df0d54237437386a20dca235c35508d511ce1aa847288db0d5423644cd8a121332268c50909a1104628684108ebf1ee43af47b78f721eda3d4c7b90f511e3e3dc878e8e931ee43a441bd901a06f23adc80d0eb51f8640687e08f5720343fe4747901a1d1a3a8c80d0ea1001e3d580068ee71eac3b9473f8f561cfa397c8010e5d1cf6400873c8fdb20043f6482b905a20aa3efc82d0fbd1e2e416878a8f2720fc3c947f1907e1fc241ac84b10911fe642587f88fb3212c3ec47a190961e8240bc857102d1cce42b87328fef215c3fb47db90ae1f6a3cfc8570f3d1e5642b87949047208c41a47f590461fd23e8c8390fa11fce42287f29023210c408471f90861c7a3f2c8430fc91b8642f86e090ab2164370481b90ba1b8240cc85b0dc1205e42a86e08a67205c2994815902a14ca409c8130a65204640885328ecf206c2994765903214ca0dec76503791d8e3b181bc8ebf1d9c0de47338ebe06f2003c733000d1cbe39780068e571cac00347278e4e001a391c723000d1c7e38f80068eab0794283851d100a212c3aa8161030a212434586ad1006215c3cf829705ff0ce417f430186720c02267c509099d128e28584a28827143420943af86a60eba1d9c35307650eb61a983ac88e30d54238451b8a0e146a28cc5070a314bc60f892f0a5d70cfc97552cd8a264b3296ec33f25b94aee0f792baa5271c5494952c38b4e4b0a956c35b25594ac630d92b0a5370d6c94d5261869e498292bc05d24ad497e104925ea5230ce4948528386ae4a0a929c35724a548fe022923e885b1454216436986ae0da21e5c35b07950f161ad83c487870d6c1e14b7d84122df2213c515084d109628a84248857145421542cf86820b3a169c34105a50b561a082d4862b0cfc18a430f867e0c3a186c33f0619087e102821e84f7082413d427f841209fa23fc35d08fd0dfe1ac837e895f144c25744ad8a2612b2255c51309550b361a082cc85a30d04168428384120a0a13ec20904f90a061048280848b081c122438186b20e021bec35906f90de61ac837886f70d641bd43c786b60f1a1e4c35b0791129e28984a68953144c25444d98a22136297ac35925e94bce17892f2a4bb144c92e5277841249da394c3410e511f1e02287c6a603212c42486aca5ff15ac31c52fd900e1d3e41f874ea5f703fc0a947618ec206f297cc5410c711e6641f8798a5ef05b40d352f580c6164c1c052f38682193c08d82d0a5e3141c38a851aa5df078c18d816103094bb60f2880f030a1d763dc875ca5c307c497052eb8d260c3a28fc5070a3d4ba61a0811b05994b9e403883d907e20f27aac3d507c23d52972c35d06ae1252971c16b0146069a970c5070e2a146c94a834886230cfc1884787837e07240a845918f561e1a2c6c5910b1a1bfa96fc1f302a14b763498310a49b17e43c4d24d0f111cd605982608c0f15fc30382bb0a66086439a881a86270cfc18952db867e)) (q (ReplayFast.packedGroup 6 0x350c6e44cd5a88633c4a298ccf182250e466a8add071a0fdc6704d7f872a35faa2ac7850e7a32e2a29d44319e24fae9f58c10a89b510ca268c1095bb30441128adc8ecf169c3b392c2a8a3492411e544fa89e156c2ac8ccea89f36542b38cf09bdb14fc2ed4add98222b746f6544d871250e41d08db0a897151c31c544984fa09ec2a08015043d511e19f83411b3e340c69e53eba8720e1c1d093ea9bdb50e46f68d951b62088c1c48c3ca88b01ec04f4ded9bda5114610c22318415116a1c838727d7088c6134deda8720e541d08d7e9b7714fc10f4dab8ee6488a6a1c33f186f16e4049824495bb3044a1c8add0ada15cc1a08535043e016c19f8539002a0a0c6a18c371bda0e546d54d43988e302c60ac295182930dea1c8c37184e0e4461e4c37a8720e4c61b4c958b4a204261bccd51a860a546dd4add982250e40e986f9192a30dc256944325060da40208c2715ba30125e4cbc9178e4fac5665443844a304261bcc95186e3042a20c5a7076130de1118c36992b3044a1c833f06824a0c1b48009001a087c2a0828328820e4c64a8cd50526350aa20cceb194a0a4c6a24bc9892e2f2425984bb15a150fe29f83c6986700241b448458e2a211256ecadd0262088460c4add987a30dc0e281d302a61bac37c848d0902311c33d8c330cba126456e543d8a1a02fc0de543b84161dac9115439868250de2c98063043d50d62d6929aa86715b4941543180ee50be00980aaa85b1da43b8876d24961cf439083b1013e110c2e4542ba73e0612a14c07d0ee21cf4050542780ba0dfaa12c0810b4e0ecaa0dc33f068203a430d8282a83316b42ed4d1b8ada345602083689a1715b49294d0987fe02aa682c6a10bb5340e309827c997301ec0504c7f8b4a4b5a608ccb92836340c149828d052a31fc6848d1b1822068c19f94189823506c681829318fe0a1c682834105ea05346088d15284a0e7c6855425a836340c1498c7f052a124c68d54238b0e0dfaa10c60b01b611baa0fc6eb0df21a0aa0ec6eb0df219faa0dc33f068209f49e3861318fe0aac68d54198c660cd2a0bc5e50bed5056193883886730ce43458816a8270c7408a864704ca0b6416088390f2a1eb2a08c71326a307b49a853858c324e12a07c68b0d5d50267d79173055640ea5c8c57324a5199631e84b70cc913462f284550bf1077630e81dd160e50245cb84d117262e445284b998dce149a5c8cb9509e22e6426d8b910d121c0c2778b8d089e171c354884f105617dc2f28b4089a3077458384d1171a13ec98844d189a22942a06c5af0bb5502e0e484d8a70f02fc9c34b8f823a054a268c3cd03ba2c1ca048b970e1a0794241861d013a113428e8807107a2e54a0584e51722058c2688183156e0a6c5c784bd0cd1502e58381e50e1a1474404882b100a20d45cc85c70d521b542cc85f2a81318cc988c32b17312e3e31d863d259a2e3a268c517160e131c0b185030c662e5c079870d0305077630e84f309fe139c27e8b9317322e445c687070d1213440ee931089a313fc5cc84e717221a242798b930e0e13f45c6861d09a22adc0f5931194a211349bb8805106a1aa42e38b9489a313fc5cc84e7172213f45c68491062e1874a05940d00ce1a24383940926ee200c40288090fee20d491986a914a2134404b80c901662d02268c067034e057498884d0a81b1134528540b89220c5c4af8961258e054c0d392e3014e48b2a04c1ef14a1501e40587ab0a3a06a426852b38d121c1c0f2937706564acaa02c7170c6619faa01c71b0cfd4e4e0f5806f08a64e4a993d327069550060b0868b05fd4ffe38d852727fb13bc22f53fb8e2a4fe60f784530a3d4fde3cc87a2a6931e8442a4be986464d22161c2e3021a18fc1614ad997d22b9c25b8ad897d312e42618be8a7e312fc9f853f5824e12ba9f9c68926794fc625e93ef89622b729f6c63d0cd14fae2608bc8a3f747ec7b183d723b14fa60f483270e120b941a353738e121a249b953e7867e05b40ed53e582da0c4a9cbc06f272d3e0e1498f82a663030499853c1822a4f029f1d3c724414c960f89324a7c31a349a14bd597aa29f4540844b14d54b760b692dc97ab2f54226845717ad2f565fa844f17a9293e16c8a4ea7bf07b4960871325521eb41a548598b8e1c140f2844b26ee216499e53dd83c21c1404e939aa54307843a3875b25414f6e04e81e1089a4ddc91a80cca7b303e40808024a7af11d425553d58ade18e29e9c04d04314f4607981df03094f3e34486ae8ea304fc3a8879ca7674ecc0c253cd807e01da9e5c26525214f2613282fea78f038413d53c58f3e4a429e1c12709594ace95986aca67b1c1c99e53c18c8e0b029b6c45326d94efe401851ca4b7496c0ac8157020248b292dc07300ea48b492d53bd802a04123f1c75f0fc54eee08a864724314ee603380cea76f072c2144759819e1d640c253b5a68e061a9d9c75b0f4d4d260b0868b2692061a42cc8090daa21629afc23d009a1cbc3c240f181e24d7a9b6c2db26d94ec618980bf046a4e0a9d7c74f0f620d2a9d6c58f06fd4eae3d581630d1206f424e84cea753046c0aa539984824e629d3c7f1100d4e963fc8804a7470d249d0c187273f1d6c3da539d907e13429cdc5c726f54e6613a802482d305a40b58024a72f043409f47dd8ff21f729cac1f301fe05529c9c51f25fa) (ReplayFast.packedGroup 6 0x14c415382531c590db6153944f1c5908fe2988041008e009c00685a10a8e08fc06d80d71c5238941b6876924920a9c1408e2d05ee0c0c96b8e2686db1594911423f8a6217f43008041008e009c004823f1c4a38cc0fe856500fa396c29f85a106aa1f94408871f08de125c1b8945c847f14c414b82ab0082205491b85fd0a7e1684300836506ce009c006800906aa39547268e430b5e01f472094630fde1f9c3f487ed0e9a164400387f30fa20aa47238e511d720db43b2823f0546391211fc5470b420a0413f82f7058e08fc1098e3e86db394436485a90b56302c607853f0aae394c1b684c728d604c472286710b3d51ae07a862502f2131428b850286db14fc2d083b5081a0df41b68e4aa8c70104004846f1d72394291bc1fd040239542d78e40902b20541548547008200341558e411c86391c1818280902b01ec10080270aba151c2d086010082003400482ab1c862054a3545fd8082011c013800d001217f275cc49709323ae240ac53f0b420d543c292370fda1cbc40a846f092e0dc475c45fd8bfa516ea2d8295052e3892a2dce290556390a2fec5b90b5a151c29f860106aa0a0413f82f70bfa389472a8e4101ae0a8c100807b18fe39143c282c70fda1cbc71f846f00aa125c75cc37f1c9517f62dc85ad0556159471d92b71c4d14c602080271cae14c476685610bfa396e3b492228bfb01040238e3d01ae395c2988ecd054a3a5ca2d8eb906ca003400592490fca0a4c73c8e5b0792131c23885fd28c5396e2a385b90502399417b8c7e8a630104a2d8eb91cae011c71e80d706ca003400585ad0792131c72d92490fca11c465e85310bfa39e41528e97049a3994a35d2d705ee0a0272dc36500160104a2d8eb90b5a0f242638e5703fa011c71e80d706ce009c00683550ed20a4c152829f1cf23a5c745824d28b2488c7328ecb0a5614b403d84710fde164400392d71cb60bdc13d82ef0b3d1826304860b05fd51a62ed853f0b5616a43388d7ea8b701040238e3d1cae51a476682a528b551a60208e5706ca009c2b0946707b21da4a16924b28a63b02a33c5612445396e2c485871cb60154758527d8e7a49f2a16c07d0b4650b2a31c28105ee0c0ca3154658b0e0df2a31cc7f1cc951861be8e4aa8bf0c0c14b8e42a8bb0dfc7185287a50e1722a2dc2531d2d51662ad92228b930f7c2f885c8a8a749aca1ac07d0b4650d2a27c28105ee0c0c63f8e26a89b0bdc1818c7f1c81511e1ca91eea88715ec9e94723a4821c8aa1cc293054a39e474b828105ee0c0c95b8e64a86b0f641d852b78b4a488c95b92d6a7eb19649fa54318a6e14d420a837d2837004c1e3524580fa168c1ec92450761336e019802d1c29322e12081710619320e2b3803b24451dae920876a98af068c66d4c4d84ae09146268c57051a0a4c6454c5799060a9469b4c4d84ae09141288c57052631326ffc8410cd133f60f193a2997b036c65e4ce5867e069466dc6c7066932f6305847098630f542d185ca90831edc4204257848a333c12b8cc5045a33c411583a11815309e387834a84af3304628828504ad09166138c31048a314241bc41508bd095e1288cc8848b506c19f834104f64f1c13e80d3003615042fe85470a72184c1228cbd1bfe095c0d2833484af33f46728ccf18f21a8412b8cf70b4a20dc3e08cdb079a498241bc34f080e07fc41b87650c5215ec32d859f19e1336e3f687c108e2498426383d52536336a6ffccfd18f20aa46644dd9a472085a618cc271862158c6674c31984e0cfc1a08d0319f9309e1318c270ace1594a234c27984e34b46188dd91bfe0aac6a18e02a7d700ec39892809bff08b41558dfea4e3150429c859e9c1300f4a184dff867e0d0414f827d0c2635b26f4d2810eea17226ecccab045e30141cf8ca49b9f1dc46d8c7c125013696285846e9aff15a42cf4d43867e0d046814d2f8b4a172c19192c29a5b0cfc1a093c699ab0ffc231485f8b8e217a618c33f06824f1c6138c31073a3292639c00d002a01da636c00d003602aa618cc270076101c2bd941b067e0d04155827b04fa034c00d85fd0a8e184c1228c731a5e37a4911834f080e07fc3b487710fca20443e084710b4a169c94084c71c12373c1e69434984f098c19f834118434f1ca2382ab191d304694785c895bb1724207cdab1041101e2038c110446103c56e838d072a30c256ec4071822088c2079439184e0e9c6d2440f881e0fdc56e440f9822103c6108407182250e46bf440fa7d6101e608822328862b7461e8c6d081e37fc203945a881f510c61e945b2886514c6368d43182250e46d88c3d19aa00b456e83cd07f60fc46ec8dc9081e5134696808124e20ec2a26c24918d949c666a8d959b561f5a6a1ccd528862b74a278561080e37fa636d443187a350c6ff8d952886350c6ff8c3d15ba31b41258d2d0b4e37241f7945a9b2b510c60894391b622b74a2783f9071e3762636d4431a8637fc6368cd5187a00b49119443182250e46d88add079a1da4925944d1b2a0fe41f78dd91b92103c03e83b09a87510c6368c3d15ba350c6e4807d28b21dc439e92711bb20fdca2dd44d1b29516666a94578ac2493601692229a87510ca298cd518da158461e802d15ba0f346a18d2d244601ec3b487710eda492439e87210476027c93885c90b961794382924d0e69514e2d285a31a5a))) (q (q (ReplayFast.packedGroup 6 0x446a943d28722720aac7d05287852a0a4c7ff4df7a87601c2463d385050104ee0f4813a918b231446385509bc7078c0f681e9141d374e4f084b513f9370e13282ae9b73178c05a87b50f661d1c3f0882b26ae033a6d5c5e90aa1367637784289b1f02cc22b9390882702d422185e30825362e1f38d878122135c1e44d338e2e19ea695c5e31a0934960b18d109a3307940c24d1183ca061a687c80f0f6e4a4a683cdd326d634ca609c48d18251b6626786d90e65304e64e8c1299f7184c31c4ce984a635aa66fc6c70c711f2e3e587709827304c68c4c2f8a2614546174cbd805a5162609cc131b6a32f2659c5790af63464659857b0af2304e1d48c12996732cc2bc857b1b6a089c6884cb38af615e42cb8cb3194634641ce848f1a1d32ce0ea81c701da05542bc857b1a3232cc09886f70b2e1ba434186630a1e2b9c28993ee997f0f3422e4cbd84463442609c5130a2a30ac97a8c129967144c28a8d5b25ea341a204c4090d92140a651cc41289a32a264ec391070e364a64ac5a310212f8e1008555192919e617285af82764c4c1a3446988d216bc33c8ca90cf25134620467998822f8c2aa846926d6144428a848f090a32746518cb31a4a343c6c782010b4a0d549438d8b07ce0f141e180130a7e19e41c88d82996731045f18469091e0e7464e4ca3993a0e746514c9d890a32746f18601092237f2651c4851b1e18042488da2993b364c9b58d2b069e155410085a510861eec408857b0af234625f1cc4117c611a25fdc01b02092f8e98d8db9072237da207c5a50066156c20785c88f87156c6d5475981c20412398c1e10eb111a62348c410e622f8c64e848f0f86334c1ce8cee8f871f0c2d18bfb1882155424281fd24460d4c3b487710f824e0c6c78da31a1e18044084c9d892211a2619cdb519b12f8e66f8491188230cc2478be2986708ac6e982a11ab92fee0198035091e334a3e1c7c3006633ea3e1cc4117f61f0c3b9945919f52fee620848f1b3a156464e473188d2123c620873118662fec2ac8cd2986700d46694bfb88d21cc42478cd317f60f5c66f4bfb88d21cc465187c3091e30cc3dd8cd30fca1cfc248834f090a14146618d0119d22fec66f820301b6182c65e807d0996001c23780a1013e02c408981e10e661d4c148818499471cc42478c9d19a51cc624880331882156c2478ca31b461cc464e4ca398660a9c14a82531a7530ce2478c41266e12441258c3303fa156c0198ca30ed21dc43e08c9d1b0e368c6c78d0f1a4a0d4c30085a71021328e0199458993b143c28a938325020f341ee845d1b8530ce289851519a634046748cdf197e0d3c2ac80350c024e0c10085a70f7620442bd8579185f32ec97a8cd897c7361c1d08c2e95c707c438a834b252a4bc2234c46918820e446544469993a310464c8ae328ba324c2348cb30ae2100c289851518660dea234c5150a264bd46408db5181201340148481194607fc03e8353289e15542d184690ed2488c63e44698e3e11a44084ae3993231040ea86e90a1e144c0e386f70a2232a4a2e8c931b6a054c2468cb70cf619745f88be3096a2b8aa2ecc41073a32a2a27c5130a2a15ec2bc8c8125ea3262a26c3a9072230246da8c98a7474e8c32f865d1ac94e8e6fe86631add1f8e3f18410a5cf1f842084d0f8a2614542bd85791a1e4bd46c14d198a26145468c92f51b5d347e28985151a3e4bd46df4df18c2636660708280995f00f403b472b8d86140a335c72d0e550ece973866a80030f542d187e90e5a1f443df83b300020d82620ccaf1b3231046f84db58a2614542bb4c4198820e146da538387ae4a029b5c5110a2a4d2604985b90795381e350833499eb184c14045af87e616ba620c5130a2a0e7c1bd805d188132be247848d195e381c1558cf4a66f144c28885fca637144c288851506f20dec29f801307954ac61968280a46f07540e3848f02a93ae605f93829c7f208c28e4de98ede0d2a682c71108ae4aec411d30d0bf12056346934927951fb638983448edf4c6c3d9476583e21c543448327282a1d3607e86ac8bfb0d7495845af8a2214542d683c28aef01741bd4531889e02740f0870506524dac9d144718d3a05d418943718b46157c6f4436f80c64cda1b6d2e70cd10dae17682d2847f01041b58e5106d601040238e250a6208fc1548e4728b6035c300836500160db472683c9098e139c27284710fde164419a944d04a639521b6c041008e38941518e450552391ca2d80d70c02009c006800906aa01f41b687ef0fd21cb43e882531caa15742d1943506de07fc1008e3f1c820b1ca2f827a86df1034003836f0a650db602080471c4a0aa4723945b01ae1804006835508de0db4a3184991c7e15042bb8e4b03fe0a042c382f70606394c72085570ecd0dbe2bb836f28c10db602080471c4a035c23794630932164c725436b8a620aac2988041008e516c0238041047e0dac29885650c020d941b38027001a002491187690ede49243f2882308de125c71b84991c620dfc2a0858706da38e471d865d1a0a18a21b5c5310aca009c72d800b008e010411f80d701b638a4298856503fa18041b2800d00120d54924924b0fca0a9c71683711c76513c2a085af079238cc2d19435102210341be836b1c6116be3008041008e0024263846b092e0dfc71884991c6d0dc606b80470082) (ReplayFast.packedGroup 6 0x147aa49d49314b54c7e38a931ea943528428e549388962952512ca2514ba0ba450b4a2585ca0b9c5124b3f85b22cfa527ca4f29262972527c2e7149d54de22b844d1745529e02a94a6aa6b0c9c1928a3480cb0ddc03241f583ea149aa99cb4d0b8e2d62a98c00f003a02aaa17c009285d54be7a283951ec1541e75d950722d954b6a7782e11165519e0199466a4ff456c93f9176aa57266416f8958aa5320ac3d2552784820252a92d17d1e3a0f848a8552393fa12fc46a55218e1e0d1aa8fd12b051a41eaa8ed04b21fe0a548d442bf821a0afaa4ad4952a3e5474572551f898212ec5f3551d89662b6aa8dc3d71fad54662e3933c972b184c13f4b0d961a2e5418f8b1688f311e42555517aa2e54641d3838d1d555466761838f23d9545e75d91e9072a480aa8ac1f103ca07ac545545ba8b63b12a4dd49b20fd539628594e4aa27476c14a910eaa2354441ce83a91d1954468c6950f873e3a52a86c32b1779542e8d6918b07423a4a537ca6f1d76472c1c491e8aa133aec8e583a12405541e0968feea7e32a2c1958ac895b34fc456c4279843609e2a63d4d1298d2c3e18c8325064e2c3a2d7c10f0b5d5416a81950513fd540e25e9502aa0b12c44f15503896e276aa80c56929b52cde1928327166d4e860f18325274253b2586c32506322c32a7fc325064e2bfaa7ac325064e2cd237dc6fd0dde1bec37394f4a9fb171c90054fb810a020c0ed54f981ce0c1413d54f784ca4f02a7ac58d043d2fb625e84b117d906260f28188a9e70e8470e54f1a59618e2a46c2070412262ca46895ea68f1a240b193469093058c42454ef91720b8c4a054ed83c60c941a354eb8a82151c2f654dd8a1a4da434694dca68f06149a392d8a9d3070425554e78c7248826ffc2eb27d2188c6ff447788ee12aaa72c63d0671538e0218104a9c3081410482cea9bf211c35654dd8ff221529d9d401064605849d954db8b06167a6d5c5eb1b5553663d88793055d4bf697e8138a9af45e48a783e11e3516be0f480f3064a16baa6ac47729a712ac253812506f953461ae8359094d186e104835d0c361542a67c2a92105533614b902aa9971a340b384cea99341a41c4905ea98f48c425654c588ee4b32a61c1e514594c7e0f88325263d530690191cb070e47a2a5fc68902c61ab4a5ed347030920562848814a97703cc0c454b78e1a147aa45c1e701e602740c44127824e0b520c4c32b0311205619d8814a5db4bb428e52d5a50e4b54a5b9086a6274c4c83d8f77052e409a953d2a7291552e602e8426a96f0a5c155902ca96b394c14a8e76a9673f4c7ef83871fed52c60e482d4a95f1c5498fd31f0f714bc6388851ea5ab4a1c7bd4f75a5e23dd2913d2d5244d52b61d0839520a952ae7279059074241daa54c03b25010d8e1b185748d631ac43d74f17a2ce3c7c78983d51e2d1a8e3518816a94f16041b954a587aa0d82a51c12705a537666ec8768a7f312fc9fc54a1a46a032241dc4c31075527e1c991eaa93b47f47b383d723b9526e7fb82932261521e0739486a933078c1948838a88b1fe43d7527d806649f4a22549782c64ed49e74eafa8b63b1475783851d45516ea2d91bd07264762a2dc389073e47ba09bc0f3026d4a9ea2d8e3d052639e20a0c1411c7106ae01b922282830a4c73b413d828206ac09e4189a8c64a9c0c447558e0e1d52a4acbf515d612d45f6549385ba291aa48cac505d22ee27bad06b1eea0a5c8115073808201da77fd0611dfe0f5c8395473a8e641841ee8efe87671c341d9548fa91e52441d283971c91524682c839f1c9d523e728907507364172a46c1750629522ea2d8e5686db188c1b6851ea44f3b0c9138e9ea9133ac476583871d49521e18282808eaf1e4c3ab536d821a4db2a42c63f021a4862a41d07b0516409aa40c689102d51fe91d8216a8fb51f4a3f8e49070a392aa3fc393073e4152a38c00b28e151f6728905d0712419a015c02b1c9151ee06e8104876712f41d9851ea8f30174a32547787ce50c2414c83d105151d6a3a905707b23bc2a3ac3e107aa3bd2a39c3db07be3bc2a38c01300ed48068f0920107ae3daaa37c0e504fd51b602e837c9bef00b46fb4db988aa36e2a16c3d128591d9e1a9876684f3153413c531b83da4c6a2e4c5550b910dc61ea8370a72712fc9c9539783ce4e5a9eec44f27b94d3e389934ea6ab07b49aa475586421d529c8c5832721363e0f78d8ea8d700cc9115383806a4e0a618c55f186150f619e943ca71302fc9c4536982ce4da29bcc1ed26f14d6e0f7935a8437048c10d436b82360daa66dc03b19b550061919400a677078c99d546383ca4dda348c1f70d21210e1a78842905b080441647b98e2a1ee2a30d46128c625ec18d890aa8c70c7419488e4a8c3257c4cd832311d1517e0b68314a8bb01ec2d2823aa89f134c1e453c38cb24f0aa26c5830b0a1bfaa1dc63f05814bee0f992faa7df0a7c1518e5697bf150c29d859e94f701841bd4a6f94de0e6c1c791b894df3aac1c18e9e887310e4537843d08aa2f7a537c43914de10ec53d53918b5215a42a8443988a6114421c8a70a6d7162c1be535780be076a99bd33708a611442228a68a66f4cdc53d844714cd4cde22a844917a5086e10d82d2a6370d0c9558734a6274c4c14982ab22554c4e7fa82951f354bc6978829505263f8a978cf970556)) (q (ReplayFast.packedGroup 6 0x29e62778a790a12111c22a8a6494f314245e6844914f1579e0e584d8a6c305d49b0440b8b7a102aaf2ca7508aa2f9aaf1c4e3178d578634a86990aa157663b99466abaf536c2cf85870855154e284850717de115453b41658732154caf095d901a605941d383a32bae37841e683ed1b8e11cc3c895d0abc30e8c1cc84811b215766aec83a307323642aecd5d908060e8c6fa55df88ea2f02aeec50d0a1202042d383b4abb30e6406983a707463644aebcd151871034e0b280d30ada575c679848f055632b2aebc3a319da123c1558ca6abab01140554de7890211cc6f353338b4a4ccaae6c50d0a125732069c0d302c9319e2428c6697ff095470040d381a62ffcae0c399072e37ba5ffc0d317fb365c2a9c3a31b21141601e95c081a715a45ff8d9b01a60f341ef83d118be361404485051b220e9492c8c228a0b06840d28c91055235ca239c6010a12142c23540d397fe034c6c0838f01c708bc61140d397fe334406980df85563242069cbff01c63634668855301a6308c0168e5b0c02142428595d481a718042b48d9b19a22ff429e853b0a121414285947900ba00fcaed8c5f2bb2009406980df08e61fa43e895d11b0a108caeb55d980ba51e45fe850501825762aedc6010a12142ca3387692bab1f9423540e38ad22ffc6cd8cd117fa14f429d85530a0a36441d28c2328f20174aea8c91007e038c01280790182576462f803328ce50b43b8876d1b0a1cf43908093013e348c22a9278abb30214aebd263195d57565ff9265855633425ffc5690aa60e6c1cb83832baa575c61c8dad19da51e401d93051bc24a0402e8bff0a7a14ec28287bb249657446e384230556329c01f80e3004a024493253058a12142c300930506c1575e2b48df4a60b4c1423555d587b637d2ae9c4811bd5574628685090b460eb2ae7c2511af5573603e83ae82cb05946fd83a32b89572e284850b01ae11b2ae4c57108060da2ae3c25518e905960b28c48ab8b08bc70255c38342570604480aa82cb0e946fd407fa49201fc11e81650e3d49462b89250ab7f1054adb53a7a5e24e9c25155bd8e221472a57c1f1295d56ee31586311b5556e61a0864f0dfd56de03195b8ab5f56bc15582951f29532679c8f45070e3d82a56d5b7295a5322adcc59306f956de7298e49070e392aadac655095956ce95395b187263dd2ad7cf73052e4082984d38504f9185e73a8e6d070a39aa257c6510dfe185c25740ef8ae20da2038c0ef00e11836307860d0dfd359605f93089ac735946b181daab5b0bac57155aba54a1ebc1a155a98c9619242a8474988aa1c4c3fe874909a14c9e0f69326ab4f0bc499f5327a64e033aad1c7112b4556961178680ab4707bc22b851ea4e749cc87955a18b1e1bfaacfd44d0b3d56760f69580ab371794a95559983da0d22ac7c5990bca563c3324db983da1c4c6dc83488f13179413087892a571c2ca955597a64e0332acac11b02a1564e2c3859eab23110ca08558f905217e2ac6c37906fe017c214558b864e1c243a693e8ab1316d41e155678e161144ab353818c6634ca949c70f03e24a4c25e93809827304c620557783ee55b638d8526a3e3484c1ca91f0aad715c41fc85daaa87452c1ce916ea98b159cabb54a38b7a55b2a34c1e72a8511de3288476a6cb179c9b254398ca2531296ec65929450cc619892dca75700cca1c539b8ac236529b5c50927551f8e28687e2a5fb15a4a3451c7889e4e6a7a9d56b25e13cf620d936a9e3f3cf41ed83df07a23cca78ccf1f1e320f6c1ef8f129e333c641f0914a9e3f45c48a983dd1e3d374e0f592fc93b327646e988d493b33d4c46684bb13b13d4e26084b311893cf679e83d307ba471a79ecf3d079e3d4a8f5d1eb236e0e448e651eb873a0e148f55587a35a0e648c545ed870a0e741cb91ea8b07160c2f6555faabe2ed2987c711261e17daabed57d2ac156168b68e85074e45daac1c58b083617b2a85d5112a155606abe932aaaff0e841c491f2aafb4c5caae544181025102824d04707ae4122abdc055245155e62ad9216aaef157c2ac9084aaeb156c2b0856723b955ce0268df6aad30c6cab44445aae6111422889aeaae726ac22389f89c7f1c4471f4e91aae63a5474683991d2155ceab983a70742461aab9d18d07364692ab8cf79025a40fa951c421254555be01b8e2ea71f169403d938f013d55b62af815aaad71c44411476f8e261dbc996556982c233f2ab3d2f10b32208aa95c5990bf153bea77952aaacb156c93e556392a227244d6897313d618fca6e55618e260d2aaafcba909762b0aa96c4ad15b153bea9682eb29dd557638985f6a61b4c342fa53158e224c52aadc1f10e2a147c94a9324aab304bc7d35557a62e4caaaaac0e90929554e1968312aaa31a240b184cea97b52f4357554fa7ae140aa95d52b11ad1ac619386b129d955362b78cfa9b871e4c6e1436d8e1a0db2aa5ca2b14bd55260e481d1012a48b2a1dd43b03620bfa98cc1ef26314da6a229368a5cf4b9c3da5319813a4c62aa3c32b14bd294602a82188b5f12ec2d74a2b945628b41918a50a81f171ca074b1b863e0c8458d534786564d1aa0ac163274128ae18e832914554fb6311870303da0b9ca0a884127d955161528ff4aa8707a40ef8a2caa8316a42ed553f85ba2dfaa9ecb5906422d02a9dcfa721d20a4c819553983e2) (q (ReplayFast.packedGroup 6 0x136c22e446787c2013c23384851f2a120c88982ab2041119e02783e11bf2424c1ef910b07b2442420a910700aa0d44206846f100242dc03d857b03fe4434810803328ce1da43e2871f17c6119c1b94801879a30dc2dc8d8b100137e602783e107b244241ef910b2b7e441c2378223197f0e547354c378b6a13541e4446f809e0f841ef910b07b244241e6846f0832117a400cc37048e0c42237c3e1009e44444009107045e11bc7354801809e0f8488883df221630846a083d922120f3420a9465002601841e284d703b6148c1f083df009e32fc885453389aa5622237c393221d013e24783cd009e14cc400846f07263e7a400c48f1f42346c714453388de013c24783911f3d11be02783df07b20f342378533078e123c7cd4533891e3e5a237c48f1f310f1ea18841506d20024005943f06f9013e1e683d907be013c00583c701da0da42b98f931eea51dc98943c788de0aac1e3446f878e15742408351009e0f641e690292056409406b860109320e4c049846f1c86402c3968d1b04021694299857920590f1e24683cd226a0e4c73c8d1b072244e2027c481078e14fc1ec8e07009e447c6fc9115240620026fccdf91c0e013c1c9912c809f013c815848d055644d2027cdf9078e14dc29f83d9079a013c1b4800907264dec1be8415091a448a9bdc48d2235013e6fc80d7078e00c41ec83cd0c020aac9bd9025204616e4805820100f6013a9bdc5370a7e0da48129203801239ce20a837c9c0f0f7c246912b0556409a027c355009e126400387ef08dd37e61e683c70a6e12042468d151ce608fc1b443c7879a381c9018d15078e120473943c7a406120489683cd07b20f7c6fc911f078e10541c99114a407123407683df262612341e68e0706d208fc90183d926f60aac89195ef22354dee81295ef2045480e89282ab072640aa892c3932269381e1ef83d90ae615b47039123225644e4a3b911da23644161c891349c0f15b41ef83d90556409481394771c0d3e4e81282ab2245381e816902b0722408a6fcd11d289e44926f9c295054e0aac7c94d779aee0a4c15291049aef3f241468fa49a8b193cad34d2783c202749bd4ceb86364cb2672c1e52b7a4e942674ca5a40608c48b6434faa22489a109cceb04263084246834e960f2c3c58d8b0698d315cc1b4426b8ada0da2109c2131be6094c675826b1a8a0a346bb434f84d6351414a8df884db15a42ed426b867e0d046a18df905564f1c6524213867e0d04b068df90426340c6a2421399d6084cb068df9051a33946bb4213ac1e349c2d2855f069e101c63483e1006a01ec13581791972084c39c426bac1e349c6348ceb051a35dc03d803507c216942af834f080e381c109d24918fe51740ff826d04d62044109871e9c0f0cfc40e8e072ba9583e1238d77051a33aaae1c0432b855836675833f06820aac14a8ca5278e3512b05c26521d14e2e289938a90bf1c1442f56098a72176a068c4432b01032e06581ad01a1581e19d810d0ebd58160e281d302a533f6384816319f9564605a95908da71b4c17f5319889a4c62a07c705281d4c3622b930d2575580e1fe85daa8770c84a1d55ff8c9e1a0a28fc4bf0a3d208e2f287112b46115c4114f6babfe3dac79f83db1eb523064c1897f004922f646088bd0049580617382e515a94ebe0f493aeabff57fc1ee83e1241957fe8f083df23a14826aff83dd07c24822affd1dd07be4732afec5ad079157ee55e82db16e957e62cd859d0aa157de1038258abeb56bc88982931fb157ce2b3855b22a141e61ee83e120f14abe95783df07b63ce26cfc54b0a7a176a6b8c5490a76176a69ec53506fd333e29f85370b3d323e17383270c460aba391c64f05a1085e391821698af31fc924876928cd30866108ccf067e0a4c14a828d191e367c62b8d709843333c19f8341184234f2af8c41528f10286018817f014130462b08c1128cd57be20a83c6abdb07a40f68a20abab16942e5557b840201ec38f54df83fe55eaa3fc5130a2a578a6ecc44b2b7914be2b894188a570fc4aea45298a5e14ac294947f047514be9118dd90ed214bc924823a9bb33764911543b8c461a2c381826505ba50eca6f55eb83ee0552a1dc7950f3e50ea6e1cdc30f4557a6ad192952ac1579632684a68c6b18d43168550abc7161c1bc55c1811a0f1aa90c50d0a12141c2738bdca76b04740f9815288fb4ed435643b7965e115451840fd8d5a03f4a9040d381a6123423e822f076d53a62b785daa817214c3db834897fb161ca1345539082199a23ed5c117f9034e06984db0aa505962478ca081a7154c069816529d2502c23e838b074a30a223ecdad071e30e21bac47d2bc505960b28374abc71944a6941658aa6059406985871bde57a41d28c3f2817138c68a437586ea154c069837d28da00241db84e306d10dd62a9837508ea502aa74d4e91b220e0c6d654e987160e5c6c0540b8a16141caf243b7876e36441cd8c38876f0e941cb8c2286eb154c285850706ea29d422495e286eb154c21794e906ea1bd43778421281612aa1bac42f06ea154c0e88429076e4cda1bac42f29d20dd41ac855301a612ac37686512bd610a41de83b70aa2003c1b495e9085e53a41ba80d3095619342cf55eb8396108c26c54e98952129c0e886f5085529e6ab6864d29d1154e53c8552abd305946f783971b2d) (ReplayFast.packedGroup 6 0xb94250449f8fee142c24c849f0db13d161ac835d2ae934261ab835d11e626a44df849503c6058c99d80ed285532960e786fe94a3068c082499d8c9e0b3a4c8d24b0f764e0a4c1c16d0619185e8cb838723590e0e30b8019003e00444c8899d130601dc1c18ca51a120e1c7a2903f1e362f7c5289141054a436a7a2c617003e0d5c0088359046205347a294c91fee2f7c15291ac9a13185c1ac906722b634240a69197054a3f7a1c1c61706b20e0c1cc915b046247b2652c61706b247a41c38ca4930726744c8861706b2260c81f82311e89260e4c890ab070e267430b835b130647e41189162930726442b3803513061dc43e09382a1b73ec41188ff6a157267430b854d00460064008835920ce456c03b814d05da3f7c13f8293222d424ea608383073247b24cec99106b226747a2803b0ace0d5c849801f0022488c3b887c1214e53248558383070e53045ef8299235942ae1ac91ed0732342414c9196a14f159c9c150938c2e0d641ad90929e8b419c1c3907e9a13007c00883591e8a47a45efc1a51a1126461ab905d17be429c8ed82931321429e1ab8bdf052a41725efc35720ba443c85391db05563f4c15382a12316068c5ef50a786ae12447e9905d0a9a008c29d827f214e33ec14f82ef229d429e1ab905d0d8e0a948c55093a3c60e1c11791f89e9f159c9f54eab803e00440554e59854e0a947fd4dcfa126453a48cd1fb1232470c1ec8f388f9f1f3c8794db1865212825efc61706ae00448a7910f1fa605343ac4add881a1182528c01f00220ffc945499d845e185a48cc3d512312666016856115b924661f08f4e8c2f1534011835706b2489c116822512320ac430b915b21560acc13f9116931b4924961461792320ac41ab8359244e0894116854d0046185c1c4914f214e0acc13f910e8c2f0d5c1ac922712320ac4112822d0a9a008c7428e59056609fc30b491986ae0d64913947d044a26644c6899d28b6294448c499d931a26641ab8359244e51f4116891904a60e248c58299229d26361ac8357244e29bc1128bdf1b9e516c4ce835906ae2664913947d044a3a7c72c898d0ace36c26e7c99906ae0d64913947d044a15845288e9f1cb226346d8c8eb1b621dea528c56106ae00b41c490a711d648e472d499986ae0d649138a6f28fa08945ef835b1d56478c8dc802f133226748f78a511e8a0ffc124845f2736436c206944094a3159c6e79466933b0ff40118019003e00444a28d45117a01bc446499986ae0d648dc835b23c60f541eb945b04aa3d124cac6c7092926462488fd2931b00bc01d8e50931313fc31c49838ace488a4b0c5e51239250637686e30cfd24661ab835b1d3e3acc1ea83d71d8a095470e48eb8b022942444c67d10931bb436544a1894221244c844a1932a222448c8d8f111212844ce84fb09fe260c04e88ea90931284278899c8a3707bc06644a18a36128447584fd1306171c4ca449b8936133a28dc9950a3621244c848b98bca4c3a424c9190bca22240f78457261d146e25084f311d51286ad784a109de2642250c84909422664381894112320cf41ad835d0a0e079445c851b1006202c40d833912c12126b068918894357d4adf89910e0e57bc4c686891172058cab3898903ca141c48c833d0a36212440187f7099e128440b960d8bca2652afac91901662222af7c4e32b5d56fe27795af9306265448c93dd111137ce6f98d76a9bf168ca6f534b821a0cec9a593d093830d641ae850b0a1a230caba89c0ab4f569c4ff8711140d569e385870d13f5562625a88aa8fbb4ce43ee880caaeb047425455678c9a53424a0c35906ba18fc31e894127ea262245cc35d097a12fc25889991172381c4c45475897a559a4b0c9610d124d844c6502b854e40aa9d4c2f127514f9e0f993e69dff51d477f5527a2e641ec14c91a8a98b418c8aa829f1fb152dea5b82a71aed52dea5b8f7f05223db2a5bc28f055240c2a3bc6c10d721bfaa2ec3f308514bde19692f6a8ab0b4ca27c58f0cb2509aa25c1712a4d3cce0f292ec9deb3ccc77a803520ad3cce019803b1e6550c62c7864d284d0f1e1f283c68b2756bc2c953f78ade19ea2d4c5a90b561bfa0eecb1b03b94e967fd8f79052a3e7a9bdc2a1053246ba904c5d70ba21542886c64f280914de29b944a81d303a492e41f58e3607d2559cab305b644326fcc1211bf111e63268478a4071bd437386829f2703047c95061aaea5314830855520bd18c631586310aa144b683f865f2105447e22b8754a22b2b241908ab6a21b0b645624ab395660b945bd5109833e538a7b3d2091ece48247ac920907b63cea04fc07d013d42de0fb8526a12745b41ed9178a017410432e90449f270f042144f7587e6506279ec6c329d1381e08e8df98c9a12aa6c5c44b261d35060f794b69003113ca0b41278cb2049a2c9d5f520c51356a2a8c7e88df0c8413293cb27ee4f02233c4911f290f0e2c982210e52087a027c3e107be013c88583cd0786148c23143c3809e0f841ec910908ce0234048801307be442c6108d41079a076c2379107082a3cf461b837d094a14fc1e184d50dfe148422d446f809e0f844008e6b072a11ba400c46f009e0f8488783d922120f7c8858467012202346108d4103b6200408e8c370722441a61bc41514f52006a388467809e0f841ef910b07b244241e68467078a))))) (q (q (q (ReplayFast.packedGroup 6 0x464c24c919c8f2f0d641ad835d27ea534425495671e8a18ec37686f5020e07240e884d9085a53bc3ca82c10f3a1e5c46b89f3139e206448481df02c650f449a4819aace0d641ae84a903a20d6ca6886f5085a273c0e486ed09b227cc7a288d70c76041c3ca82c10f3a1f8440581c10dca1e844ff852709ee10bc4db938912691e860f584fd09fe26dc506843326ed1e5e157835906ba4fd4ab38f4529a212a40e094ef03a20d6c37a842d03921bb426c854d0046006400f80110f2e130446588c3103222ac27e81a70f4222f240ccf4509820d641ae84a903a20d6ca6886f5085a230c0e486ed09b2232c31d81070f2a0b043ce81e502c650f44574797855e1e5ca68863b06b20d749fa95671e8a12a40e094ef020e1e54160879d03a20d6c37a842d03921bb426c88cf13d6272440c890103be058ca1e892e90331534011835b09fa069c4d687a1892209fc1d5912321fa0a9c8124797a9a218ec1ac835d27ea559c7a284a929de041c3ca82c10f320cec0e8835b0dea10b40e486ed09b213c43cb84f311fa23dc48685090d121c0c40c85e312091e6e27784f311e51e5ea68835906ba12a431d93f52ace3d14a7781070f2a0b043ce81c906b61bb426c81d10dea1e5c277835906b610b40118019003e004445e89a91342077c0b1943d12391e5ea6886e506b20d7425481c10a4e10bc31d93f52ace3d14a7781070f2a0b043cd878b0f2e1e843ce87e10f561e6419d81d10dea0724376835906b610b41ae84d9109a22cc381940111c627149d8896e91c714249c48689103217944e648b393a64e244fb484d9272247c49383ab10b91e561ac835d1e8a559c9fa88b312b213044a884f309de13c44aa888311c625144ae93dd12211b667a2956711ae12f446742af86ae0d7415795671e8a1b644ca854d0a76102e1ab835d0c7212521a3c64f0cfd0abe2a6853b055e196c1a38cdf25c90d1e157835706b612440d1834711f212cc48084ef09e223cc4868d71120a188ca7e4347855e068c076831709420b9c38781e3068e1ec43da87930eb6323c3ab893d0966213476d89f6855f0c5c011801106b60d7420582d7055e03b40d1810509421e541788909129a1ed43ad92ef0eae25e49b089f2929b1ee4a4c89ff09e228323cac1a3094203b416b83170f2a23e40f195ab127b0d6c1ae92ef0eae25ac9b089d68f2b128418b835b06ba1e549e088e303c60d0c3da875b25de1d5c49e936112991e5625083170f3a1e543ad87ad0f72213477c8757121a1c241a2484d862e13c4272890113d61d5e0f1816303090abe20582d70a9a14ec972861d0d8e18e43ab82af109a3be618b84a11db6275c4fb894d27821e543d687b9293227ac770c4f311f9213620592e50c3a1b1c2a6853b0c721d5c15782d7062e128477c876513ce3b849e047658eca263442688530f321edc9e0949913b63d2e27988f89df325743b2898d12a2214c27987b72932238a770c7970f2a20d43d687b9131a280c279890d03c60d0a4c6c6890e121ab2157c2d7062e4bcc2508edb08ce0abc2798ee1131a236c25a8a029dc3232c25a89ea9db70d6c1ae936109ce0cd24c6c4c70eca1a24157958b09e6233a3abd2e50a9a14ec36386390c3a0b5c18b802306b60d7413f828105e24d8425090db055f263448688db13ee03cc0b182af0eae4f424c6c98d0d1223f446580f329b252624c6c7092b161ab445588530f6e5262233c54d0a7615242a188c513ae279c344958a88170c5c2a680230a7615242a1835b06ba119c878902904fe0a049b0898d13c6231447c910d0c9e279c20593a903ee22544ed84a126c6277a205c9d713ce1a2447c816306ae0d6c07684910cfe500c38089db0a06079479994bd085e102a4c6c54d00460a0418182f704fe14ec1ac898d0d8e124431c8ee11df23d2c7af8f871de63c5414f8eda9f0f0d641ad8fdb053e455a7afd0c3053e3e1a2d3c07d0b4e08f27a5c35706b2451c14f8fca9df300641ab801106b241541ce947d20d201dc1148d449dc30d5c1ae849921563b841c2905a9dc30d5c1ad835d053e3b847e88fe71de63e2a4c6c54d00460a0418182f706ae0d6c1ae898d1df212648fb8f5f20fa438477991d49df30d5c1ac835b23ce3d2c8df906b21ba3bce03e83d70066159c2d39013250126361ab835906b63be477985650542455c78a90c3131a451a809d4510f753bce1ab835906b64154832901323863bca77cc35706b60d7424c90ab0542416c8368ef9202a470e2b1898da70626343dd50ab86ae0d741c2914ca0530d641ae91c321563e7424891e9054240a28f4c35906ba44bc24c911aa387278c2a4854308ce14ec2a688c525e625241ab835909420b64875838521d943c6233854d0a7615242a181a3033a13cc27384ff25ca18e430e90db2156279c46289db13ae4ea44a484a105b21d9286dc54d00464ac2855c35906ba29447ce829f205343b424c90f09f3b0d641ae90290932408a233c54d0a7604a436c92e50c3a1b1c31c84b908cd29461ac835d1f3a12647cb46d98046004452844678a9a008c1ad835d08ce09fc140910d26c2279c4eb86892b161282233c3570db240848759113053e119a36cc3170db223e427981a309fa139c4ed89a513ae07ac27f89e721563c24769829f1dd542ae1ee83e127e51b660948023002205e407981051f22) (ReplayFast.packedGroup 6 0xf541ce8f4904da3d1a05ec35706b20d747a183851e6d006627984f109de006425c88d31156236c45793dd10ed00660118019003e004425c88bc81730d641ad835d1e8212647a640078306559c7a28007017a1e6c0118019003e004410180b91179080e101834d09fa22aa1a6c4c109fa2402101c4fd121102f605e847d1e8a008c00c801f0022080c27788bc84071e5427781df06b2534437a835b06ba12a40e8842d03921bb426c833b2ace26dc4d489a1137e14240b187030d1226c44468961016a521205ec4f11e8a008c00c801f002202f427d88bc817b559c27d80b9935a13044db400786b2060ca6886f506b60d7425481d1085a072437684d90f2a0cec0838f452ace4fd40b6834d06ae02e4ad3849d0866077c05e89ff13e6273c503844b265e0eac4018ef50fee001a05ec1df079a0d6c1ae84d904c60d341ab84c113d627244fd8163075610d42f18ef5000e558c3ff83110eba0c5c9e840b9830602e427894d10dca0d641ae84a90382149c21786f506b6074421681c90dda13643ca833b0c7613cc47e88f7120a243443d850907561c142f18689016a206c3f09338817313c40c1816d04c602f4a6886e506b20d7425481c10a4e07241ad86ed09b2041c3ca8203017227dc4f7889927ba249a101c35929a21bd41ad835d0952074421689cd13a622449ee891e8173077c217833b017102f61ac94d10dea0d6c1ae84a903a210b40e486ed09b21e5419d863b1e8a559c46b88cb1186234c38585e329ba22d41888317266a13c446d40b986ae0d6c1d58ef502c614241a680070ff61ffc3ef875f270e02d443f400782c6080c40684cd0daa036ca1087e30fde02e405e80068867080c1a6835706b6233c46b88cb1186270438681e502c610cc1d5932f1dea200c3fb8733099a02e405e80db0cd6508224ec35929a21bd41ad835d0952074421681c90dda13643ca833b0c763d14ab3849d119e22ac46b88cb1186270438684ff08660eac46d8689280e206c2f388ae893b0d641ae84a90392534437687952ace098c2a6853b06ae1274260890109fe18e424a826503460c444b9449d86b2534437a835b06ba12a40e8842d03921bb426c956713fe24244f989cf0f4210cc1d588030fb64e1c49a447daace1b6425f84c313fd060e0c1849d0a86278ca8289e70e060c5c27984ef09b623e44d289d70d12058c44a81e1013a188c23e449d862e0d5c1ad835d0d8e1b2427f84f109ca13ec24a88f913b6275c4d280ed03ca058c78f92ed0e2a12820c1c4a10a86060c4d284ef2a09060e24e88f90a86278c387818313ce0ca43cb89d709b6231645989da8f2f1c3c3cb82e729311e5e34481630652078c1ab835b0f6a1ebc3ad8835127a061c35682ab2091060e24e88f909e213ec4ed81831349150e24e88f902da12842a189e709e213ec4ed89a50e2a060a2a1c2630a9a14ec2a4854306521e5c4a492f3118a03cc9f4939f12791e5e384832906b60d7413282d912d652649b087b50f5e275c3ad88350d121d5c14b86ac86470ca49e8939f27d105b63cb832302da23e424ec4f313b613fc4f384a1055f0c9c459416d8646238c0b682af09fa13fc4df42af91e613ec486416d86460abc3ce88e311ce12740b648e78046006400f801111ce13f44d684b51179239eac4890082db05b4258890082db07cc27e84e701fe26b44d492e5034e1c1c344861d02da1ab44b293c5108d238e15783230f3a127c47188e712aa256425a891111ae283407f81f3034e05b449189789223239c15783230f3a127c471854d0046244413f84a1064e236c07f81f3275124467ce8911054e12448f44959893a280a4aac4bb0966233c50180ff03e6069c0b6897312470c7425048e7855e0c8c3ce849f09fe238e48084b312121274250890d03e21c5c319831911ce1a4c36585bd120a238c46f489d86b20d6c1ae889c8f3b13bc27984f10f3922768fa849923c91e7648688f3093e127619384a086470c8c25b849c893f1e7424f83d71139127619187971246540a0c1c89509ca275c0b1835706b64c6404e844d030603b497286c3054a3bfa191c79706461274491c4ef09e226944f38923112a4f744ef491194a20a947ce449d893a1d9619284a0893b0c8c3cb82af0046006400f80110f3a127c44e83d709de13c426d89b7137e26a4488861d0922127407988bd03ee12849d4894505b21d9224ec35906ba1272488c4db09e213bc25081791a1112767dd84991f810c8e3cb835b06ba127448889db13ae07949b084e512d6279c34594010e0e0c8c9d9879f01da211c972861d0d59244624e82af0962244249cd1c1093246d244ec35706b20d7444e491186ae0d641ad835d13d64d8427184e512e626b450183230f3a127c1eb889da31212648c1449d8f2e0abc48889ff13b6128449c89fb03c624bc19e81630e260d2424e80b31139253625c88ce927324bc194831b140625cc27d86330e2e1a4c4d686cb13f616f4389889d089e349a488c797055e079425084b113c6248c45983290636279c4b584fb0c661c5c34989a50d96277c2de88e38bca362a459c89526b6277a24fc35906ba3c9424c8f28893b14241ac835d0f6a1eb40de849f093a4652426d42b2b311d8619b936b0ec1206604e8d8e8ff31eec85347618f6a4cea24dc509037a1d8440d87f909351e761ac835b06ba)) (q (ReplayFast.packedGroup 6 0x1d7e0f6847c887f10fc44d46cf88ae110c4e345c5a04e40ec1448f768b834d6c990843f887e223a280c209040e517a208c1ed2ac10eae34583ab268500461038259062e004444f89cb1326240c05a81ed013a03349a887410d9e1c243ed8a090822137c1d589ec8023081c12c831709f2137c008888f114e21e444385e30b8e4d32008c50111ea242c47485c703da0042280c09d03c214042f180b52b22217c4cd450193a214c44c244f9862e170419785c509f202740f0850113a2270c67e89848b8b223c4538897266a21e22e0c5c1111e225c43c8887110a126c9b4932a8b8313e404e81e10a0226144b387132ad114062f180b52b2203344c5938d0e8113e647a88fb11d2178c05a83ab03da4b9c99544cf863a566221ac435089e223a191c3ff2a6109c62299292815f24c40578215122609c446e85011236170448a831909f224ac22594ae84e302bc48a8931064a13c43ca892a842b0824103832f25d502be0578915126e085446e81e3065209c43da87ad0eb61e7c1918925093e244c19a94010b8a03b414b875e864724540f182710f5e20d43da87ab0eb61ec43cc85c1065208140b18689131a4b641918185099e24cc456829708ca3514703890f278224822e2d2ef1229170648a820505ca0b9c16c88ad126635144874215926e245411d8913063a24c443e84f326b624aa057c931015e0852294c8530f6e4cea10ac9370c3a24541938215125613cc46e81e304e21ebc41a898d09b6249210ac915126e0c9c30e81f1042a237411d89130d1609c43d78835259d0cc6177899c84e324541938209040a20e49f482d705b222b4974890e84770824103832d1305085648a893726c621f2057c6c7015d02c62259320815f02bc498887d11ba082410392eb1226058448a81e30f2e1c4cacc87b50eb602c448d9531013a3bbc7858293030102c648a87130412081c97589130bb257dc04b9568815f24c419980af0bb202a4afb40af922a21f43cb87132b321ed43a382090662244c199886503f60814103891b089e1b0cafb80972822032c05780b100da14a42e285c104e21da49119005201e407c11d87850f021cbc920821484e308240fd8205040e492491c871f0476422c85a821584e20852294c205040e42848288529219d1e5e48a8209040e0c5c975831912251e569ad887c8ecb08247c882951edd1b4e36982c08ebf08246bb9052893f05d424f475d8e1e4c9a3a6d0f521f2197487946d9a89e4cfa335c6f50dce19ea2a6c64b0b2914ee384874d06891336537853b099a0e5c1c28ea68a930c9c5924543848e0c5229dc4cd1d320e2c74e44cd87260e941cf91b6894307940f181e114b1127e10482070d3a0c5224ec4751c0d126e0f181e1110d1266010800f1182268c4b189bb2826250a24bc1e5089a0274a50447d8e2637a2233c06f264d10ce1ca914681731c5405c440b9cfe0e1c743438387120e848ae435d885a11821acc5e506b10d6e925944086b30834130435780de1ff207ec64f05a503469008f5523920f6479f40b99a1e54e2011c70b2b1d007e19382e70f7100660f79296800f001c1c140118bc60342003c0fd004612c400380b901fa2534011400781fa008c25880b913f6001c66a801109fa13ec2718a0313d624046d8809719fa1282008c0b901fa54141798023000e007c00889ad088e0d5c055835b003212821abc35906ba456424c916a817313cc05c42af865233f207ec0fd09e611f207ec35906ba12a40e094d10dca001c07e83ff0a4e11f207eceab000d008e2508007004603f40d082af09ce4b9430e8466855f13fc07ec0fd13ce001c00f801109f602aa07ec8f90652231405cc007003e004427780aa8047001c04b835713b61c5401189e305ce0abc47c80fd274202e44f342af8a9a14ec0d084ff0815008e1ab89db0a9a008c157843304fe22cc18c832512d60cc447c443385e24432157c9db055e279a1adc1a103364ea21abc00706ae55dc1ff84f31d550d5e003809713c61c3c173835709f2137c47c941513ad0d5e4f18007012e279c7a580fd864e188c173870f06b60d740f193a101fa05740b1868709b2275a101c1f3034e060e0e48154817b124434040b982c613944eb401985b22542003c183000e02f405c801904061b2427f849f0eca2402101c007017a02e41e68d7082db0e8c8dd40bd817a0064003816d06ae060c21982030a16125c13195050972233c97984fb09fa138c4a88a03120227ac323870502c61a2440d88550eb620d46d8849b03c6128224dc185052e4b3a219c33d125d0d5e00c8007096227ea1a6c7130bf1080e2f2892e830712c400340bd8032001c25889ac81730d5c1ac835d017a02e41a683d908663cda05ec35906ba080c44e83d71eba12647a44019800e00640b680bd09e2098c25b84f309de136c47989b7135226fc9798945111a045419d868902c6078448e89b10bca02cc382849a817b001c05e83cd003205b41ab835b09e2136c6b881831dfd10ce24c8f30869b0d5c1ac835b06ba24e205cc3e107aa02e2101c35706b20d748e984992379060e2858263114222a444c84b70b8e1c1434488a510fe4bcc19e85e51106191c40b8847051a4f3a05ec00709b602f422484f10f3a0c5c77084f3121a241446f85e5257d02f61e680070a920d5c1ac809d017213c405e84991e62) (ReplayFast.packedGroup 6 0x2bc18d8161264a1eb4954879f06021b54346825f0166227c44b80b109d2222a089c209040e036497580af12e222144ba92c10f1a202c95d40d9815e044c16b80d91336282445385e50e2607b423340d982260ae406c81e303da07a443c887504760bb41798885110250ec45140d985721c2408982d70412081c1a580d90d0e1b54344868b061e25b44ba888508ea113c22b896309ba25c206cc2b90e12044c16b834b0f5a08b4057833d0a9e14f406c82ed05e60c9c31c815d0d56190415d88a28d5702bc10282070bca281431190d104ba428a320c7ad0e1202bc19e880d140a0aee31f86231af6205a0aec7af106a1eb438480af02ba254c4ab85e508ea188c35585f12365036615c870902260b5c1a587ad015e03640ae82bb0bca0b5c233c80d06950aee46882bb12a505760578209040a227c44085e5024e206c1988893110a539445140d985721c2408982d7069603643da815d08ce21d443087ad0f3e1ed43ad82b9022608b4115832710ca221411d93d110f1119e1a587ad015e0cf4233847501a621fc40b4467815e02cc1a587b5067a234408681bd01a6119a0aec0af067a1b7c2f2889f11a202cc08681bc81b31eb43cf82b9022608b411580af0412081c0ae830d01b217944ba889f10e2234418e82bb10ca254a15dc209040a049c19889dd140a12ec9f640d98412081c0ae830d036a06cc3d788350f5a4aa415c8709022608b411580af067a098412f88170afe0aec3ef86470c7a190419380d904e60be473493d30ed62152139c93b066225da06cc2091c8e407c9e9877705f2036413948558e1200b491183270ac2189c35547df8f5a4aa40d980af04be0824103815d061a224c4b489dd0fbe11d215dc7ad0412081c0ae830d0f3e081409382bb10c22214440831d10c90aee1048205024e1eb495481b3015e098419e8709036a205c103815d061a20344a9897511a20aec18e806f1cd1203622a84748fbf0c7417c8e692202031c2f88f0b04aa440a23ac7b310561ed43a380af040e55743ff93788573044c104853d0a96081c4438993057211d40ae830d12be05840b388e9131621dc12c84eb0bb511d608982b913261c1405785e5110e02cc446833d0412081423a893f024e0cc41768987132e22dc285863d021e486223ac1130572264c443888d045a08ac23a88e90fbe0cac40684ef131d11d6382888d10d202bc1048207047621dc4af8259064209942de88651cd23c2c3d280c71056505a15cc8870936079c47488b704760bb4179895f127e50ec4cb4113815e0cf41048205057211d408988871326261c05985e50e0a2154285899d127e191c08a8883111a486424d81ef11d213cc4c7488d8d0e1a24345948c91070824103815d061a257c0b0816711d206a6273898a822711d419382b90412081491088550c3a267444681a911061c24057833d1102219c4a98947016607b4acc85e50f6a1eb43d781bd255220d408992c10e6a1264294823b127512663cf85e50d160bfc19c82390d56170c30341a9840a082442a899d2442187423a83270e120ae400b801d040e06a40ae8349061a1ebc41a88831276254c34581610d5623842de85c704b202a424c48838412488416c84912a7511d615c80af067a082410282071336282445389e510aa02cc0f6850b133a256c16c81152ac21ec43da8799037a53dc0ae830d12f50ae61048205040e049c441888d05720574186847512b625ec42fc31910bd11d61048207040a049c441888d0572057418681a9015e1c2419383490f5a4aa442a8891110224ec4a992c105f2059c874894b05ca11d470388b0912308249108709015e0cf40108205040e003c16c90e9212e42fca9d825d0576122c40b8e0711220412446c209111a0c9c69c8d51050e332a446c5090a0e256c50089f505b213cc24f94611aa10ae64418209040a049c057833d040e223450488a712b6179438981ed05b255843da87ad10fe0ae440b83190d0e0c3c4bd488d910608241028127015e0cf4193888d03c64cec3da87af106a488442a861d0c9a263415c8881129602cc9eb810703790ae6057833d0412081410382d921d2425c85f82b904b606f2446c883064e082491088830412081409380af067a223443c88e110f602cc0f682d90f6a06f487482b9212d223630e8709047613cc44687af106a2252448c6891121225638486ad131a224634584e712d9223699295991135220e4cd888713262154326888311d208ec279895f131e0c84345880c910708241028127127e008400781790656220c08e88b7020a0b6ca9d48838412488424184aa90ff1eb495487b5067a02cc0f6873510fb0af40de487b8e12566499d88788a53256c43d852911c121ee49d898d093e252a43bc705015e025c05491c712fd1f8e17f87e306012196057820903f608141038265216a407c848910105fe39a411c820f197a00b403f876890bf0b64b0548558a9e082429e94e686630824102833090a7034c6ba4839806a32e240dc209040a081c187830d0dda52c2406c0af040e4af46c787ff8b7a1fee04b82588fc708e430347df8a7a152c10385db2a6209623dcc209040a049c2a7853d0a961514974899d13b11e8631986808f3b3df4144902e8f3717e43cbc0670f2b165c119478186760824102820721fe432c84f82f905f70bec15c82bb2431))) (q (q (ReplayFast.packedGroup 6 0x2743da87ad0e8e4aa43fe92c104c201342d295d50af62074410924924721dcc96b821928ce0e541be826520450046058825104a60d440bc8021002e0074007898f09ea0044460435181b205e419a80b081b305e41d580b1093e036410a84f9140213bc4dd40d987561c1424f82f702f202bc2f280b1062e0cf424d84f906a2223c44b88870a1a02fc0b1868926e60d243ee85c30f6a1eb43d587e12552205c98193651d7215f406c435185ee008400b801d001e0d444c784ef1181036630280d886a302bc05987050bca02c418b81fb2b3a5044acc85bf0132026c3da87ad0eb61d1c3f092a901e21ff49608261009a4b5c3c2872f06a2104c436457f893e08544fa43ab875627e4267c0b1062e4c844c943ab8756272c2788a09113e240c0f080af0bce143443880b1062e0cf419a8993093e1c2443d89ed26aa1ed43d687af0d12026404d875b0f561f849548835102e1ab435780f1109621749b28d650afe17fca6f43ab81620ccc277832d113e272c4d789751412264c26787b50f5613841d589ec887f1b3c21f48b58bca11f2459c06126ad22c604e92a08ebf0b9c3af478783e61e1c0d348af9b864f2a456d053052e407a455c0c3004922a6225931e914b115c0f7929e9143079c0378631a61654aa23dc58b2b4103ae23d861301d5001e0038630913b001c9044899800e57e231ac0070c69225600395e082d3001c0b44891800e56a2441c00726cd21de00395ba90d7001caa44865800e4e62431c0071b552186003939081ef001c07b4855800e4f6240dc00724b5203600392b48d1f001c34747ff800e48ba3efc00724591ee60039230804b001c0124551800e1542332c5990cc91b4e3d887ad0f321e7c369478d800e49542db86348f0302c410a833311c914a649f80b1062e0cd417b85288177082410280bb127d1dde12980b08ed70ccc47f4767839a32923a9c1ed0695133e38484ce8e4f0ca44c6434d8bca0d32358c03d17bd1aae18b94b68a3f07ac28f43c380c60f0a1bac54106e919460f895e8841f1c3c10741878a9e061a0aec65102b9190638a95388a5f07c4af6452b811214aa1f7c3ef0a5d16be2f48f9288eb034c64f446781a63622191c0d31bb50c060698ce285fb034c63242fb81a6377217cc0d31b810aee0698dd48573034c6ef427981a6369a12ec0d31bad08e62ad93aa846f1c24358420f85d616ba0c3c65304f106163848dfe82bb1504a6a411383be52ea088c44d29150366100876681ab0c6458d40b181b213fc05840b7898256b2058c0d909e202dc47480b10412081c06c92eb063e257a05dd2e9116d02de0588209040e036497580b70632239205bc325016305740c380b7127e1c5406c80af040e254c05889430bb2096404b888108ae4d5205bc1870576044c104820701b24bac08888e5030a257c104820701b24bac05780b704b625d438a8209040e036497580b112c6176412c809705f6221205bc209040e036497580af12ea4c9405881810f6a258c0d980b3017602dc3ad80d4830b082410380d925d602bc2f2897482230824102811104ca42420c0d32525560982088c113015e08dc11c81870576141c06c86a1067a08240fd825d04b6084415c901f05f21c5499287ad022206040b082fd079a176443188172206190c2b0873682234c943da8209203e02bc10782bb0a0e036419e81fb037a043408882b521d20c042de85d904aa3c2c116822b00664404734855b197a37dc3b4818510d61c7a180c209203e440c2b0820704b2025c38a822b2a6239a41e68df713320bee22b935085f3082415d8507040e036497588e9035a221c4c9871108ae4c643c0897f0bb20c8c12c42b9815e096c12e8507067a0be415c82fa857707c40f288e885731c543888992830f23fc0c380af131e226c4fc80b308aa50420c3c0d9040e025c12c85d91356027444d415d82ba226c0ae898f11fe061c4d58209040e03649758971022602bc102809d2a623c0c12e89f919d6113c23a4187841208140f1820701b24bac4b881610bb2096404b889b030e1ed4acc83430e1e0b5c4ce89fc830f1d6c0c3415d8412081c06c92eb02ba060415c88e502ce13a447d42b98412081c06c92eb02c2058c274896c8303082410380d925d606044b1816111dd0606104820701b24bac0d68181089a4c820d6c95f02c223a20c2c44d0e2a4d4404e82b8830306040b088788303082410380d925d622120aec0af02ba02cc44380af02ba02cc43c80af0226057499287b50eb6081412d9005041242440d682930309035610290050412424406c86a103f6081c1e685d904b2428404b85a50ac2060443085cb01aa00dc390872682bb03640ae85d9057623a44c9897f0e224c6444342bb86620824102812725c20aec3dc82ed17910aee1988209040a049c97080b10f720bb4a4a42b983e202bc48182b911dd05761038259012e057415d88e912064d6c43c42bb8a0e08241028127015e0cf40f281870e664a9408387af059a4c941768987021e22da0aec7530f5a34440ae42b98bca112cac0415da64a23a2089c11302ba263c47f80af113627e496092ab19d5057608980af040e057444388e9132602cc0f087112582115c3c692a90e8e209406687ff282d0576057820703e2057443c89030166179496084570f1a4aa43a38825019a1ffcaae415d81b2) (ReplayFast.packedGroup 6 0x14240f081630e0a22349dd89870c9a381ca01846504d333944c7420f8c9a19fa05dc18504e602ec11d82150a5102ee24f894b05ae0364058831704120a8414582a304a608ec10a902f017623844ad86a503da058c4264185830a0b5c17382dd05d202ea0c2c0af01b210d40588185045608b41298251041e14042f2870b04de09a42cc8437105213e2133c04d04cd09a676682691d9510de7b480c70bf109be05785e5016621a413785991ed2031c3af426f8eba3b342f88eca84d317c432d80af01661d7421b4267805201ec2d2826f2886099c134922884df1dec920872f04de204a27cc70b015e02cc104820708aa16643c490e7242e3b2c89c908709f2199a280c0af016602c418b887113261c3cacc87b1107a140429d866707520e8c3ae453b8412081431f863d12a6049c4ee45018412081410390e51d8e485489a90af210619a427cc5610b4a0134303420f816206141288253045a08ac06c820f002112ee0878678841f1894311840d0412083c25d94b5210a41fc77e80c7248a41dc8388415099f0e4c83444bb881a197477d90811ca24914063906f20ea1054222c39520cd083e31286230412081c14a84450976083c85d865d217112ee787865d1e19111689b865d226506160c286250c4610d409980d9002210340588209040a094c1288443200640748218eed052e49143b29039088a2074924923918fe09944759037082a40ec0638e45045e402c81f44458b4a172c1f0848f2069110e14a90f71e12083e027933328cd061621a813301b2004420680b10412081487c9045213a094c12891811e421694a3387690eda492491c924b0e4231fca1a826522d223ac8b0841522e6031c2e48e8b045e45fa099c209040e42cc806829521910366104820501b204cc451820f1102049c16792e9112618ec43a84bb05d20614267420f841e225c44f813311461c2c05785e501620c5c16e863f102a22140588317042a221c4538623057f1a2429d420f8266228c06c849f041e22120c2c0b10666221c0c288a6841f10d41048205057e21d410782e91102049c44984bb24e50afe21a8209040a04a4974888105ba099487c908f203a1d34312822f2ae6399a099c0d9113e10d4058831706622204099849f110a083c340822f26de21e427184db09ca222c44d8859114d083e13284350162082443a82db099e43e480e82ab03461d92099c0d9112e083c2848331110210d40588317015e0cf4104820712821a04280822f110a09949e581670f461e9c3cc936f10ea0b6c08682bf1cce42cc879825b026606f2107c8970662220406c8435041e08bc22184cf12821112267c879086a00840078875020a03cc3b28fb6888b02c418b8209040a081c094878302ae0c54076888504ca22bc733908f203a1594ab944438662220416c8886841f036421a868081b3227c058831705ae221c3f687b50f5e1d6c41a80d911460cc4179888110ea083c442849f065a225c43c843f82c64f42107c875021a1eb43cf80b1062e09949e586d3112e0584273887881b3221c38980af0bca02c418b80d905da220431f820f114e0cbc442881509ca225a107c0b12876188c442849f065a225c393887881b3196c44380b10412081443a82f5024e224c31e84bb041e061406c8878886b02c429e854f086a337a21bc9970b32264a21ac633086e10d422184cf086a10dc22180b1062e4c843888331015e24fc443936d016622dc179843e8887226c4fc8a010e0a263c05785e501660cc44a7820503da0b6423e93270b2e019c037823305e62332220c7110bf110fe24888a500ce055a21bc011002e00742a58545086e07dcabb82f308b2136c24184910792381c0ab815506fe08bc0e89203085910de0588253086a10dc30e80b1062e008400b801d0a96003c24886c709e613bc26d848d2a620f2421f888b135e23bc45e89bb134e07840798705297d10fe1048eff1e2e0a1c14f8f951f320f5c7694437816202bc0108017003a003c16b86c709e613bc21b8993110e266c46093dd11d110de0588317015e378c1a187b50e8e10dc22088b1113e10fc4534441815e240c485843f8bca171cabe4437815e008400b801d001e222c1ab88bc886b10dc3198437087e13bc21a443f885e00440588209003a152c10384450e3613cc19a8527093e06fc0e183c91b3a0c5221bc0b10a9e14f466f4435875627e4229889e88271c6c21481c30a4d0eae22a8451113502fe22a888080230eac05f80111396110421b89f909de26ba1d5c89f017f004421f8435017e13bc44540bf888613bc4cf401181620c5c1d58011017e13e42e0841289f307bc38887db277d104e1d580bf130a004420980af016622941ca8d2a817f02fc443449b8166229205fc3ab002202c418b85c080230eac0588317017e00444e38db9131d004605f83ab002202c418b84f311ea36e447443518ed602c205fc011075602c443c889b017e036619988a6817f221c38280af0bca02fc3d9882b2aba171c27b888a817f02c418b8209040a0d149f482d705b221d49748880802302bc1d585e501b20044447889b110a13c4453870502c202bc05f850d01620c5c10482050936221c1a487b50f5a50f49548339020e098431d82bd05aa2202008c0af01660eac2f280b1062e082400b854506a21a84008876f0e265674a0895990aaa)) (q (ReplayFast.packedGroup 6 0x75437b820d05a6008413782b7053e0a1c6518ca9190a184c13f848d002a324c139838519310ade16b86f703aa0834169802104de33bc63e82891986184c13f8015091a334c15b833184e60e1466c42b780420b5c37b81d5041a0b4c0e381550dd21a0c55a426f84de34041518c7c84df0a7c1508cb680430b5c37b84910dd20b0433f82d70dee075410682d300420b5c0ea81c704de2ad2010c2d709220adc0768c4108d20cc4150829918ee353c6be8021246e0e746d14331988203b423482d718aa330c02181a10eb248dc1ce8cd2858337f41508cee857b0af41608c8905323232160c29f054a354a15eccc718fa0a6c66642738a26145413942b785160a1c68042738b0e0e02137c22f02b109a616d8b78842b085461d83891b25099e01f8104835b06b46be828d1a9d099637881cf0477150c19a423798960a5460b421587260e146124211993a144c28a8d931b060ea42bb8c24835311a40d441ad852a0a9c69d41a984a231520c2c7731905059e6da8dae826707a425d410f98ee0a5462c40d9ac022e941748abc817f35241498cee817717342e98890815f0b9c31185c7046d01b606080c310a900860709108802f3bb479082951e11004606c8017015e240c0f080bf12a601b405d84350022103405883170412264c129825106861ed43d687ab0f3e0084099810f04ca500487c901d0aca110a087c975093e08544f68a09055e217404e883e80430824010800f04560bcc468810500de4a9a057c0bf002e254c05d80d901620c5c4c9832d03da0d0c4ba87ad0f3e4f2c27389ec803b0aac7c84017802e1c443898705131e13c44cd4017830a02c405785e5017e02ec06c83170042005c00e800f021e24fc0b388c1089e06b4199899b257e06a20d6c2f7015e02cc0588317035a23a40f0809d2689059e13282f70162059c19981ad11d213a40f0898b0d1a08ea0b3c26505ee02c419a899b0d16084411d816709d6262a11dc0af016602c418b833d05fe1e8c3d387a50f521e643c58735047606e436e82c0847721f4370421183de13dc4c7410f830a0bdc05880af0bca02fc05d80d901660c5c19e81ed0fda4f7c98d87b50f5a1ebc3d9879f106a20ac0878211066a08ec433895b0d1607ec4a184eb129614240b381bd0672014c3f18627093108ee058818505ee036405d80bf062e1fb43d6879f021e084419a87b3105613f4058831727960bdc19a84e7015e27d40fd89a6842302c418b833311c24f2c27288fa821f02ec05883170fda1eb43cf80d905ee02fc0bc810f066a084427d8942842302c418b93cb09f613944d34185816203640c2832f0f02257c08784fb12c5061605785e500da02fc05d80d9016610d40588317067a082410381851336256c4bd81ed0e261fb411d857f0f6a1eb4485850902c621fc0de8817021a1a1c46c831505e656943c14185815e02ec06c80b1062e1c140c2895f066a1fb40bc87b3105607ec4b1821108ae13dc4b841fb8e0a171c4004185817e02ec06c8011081a127c11d81fb030a099c4c5816311d1099e13388fb021e4d8c4d384ef13d1099e38280af0bca02c418b816308aa4afc108c0af27be179405980b1062e4d54ace9327005213520fdc0b1062e02bc49f894b11c21fb49ef810f0f6a20fc3d5885c830b02bc11d849f0e0a179403680bb01b202cc21a80b1062e0cf40c2888d131623a428481e127764d2c4c388b70c9a0bcc703940308ca0eac1344185815e179405883170fda061436e887e830b02c418b87ed0f621e6405785e5263608443d687b527be1c1405981fb030a06e428480d3058223ec43793552b3a1dbc99385c304cd06160f68705015e1794059833d037a205c08681150d12275446488fb0c9a0bcc9b1940313d101b605f80bb030a03640588317015e0cf450289570bca01b41378977093e27c42848997042a1c4c3f68a0b0f5a21fca40426f80da02fc0c28957140a02ec06c8265015e17940588317132e1c4c3f6931b0f5a1b4c3cf81b9057a4f2c19c89f114160ccc483810f09d226d2087c71301620c5c057844f013a4d52036c0af030a28142f280bf12ae21cc05d80d9016602c418b81b1132e1c4c3f693df26361ec43d982110f3220ac087897704ca058416089070c860ccc505845509a24d54ace932717c6171c03681b58e7232e2087c49f047627c40b18906817f02ec0c280af01b202cc008840d01620c5c19e8209040a049c19880bf140a27844cb850b03da1fb43da810f037a05840b3890709ce27c2087c2050412049c19889e1020e043c16682ed11a902fe15880b1062e02bc1988273140a265c24f823b042a1fb49ef89f1120e282c3da816327ba1a243d5939c81770614104820505ae02ec4ce92e911aa0b944cb40bb81760b6c172893e817702ec16b818501b210d40588317015e10dc1a885e504de0ccc05f893f13360994382888d0d02165c268882525521e7c39a82ff056e06d419c40bf815e179416b80d901620c5c10281ed05b21c4c99580bf0f6a1ecc3a3882b0f361ff21a8c99305b2254a137c0b105ee0cd40c2843705ae036421a80af0bca13c41d5868104de165c6828350886f255c16c899684df13c405785e501620c5c34085970ede34144c740bb81760b6416b8185015e03640598435067a265c4c988b712be179424f823b042a262c474899b08aa) (q (ReplayFast.packedGroup 6 0x841bf4297a08a407414b8f6e8f7b410c3de8fb490d33b148ec83a1242109a61348ac290cf1bb49fb88598b561a5c2a8484da71619542a844978366125a343c68717690db631f82dd06d9172e9d285cb299a420a425d0590746417a419c83320aa0e4482f4833873a0e148344829aa5e3872410c06f158520760f58a16902f1a6c2a848159ffa3f5c1d08e3a90273c6c32e8f1c901b546c7f548019db23b9c1ea8edc8fc711ec1be46578cae194c2a847e18b6a09ca3eec48d0d011f6e6e9851e8f7b0a4c87b47a9a06a41041c390368f4b41fc82e838720cd1e8e728907f074241723aec3a90722385a2c9c593254e0e8496a412d8eba04d4096479b9c263c4c1c48f148b1b01842c6478d9cf644f41cf91408f1744f41ce91408f0b07cc0d347818f0246341c891828f030e141ce91988ed70e84731467d912219f23b2cf6129e63ce23aece2d02623a4a096c12d1f851d3673d955922811bfe38b86ca833752ac0cd8e49074e417a0cdc3990736394a0c8c19b0322076a37bc6711eed1bc60f987ea8dd345141558fa68dbb15c41fc8d148c0f181c8d446d391220b020a7d04f0742391a0a3c14f028e076a367c2a320a51abe0b481da8d5b038401246a580ae52e2346ccf504fa047c33443cb912a0f2a301c7df0c051a1e16e8b788487090c2dd4679853e0a8c8414671853e0a8c83d466981fa0b4c2c2859e8cb750b4a3346438f7212a204fc033013d190632694d28c53168c60846278c6a08da306c091011a10da184c30506120962303c2ab1f7d181615591ae8bff481c7f782ab20e9179e1d5827e8ba712e45f543cb8b6a0f2a2e5d3a505560a4c89a45c98b920a7c1438f9a8b933ebc14990ee8b833fbc83a8293224d16fe0b8816f004916a633f864904fd163625293ac8aff3a4c1c491968a77010c0a1814908d214ec055818b06b515f604883c88a9f15a47ba454ba3d653022a2c4510c81150e25f8453017113661a0811b03b505ce00d817324be13621a8c2f30e3607dc327811b1a8a0d44341453d9be622b47b8437586f20dd49a443bd877a1a64af3842c8a770044234804301ee02aa294c1f7023a055228ac5672951144e0c581da8a23023c0ed413783c60b9409b450f85e6055a280c5010a1e04d40978f6e8a1f39140988e248a0355c47284021804222ca23dc02108f513e6010878c89ef008498444d5804216a2260c02127cd12ee0109476895f0084257449f8042231a24cc0212b3d11a601094fa88b700843064443804256e221bc02124c510d6010944c8813008497e43ab80424e121adc021248d0ce6010858c8663008433842c18042203215ec02124a90ade010926681bb008406e427380421bfa0edc02103b508de448867e842b00840c5947a84230084459837c83b300cc0188f6e83ab17c493c41cf89822eaa0e3c35b0ed106b60b18f32835310146854167880a494a087c3f708b502fe3008be2804300840d481c7017e3364607947f021d02fe0b381c7035a51fc05f8c99055636fa0d6c1ad035202fc374850f0a261bdc33d8ad882cf00840d481c7091e059a0e3c1c70352008410a8393091e02fc62582ab1811071e0d48021067106b601081d5038e054c247821503aa071c0108153091e06a40b3c167188251fc615839f1b0506a601081a9195230ec2478d93035a36bc1d0947f188106b62478214804308ac01041a9817e37f41558cee82cf0e7410840bf817e31040b3848d04220e741d08c3a82cf02fc6208167091a08420b3c0bf18820d7c64e839d02cd043e1d48c40817f08b4010c021021e35bc05f8d53054e331a05fc02119d200840878d6f198e0aac64486f7017e34d40ea81a905a64f1c17b848f1ab2091c690877f04a231720d4c2250042331c0e78021021e35bc62085571966144428980bf1a6a17f46b0860106aa143c0fe82ab191211a40d681a318ba356428182b7079a0fd46b594a9035235720e7c021021e35bc62085571966144428980bf1a6a17f46b0860106aa145435086c91ad6331c0fe82ab08d2317427d93a3255a18a46ae8c95106506b62478c88835332543dd410f804202fc69a81d50a261bdc28a8613021e3104609820d05a61df413f8015057a1b1c0d485350ae60e046ac83871ab506a637486f70d0633ea087c021039e07640ea81c71ac614542468d59021e51e41c28d5a821f0e7c60e40bf817e0a44147828d0756340205fc10f05260084663810f0526098c1168c41017e0e4461983a9181d043e1318021035a043c644822d1945043e01081a9021e331c0d4810f034633bc11b848f19a60cc4132c009277908de0a68c0f091e0e7c669410f8346124413182951bfa08dc2478da304ca043ca71801504e60e146df42658922123c6d185670346143c28882650a061a843648e0d07c2210c3de87211862575468342658346098c27d8264846f0a5424880211ade37f4131814d046e1244247839f1b4506a6234849104c606a4128810e856f143c2888408835b0adc0d68ccc856f1244646426f94260b6450b4021856e09bc21a8021185e0b04247838519a510d615b826f00420a8468f82c1091e0e146d143ab892231f21a8c22902b10ade0108c130a26145424882b725ea08a41a88ca919320e4c60443518042304c24882b704520a7c6778c2f06730e4c60742b799020a7c65d402185ae) (ReplayFast.packedGroup 6 0x9ec27b827d1192107ca75432186420c9c18c8b9a9307260cab0498f823a12ac426c6e510990d761f4835c909b1bb437a884c93172df413f811702a5261e72b82911c85261604e80ca93074c5c2fa497f9ef60aa4843497b87fa118a4bccf891dbe3f947798fce921b24344254977806a3bda47cc8f92a3d242e48582912055242e89a828d210515f62d6857c8c0f181c485907b05523dda4bac3d707c247f24b3cb5705d22a623c3c0ff12ce1e1a4b9d4892afe46fc1ca91de92e354fc5de469f87b60f448c241778d3e004c00a817692df19843318f688d1f1a3c365496d8042076c10880c100491a1e34382d905ce2e1a4b5c657267d25a6459845312ad259e05380a30fbe4b7a288c08b0a211d96326868288670de41bd853f2835102e3b2840b1c3e0e7470a440b873e0ea479d438388660e0c20549659d160e7c8aa496391a225867428959229d257e1508f6a922b10640ed40c388522454061837e80cb0494032495da30e466c1ea91a692b70a9c8aa49598712456a032c0c300c9255ea9a9547145910ce8a884331cf9152e0e8854a811b02340ed495592ae2554561495785d20b945da495585ce2b9a4a9c0fb03160084012495183c22882460c8c1097e12c456048cb919612fc25882d9155d253e4228ad0929b31b4a7146378c5e18dc2a8476ba1c61dac86a494b88d202aa4a4ce8b055638aa3ffc7ff1165251e810828b20c525164a282a10516390a4a2ce79050e395a491d0eb206a0a548aa48d19246234473e457f8afe462a4a1d1650cba45a249fce83025e3eba499c4db07912496adb8932923f2494877481f923e207a49ec3a91d3116362c6842c89f3081c27c493b83864b2249cc58710d906062f28180926f10d42a849358cae0b4a499d2dd06f229ec2c782d2926354244988ec307323a7a498c3a70736475a497d211288e3b12222c4451ca124ae32b82ce8b6f161ca3e45b38b6616dc15e417782ee0082409c8131e41249e153913e924b45cc14a903a92470e7c1c28e7e9243179498a40e781ce0c4a48fd37b209a0a7484146e98dd240ca40fd03f103e450248ec8c90501246e13f92771bf12456431842487bb0f748c749139fa64174149910e922344a414990768d3f1a7c1bf490fab0e0e5c912490d873a41da190cb9306422eda485c2a72a89181e303904a9213286453384b514c521ee164830503b51aae2e7887a8a7b1aac29e45498a922e9c1958b108a930c942a448fda8e623f234fc69f08f51c2e56084b3158d06760e4870a832706740c981da90eb1bd443a49078a6a4be2464c0e5119120ce8bf829521e91e9641987a4920b1c6caff48019dfe0a7c400490391de49fa406cfb320820a4c87a4801900220341ec83e11f99240626a87e091272e5430980e701ca224c13e48ff8b620f2247ed05920f23bda3f0c63329d116c62d887e0827b03cc09e48fb8a6e53a247cc291054e409a47bc0e12aa923d650c8ad308ae2b42479c3410c9e1352337c5351bd917ee33a866e895f17ec25748ef91de45441c2915c8cfb175433e48ef87220e748a348e78076239a475c6d526e923a620a943f28d922de38d867a90f7175443d45fd8bfa1252453c8a7116e2b4244dc0351135239e01980371db121ee38b887a8ddf07140d345958dda1bbc2ca48e597b62e941948b2291c7151cb04447f892a136c23f466f8cde135431a48e1a0723bb41eb90348e1707040d343758a820dd20eac55503a9199622a959a88f31584aea43f58e1619921e2c61907890ef62f483bc86730fd4ae14121824211e211cc20d0671085e15582388403077c9a541ff83fe085a03fc20100fd2196104886487a745b478d83d322c5237e15282a71f6d237695791d91ec60f7490248db83e64b8c30148d78116023c21b41dd961e077246ac671281122ce46a832711ad1ffe4598325065612f45de42d185a253843ff488f911e081416648d9aa1a2c6246bc32b162923565988325176d234e16682d30412195a441d4e1110523461c99146919b548c26184bd1199233e120831484d309a4465c2e505b22ac2003c0070cfd232607381da918f2e943118ba6918b453c9418fb09187230c192831f1725230e58a831916151c0e38186230ccd230656184b9175122f654984b9165122de25c8bc681ab035498848b3897a22be59b8b1883d707ac55e48ad915a38641ea8e20915b0f841eb8eb6914f12c425f8acc909b213413948a591224e0243dc89110f61acc13943c5860e09f2048c0910789228e74991ad074e468a44fd1a71e4e0f848c346f787b60f7c79145ed8dee0e941c791968673101c19c454b839202543ff416f862605bc2f3830e82db152c0b6909323720e348eb416d8bda0e2c0b644af895e56d42a8489b80723b3a44bc39724f522562b88d1491270cfc0ed46f79d1e0e2c74940dd8fbe009406e81548ce31bdc33882a11fe9223e32b82d0911b195c9ac42d58cae0b52252c4a504e5222e0e281d302a1205e2b185672946422234bc3150d2e205a443cb1905ba2c02373c6f50dce19fa442c6970d362262074c0e90e5112b637c81d3095922061cf83a5229521d6376887490ff454c744838922bd21f6873944123fd21ee448867a90f31be40e9952d042521d62dd865690e7192c10f487188b64f52437c2c904fd0eee1dd84288cbf3d8432f8f6490db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x555c1a640bb81762e840f48ad0817707c40f540078e2e02ec2e6800693e7453c7a7903e8aaf508c2ab49f1a46a032a4f7c5871ce5031602b80c493db0e7c1c28eac93d7011c92849e993d20e441d48eb0899f11142678e5293d347cc1c98eca93cf47e4759839523c5279615391d087671b6c1d949e39642114458f49e19a7a0da24efce53025e3dea4eec3a51ca5276e2c592a2939f193469941ff80aa07fa10cc57b043122b623d837e902f0e7c1ce8e528dff22b44e7467d8d8619f2349c6930dfd056e40b815a80c708140318024936b02c44da4987930e0a341538e788b930664a1184cc8b8b0b641738b8889af17242e240d19e2e03441508efe8123135c048497592ea0f648e249d593aa397a4ecce490752417a4eac3a921ad274e3ef885502a919562bb946d0caa4b324e8c9d113b1155e1b782328aab1554842855d210d15562ad85570aaa42224e8c9d113aa0e4c4e949d9934a276440e907e93b3111414a8e75072a445a4ebc53906d12756a5a8eca93a741a48f98295223127461c883a9088a39b414a8eb0903b0a548984445888a0ea41c88e4a8d473b2c71c82ab1ca508fe1c883a91d5208fc70b431583920cd418a820704821f7a25bcbe7096e2fd22f7c5ef0d4514be297881c8def14bc37b81e714b125460ef89508def14bc40e8ac287bb1bdc1ee8f2e939f3a8c74d83d91c29254e47b85e6903b07bc40e45e792a6179a4e6cde31515272e8aa829521d527267638e75052a394224bc4972631235e46b8854938f173c36949bb8eca26ec910833f07552716032848d024d270e24881569383066c06a495b8532256a33ec5cf0d8219f210ac1cd04291d969f186ce83ab0f7c0ea46ad8e361d92104c2090d591a36309868c8c63115431847db897e1f6a10ac1bf0429228622a88a08ec3078c3b049bf854244f24ddc6cf16fa488242cc85927c9040e0058bfa81f7040c07d802481cf09fc073827c936354dca49457d826204d471a408d8afa0234afe46e985da5652367c6e9136226ec3678f7093770a7414d8f7e8dd31ba446fc8df208a0aa47b74927924e549c14e82a12095249ea938927207526de0f794c2936b216418949b1853e0a641508fc8935f027457949439286458a479c22525b9232610e82d2914b087411948a3919209ea302c6051cb2533c7bc4127935e13cc093431baa9628ac529831b1469049e0328403024d17b64da88a2824f01942b88369001a4a0c4d78253024e1c6c2f685db11c623cc13f853c8bdb01942b880110b9e2292093c0650ae2345494189af04a613c4471812703ee054c08d898b0a79049e032857104a626bc1b4800d09e2238c33785db2a820fbc0048d1504960bd411089b1085e17b409393c305020df49db937c8bdb26dc1bf85ec936f255c224854893630bd4032857104a626bc9418369001a13c41f78009049626c4471866f0bb655041bf86070a7a117c140842d03964df24d8c48124b9178e2f185e5153926be03289b700ca26bc4d882530c0d229611688a4936f100c99b49b587460e9474a49b1891e01920b5c16b012918167e18605209917ae21484270bd60dfa4d7c3f908c526b695395b10b9526ae7088e0f0556388a4d4c1f7119126968f88ec693370bd492e8ad88c2f1e0430b918a8863111c218844914e12666165830704e525ce060842a92a70cfc13d43bb804a03041dd49319faa0a4c88848f98b16509a46cc3871cd922de063927c915f06544a948ab8d661aec24c4867a42642bca218ec6852340b48278291210d135629084d52c051d9e01780391c4917ee0248864861b028c053802486170dbc92e943685ab14dc16a82f4834f072c0e181a683374b149ea40658456066c116819909e601920ccc93103320c2c1ce83a91d390c2e0cc91cd073e3af2032c253049608ac4cc819b045a542c4cd80b101aa13bc290866f00ca17ec43388b70cd6193c0b7406584a6092c1158999033608b4a8584ef0a92238c33785230a42035412a840b133602c49ea822108be255c04e830b05ea262c1868c8b258e215403288af121612dc589832716550c2e1768973083a106c45582c905960c2c3b381da9157164c09388aa91870cfc06a4471966e23620eed3d509de238a0cdc97b045a08ac125819b04a63a44238899901620954498819911f20a9c4d284fd07e612440ee82f7118523e64988199133619bc2fd88f892f3445418c83271575230e152897881ab2c1c58780d4917b22f425f84b1151d11c6238897b133208ac129824b0b7a26a49ea92c509fa08b416b8e911166255c3ff845303de230a4d4c25308e208b427e897b133208ac748819b1166255c22988f9854e2692238c999045a25ec115825308e20bd449888e327aa2b6492e8485266e181a238c99911c64f544bd822b0496094c12a82ed08e203fc963878488e3140c238827d266e23e2455c26506fd030606088aa934f2c4418f8b8c93331b0c2788998934b482c8e883a11d81266611689a10bb208ac129933712622664a4782a71d21268e431845e934317644cfc4f108c5230e58688c301724c542f28b41063e2bca4cdcc2104260e7c1ce8c3c92e725cc15394ac933347441cf8ec0922b361c48a48f991f254720ccc3a5072e0e8c750418f8332063c0ed44bb8b0a12ea4cbc0c71815264e30c93e48617076c185891c883f) (ReplayFast.packedGroup 6 0x222c116887b048a08bc60f8299183121ee43d8c20848b30844458567007608bc91187710f8222841228843184221ec60049978ace00ec91188cf8ee21f0442148a19842094c43d8c42911708bc6108c0b10f70e7c1094879932e3382122c097048a31323f0c4350d0518de0f18c2684c3179413045038b9e176405885030c6e12ec05885cf0ad208b444894048c6f17642b49283112a1be40e984f1090212acb02821315b2049ca0e45038ad24a0c44a87e10c6e140c1168587111613c443c45038fc222aa0d2c1a51df90f4646783d507b205cc79d88a1034b06942478ee4834b0aac2468f6882e7233c1ea8173114206948ef84911faa0a94128918c834b233c1ea817311420944153918c82e7233c1e8848d02e6482c450848f05563fc20b9c8a1136e1234247848102d2483c24683cd053e45fc91f853908ca03b42468e03008a0a9494391b3034a31b4055827f0502020c0b9887b065e148c28149b7936e22842478251054e3f124dbc2ab114125d629d8a629143233c1ea905f119e0f6477e848f091a3dec84382a92479047650184812aea228408e846292a337e492e827e899f133c83f48cf919e3d442de8975091e3fa44678f510b7a26dc4ba48cf879a233c53391c512a23fa48fc8dc920e229bc1cf8eb524b202140418147053e4592537c1a5054a467a533c8cf238a0f348fc8dc9073e280c75a4951834225448fc839f1c123ad24a8c53b1d6a0e7c8fc48cf919e2542531c215279926de24691ff055641c2467d071079a2e444674951891e3fa2467c2ab23fd156e058855a842b091410a453b848a14ea15bc245056d1bde020937e8b1b1bd42c641eb86be07aa0b8c171119d14be37b85170a5d07960f289508a2706541228512922b07c44db42d599f60b52061c86301851a362b5868c915f010c45744af87ce24520b7c33f02dd12b625684ae94a70f649f048738e361a0c482887294a306cc98c4a3581fe180a254c2f30d01077e0ef81e103c6285a1bec4ab0952163c1be420b9fde082c83a4a2b94561c4c3848bd894572e8c3828ba6941b0aac8ef4a0b89e218e20b4cffb02d23f641cf839d145505a647f83f702d208bc71e8ff5074a3fea504d5d7087123fe47f8463266e3fd247fc1690ada0da4004822f1c7a23fc8008a0b14123f8a505c58706fe35fc3268127280523fe0b4856d06d2002c0048f7f1a163ba465a8a0b1fc6161c1bf94650b3e1034326871b28ce136c3b488ff24962832505c169045e38f4504c3931ff505a665a8fff141638f45048ee914a20fec231845f146a047600883fb008201744f0937f083a04740fb87eb02d2252a504ca0914a33fd47ff83a31ff528265058e3d1efe3ffc36e900128ce1da49258a09146b3f8c1c88ffa945b08ac29447c38f861f5a505ca0b1ffd06460448011007a141450187df032128ae71e822f1ffd284eaec87d6941b50d47f64a0b87523fea504c3c71fda281e1fb9452940b0a1c01344bb8ad254042cf84bb0cdd280e6578e0900ae01640c8425782460b32122c251012e123c12b8097091e09142488a03004e0a346bc4a03812e123c1228295054e34da465c8cb118128068a6848322a9269e10e896a915715bc455489f83e603fc179815510eb07cc008832d25ee4b8c05387de909b1df42d445838b6613e420d85828e773a2c14a8e668e73094c367455b8b7e4b6a1eec3dd113d152e4d3832506322c2229ec097046a0962263c16d28da0662252c84d094d0d4e0e181d102a9082e15291a282ef152c43a82d2804f05dc89c802722560e8c89a41ab84a648820bbc027225608bc73c83a5226901c61a9803703fa01f404f87390e761c7c1058070804f40c401387710f8205dc88981ab02ee444c29e913b004e1da492584c71e22514c2529122898f05dc889853d2276009c3b4924b049242f4263912307aa49aca2044c782ee444c252c45f082a44d41c2911a82ef280488d83c72246009c3b492490ab63c441fd8045049242f496182f7010214f489d85a324a6492c6a6846308be103420d83b5098e13cc27885230a421de44a584a502ed28062ad8f110f8e441489c455b8a7a44ec013876924960fdc2ad8e791a36514c89c9123078e44722adc0270ed2492c29e913b28a6448c1e39125223514f601387690a7a280c84a86dd1cf20134818802d049642f412a8f1113d63e94892911b078e448c1a98a012af514f6889853d227208bc73c839f226914f61ce913483570f3428a4027a062009c78894672276320c88989eb04a614f2013c027227240c43e38c832225009e818855b1a9a320c65e945928d606ac8898e79004e3c447d283fb0a76085403b4a03844a44e41118e79072a446c1e1c3c306dd280606b8481225d0d6e2018894842b099402b8009042a06541ad49b193623b2c752839d1d8d26c64d8839f0742484a4d8d1df0752476a4b3d33708c645ba49bc96705ce0b94553468f81621c5c2cd859d0d1d21264d88ba08c5718ac44c46ef8dca212235ec1cd0ddd1ad635e86b508b624da4ffc70f0ccd27f652a8b4d174a2e8c2e68abc93f70fec5c849f98a1614245e249f7806650a4a35458d83a21632330d00b0cc6198484349f58dea513c21640bf86aa02fa450c6552ae9226e40481b72639173605985e511410b3ea7082cf0c26154211ec5a5047907ae473889a83d3)) (q (ReplayFast.packedGroup 6 0x12046f595cb054a1fa46bd87d1049a1f922bcc0051c160f5cae687d70ee6092c67f92691a610dce0028e0b05721b746d08cff06e637442bc83cd080231d4ae6924b0ff115e615c80051c16233c47f8e050dba15e247fc58708c635fc118943128050dce46780051c160ae436e8da12be20dcc70248cfab8a36f40028e0b05721b741c38da08fcb57746984005800a33fa02ac3eb11d1001602a80051b421f2e1cf8dfa830b0f54ae8400580aa00b42b0818518ea396c15c87c71c0a1434284850b24961f941ca8dbd078e37442d183b5000a11b4ae9418580aa06146de83ad872637ea0c2c2b90a1a0f1c1d68dd080ab312402a82b9030a0fdc6d04185830a31d4467818528ce31d202acc492b8a312402a85799b420dce1ce8dfa80ab061463a80330ac20ae468d8e0511fe37441e38dbd00aa088c68e40558af21434285805524461f2c1b948ff830a31d4358c50d075b284ca1a4185830a368415c83fb12ea23fc15295ce830b0ae40c28dd101120fac358928d1af60a940b441858a1a14242d183d5075a06143eb47eb89b62e7a1f7c509173e141c26d8ba0814f14ec05383ee88470dfc21187ea940707b4acb49ed9f960e447ea46af802201d403986ae939b004420e805d0d5d24f6913893d073a27b249ec93d07260e44750493d927a46ea09fc06f03ce201c404874f246604fc0db8776938f226496846378e0a2fa22a9c70f0aa618da14bcab5003b0a5c00e81690526009a00ec295003926de2b0855d20890546111836b00ed04760a8811c8fc305443f0414782a2051a2c1c1510b0506460a881909157054445549a982a2280a25dc151097518360a8860c8a23054428846b582a21ad2252c151094922b60a888ac91470544451499982a2266246bc15111ad263e0a889c6811b0544046494b82a2252a457c151115d13560a884d4831f05440c7496d82a2263a20fc151083d12be0a884ae8d570544355493982a225b248ec151123924260a8893889f3054427c45b382a216ca0c9c151032516c60a885b081bb054406e486d82a221b2438c15110e11f8e0a887e28de3054437846d382a21b4a108c151042100860a8802088f7054423d44f782a213da24fc151093d12660a8849888d30544234445b82a2116a3f5c1510fd510de0a88436886b054421a440982a210221d5c15107550cc60a883308583054416042bd82a20af2139c15104e5076e0a881da9203115caad48db8752527a461c287053e3e847ca83871f2d2286143829f1f41222e150816890f31584911928f08f11dde0f393708dfb07dc742815702b21a442478119229e0e841c491772846456a2bec57d2a0d0ecea3a859908a20eca37cc1e103c62952379c2d915591bae17295fa8d7b1a0c2ce86268d5f05440f986ae8d7707dc40d462988aa10ec53045bf91aa340c26b413d80de04f2168c00d04ea0b42219c415086508e62b782050c2655342a886b30d7608e21f7c01111b50d060a886c30ad60fbc1a08f3c87df08bc246877707fa17441f7857f8c5a22621f7c56b0b3e161c2664341aa8219bc2d582bd1afd0cfe1d491ca850b15fc1428393070a3a32142d183073e3a3a0b3c31b1f720d047e2856d02ce0d047e28ed7050a3dc41228fc728ce0fbc19f8fbe87df0c6c7dc8769249609147e383ef1f760f1c5038fbc87df0e4c7e14341868238b41d48fc286833dc418d8fb9048a3f1c1a083cd07de3efc2f883ed080a3ef43148ed687df0d0418d83f71f710d061a08fbb07223f0a1a0c31b1f720d0468a85350dee509c516846286833efc1d18fc2867f0e947e1431b863638b419f822f1f8909161228fc5068238b41f78fc51c5a0e547dd848d0902049c203c30b04650fbe1d08fb8868309147e2835b1f720cfe1ce8fc2848b08bc1228fb91c5a0c6e1cf8fc2850b08bc71642838a060fba122c22f1c5a091411686ce848b05447e18393074a3eec7df858707f235fc33686731201084e023875883a70a64142829b1ed907360e6832b064a2dfa0e6cb01064e2c120e2c151135231ca0a9c661225a40fa074c07300ea16fa031c0e900c505460a88153080e0834119888b02a6054412281d3067e1bac0e283410df21a0c240848d0956084c0aa8ad909de13c468a8c730a720a0c445831b02a61bcc0e6823b0d9d0c6e122848f02a60544a0f8153048a074c0e286f9090213cc255821302aa2b620a9c8a10636054c1158c4682a705440a98e0286370c6c35e824502a2123c1558caa8d7b08ac18d81530d7a0aac60246bd9a5a305209dd3af02750c6e1158c0b02a233c40a9c3a904250546116888b02a609140a88c87091a0aac6b64151845e074c0e28151048a1bac1a086f9091a19fc55a4153848a054c18d8ce119ee0fe4129846309e6332428188c2863710bc0a9822f136e091419f8c5119ee21e41298cc90a060c6c24786bc82a7054c122856d067e0d041168cc509de0da4941800d18f20a2413d8cc082a708bc0a9824519c2075e1fb846282a7075c37e842f087210a44db842f048a074c0e286f918a221e41ef848f09020fb41098153095624224dbc1a90489228624682449117123c12241df83be51a44e6402580e601d4012487b82f220e2122c24510f6222c61e8cf1114232ac696822b1a960a1c6b348a19116091467882ab1c06350c1498d4a911730841ce8212848b) (ReplayFast.packedGroup 6 0x1b441b382c309f60ebc5f99301104d0b0e28485070a1a0ce41618bdc875f1424283833901a61b7c36885f917dd0d9e03280df0ab20e741d68dc68673138c17d4301823a037c032803519360b8c65842fd873a372a17dc46304090be627e800105f21b0c2b785bd00ca037c30e80d30dbe1b5c28486d10a0e139c5e58bf307ae1aa4427882b17de3dd42f9839d1b8d0be6a9084e70587081403280df0a12141c5e583d707c2373420a8db7070a37d215dc79101b508160008205092211d2102c001040a120c15d420581be019400095cb0e5a1efc42182fb0ade1b0c10283d71eea0be2102c515060106e6284850717962cb404e8a7680cb00bc03241318b1208146bf83e90b5a18ac136407da8621a0a032c46701be000428685090372366c1fe82c31b0a01f479e80650b42355c1da87d31b221fd41a08d970cc600042858507092213140988c9085870004361856f1ee90ae61f3841500ba0ae20dcc0df03720bf41618cd085fb119c1f3845e85871ac46c241b988ce037c000850d1b2212442418c911b1a572c3f387e90e4a1f44a1a8d85082a36041c883930ac606e46cb4245890e0aea113c4931b0106e6686822918450596249800081bf037c627811d8922000206dc60b01b6369206fc0df18c600bc62f82c305f9037e0178c5f007200041718c710682089a017c48d000100162d582bc8003059400080df189e00141558c52800300bc24080df005e00043e38005023a0d9c06f800507520ce208ec001005e0fec3e381b91bca378461a83911a2a36a429a811d284d06e606f8001005e0fec3e3800508e61f9c3f981b9135204a419c824506cf32b41558cf28673329c1558cec848b142c283865d098906e600280df180e0aac60640ab815605140a5846881bf123c017c02f19a2001401781b901bd08c604480870af106e62428005005e06e46b982a719a106e6118802f037232440028d8d08e61fa43e882471a46577419c8d84837300bc9328004805f08c40dc8001075e0ef461c802f06ce0e241d08dad077e37ba017cc39005e09146fa82e30672371a1f7c39f070a30fc61484150b0e024410843bd875e06e400083bd073e30b41ce8c3f070a30a41dfc41513de024422e852300410ef61cf8245188a0b8c01d8c0c875f08c40dc8001135214ec0c88367073a0ebc1178dca875f14ec12283af19620b8c01d8c7a875f091401c82e3045e38021b3c2451bea329c6e3803905c50646282819109e6106422e423182ca08c462f42c398d60e74637839f0586300a171c18524ea5292118c1650462314a161c3852be23182118c165000a0a8462d8c6b073e0e74601823118dd089e637839d18d506e60008165048a00141e683ff07ce31c462f8c63030a1f4c925872d0f764984627847318cd00060028227000a091417d816505fa0c04161803b0a1211cc9828001079a0aac17c95c308e905960b28005048a0bec18081b905870aec155848508e906e60dc822788ce123c23a82ab060106e601a87f882cb00141d7855d02ca00d41f09305075a06e46e283e71bc2089c26d8462844f14342848bc1070a10546d441b982ca00141d7855d07c20eb40dc8227090a326a113c3e70f9610542428c97070a329a0dcc005075e05940dc86a70aba0f8415583ad19ba142428383e709a61f2c5e5841509e62c745e68227073a0e1c6d6422781a61b7c3b783ee83730f84284850703720f9c2698bd109e22f2a0dcc55d05560eb466e416582ca12044674165919e214c0028165091e326c1558cdc82cb233c1d780050a16141c1f283c702ca06e426d845d077e089c5e3850b0a0e139447f422788ba0ef4af295750586123c65388cd094a0d9c32141b987ca142428581b913f22f8453985c7013a2f9427f8b2683730f941e382270a120f941e381b92aea2b3c50f84f3013a2a42113c22708e61fbc3b9848f0586519c63d42c3855633b466b83930722303468d8cf2844f36a4247856319423784689812f026230d41138d5e82cb1f2439684730fca0aac0b241b9a7ea14242838b832bca2fc4aba8ae1098636b40dc87cd0f921dcc396946708e6339a0dcc2e3098606bc0dc86d10ac620ec16183950ea123fe5f585c717cd233e0028cd1075e576c6c682ab090a3242071c3910726038c6cb4853800a0ebc28694350fae1dcc429946719a1214e28694350fa61cb423987d70ee6519c3f247f987c24c122b1c50d0a16529a1d7c2451bea09142b18d9b075e36dc4298c45072238042b687f890a709141d783931b6d0ebe12285631b360f1c6e683af188a33e41228005054208ac6b447f9848a158c6cd83f71a290ebe03e82450ac6366c002850d0a121fe41d787d30e5a379a3fcc245075238042b68005079a4a0c67c82ab1961158e12280050ac637d41ce83ad1c0237341c28db72be20e7c62247e58902339a3e5c50d0a12142caef8bbe8af3348caee8d84875b0f5c4c895cc848b00141d6824504a615e43e58065054235423e5c005075a0914153857999a233b41ce839f19e608bc606424584a615c4941824519960aa463d4245854e0aac12243ad84a60ff418082a710a50dce38d820e849b14ec2944005800a382c12695c68573117429985210fc509361268da106e61f2c624424d849a374415c83c71b7a0dcc1d68c48849b001470582b90af236844f5816919fe))) (q (q (ReplayFast.packedGroup 6 0x1da43b8871f0e96026407a4393a2d20f1c8b041d9877a3ea40ec8fb504a60eb4246816883b30e4c1de8fa903b23b5424683af02d107661f48faf077a3ea41fb81d887270fa47d783bd1f520fdc3e3822f091a3b547b78e2b02d23ec42b2946b0ed2492c39c8fb528a63eb41e383931f550ef61de8e2b073e3ec21dec3bd07dd1066002862f11c51006129850287d310bc1f48401045e38aa200c3a51f610fbe1178fb287d33ecc7d783a31f610ef61ce8fb0876b004429a853f134d07667d98f6f03b251643b4924b28a63eb47d883c707223eaa1d7c251075b187436740d381a6241a1b3c66d0b62000a1a6c34d040225221a6ce4527de389219ccabf05b62dda17ec2fd16220ce4175836715190ce617e8339163e2c444f1929286732c441a682fc8647221496842fd96220bf45908a2f11da23c419193fb12020c5c19c854a86470bf459184bf06462a3217ecb2116462c7c51783ad05fa2a34037845516221c4c16b932701662bd21d6caf505fa2a34037845516221c4c0598749264e165c16f890516050bf617e8b10870f117cabb437d8966568a1b3c32305ce2c8a1a6c2e716421c3c51784110f621ecc41e882b08aa54ac2cc86db0cce13c43118b2486472c8417e8b1f0646203c3db8a2f0e2656642a5831711da23c419cc74515e90c8e51792bb163d0bf61a88b0305b20bf2180ce07090a14a217ed577085e2c8451784110f6a1ecc3a3882b15ea1ff41a6806707520bcc37e4183837e060a17dc3e508590be608c811706190b8e4f88d40858728d492c42bb85760e7c1ce8ec8857747741d48ea284f3205c4ec425d8dda1934456424f8eba3d1c1c98e1e848b3c4c1ce8f1c846342047a791d884530fdc24a4227816a1d82048c43313de10540048015024a11740488523127102ae02180ab12990856016956e840b293c229868684030a7c44541cf83ee13620dec77508f106ee54a82e71515032e06581b9a46a568a0d7c41b06f1067eaaf870b096a073a000c0010bdd065600092188317000410041858002493a0b2c0012c0d04c60008762823b00040de40f780021cca071c0010dc1034e35f86b704e5019602c93cc80ab08bc0b6403586fa0dea017c2ef0bcd000e2b5845b0aa10006032802f01a637d412e8003006a000406f84910906329c02a8039082a0b8c6e34055800600d42c386412bc5000e001802f1b5900d60328035005e0e846f74035806a00bc61c403580ca03dc2ac802f19da00ec6ca802f006a09740018dad00aa371caee818501c503de0178dee80cb00bc0008d910ae600bc01a825d247e3642017c02f073e01940b28c0c80cb0594032811d01ee0a7c60d40f7823a03dc0b2822d187d03de1ce802e81130044098803d01ed0156044805482cb059401a818b01120154117802f073a0c8a0c5c22f006a01940178039073a372c1718bfe82cb000c08e8c29005e0e741178db2823b0e7c017c003006a00040178d8113f609e207bc7df24b213cc4e6845c805f00bc07b8c2300ca08ac08e8cd081ef00bc03280010752365c66880f70cee047614f8d5681ef037c0004065806a000408e806508ea27ec6484065823a00d40008065032a03dc04480870206052c0b2823119a2355c6c28d230fae164496182f7050e37c469f40f7806a06540dc4065823a06bc01a80650022067c0dd818b004203da0ddc11d00ca00d40cf81b9a6a600d4000848d07fe119a0cfc0350002020c04284d90efa122c24682311b1a0aec69f4065806a0194051810280cb00040cf849308ce00d4021800109161d644a68d8d1a7e0aec032419f835e00d40cf80b1115d06be00182270001047608e8483000104760018035023a325c0d7813103720e7465641b988ea000c64b85872be22ff463d8c9b1c0e00ec1718d7f196106be08e839f180d04c602e8cae81bf15acac940db80222152001c00301b6037c1c38dee81c737d41278d2881bf0e14001c00301c63642002c0050d8a037c0588860800b367c337800481bf22ac35982bc800b21842b58d7f000a154206dc22f0006036c6c883931845036e1c483851871034e12a803480cb00d41e6840107d6366cae88d848007000c0008573006a48fc1224003806a000403280030ae648fc12e400380ca000c6c84065800601943f387250ac600bc68683930722308c1148d9680cb000cae58391023a00d464884750f8e32b2001c38500061eec3e280648007142428580d32b96036c236846b000614b49408389079a00d46538c391a8e010c15b853b042a0822069c7e70e4a01962b18389070e30e468b82291bdd00d600080df00ca081408e8035035e034c0dc81bb194e572c1c387e70e5a37bc39287bf0ac6210c68b81311be906ee0d780d3070a01920dcc1af01a600042418065070a37820d7c205006a06e429183e70a421054048853300421f8a069cdad0372136c0328035040a0f9c0dc8523073a0fbc15c8db301be000406983e1068236da01ac1b909b6037c032803501a60f5c1f08dcd00020d0417e40d38586019406986df0a1206bc0dd86d1179a29941ce839f260d0b0e27781b8806b037c03280350002371c17183ad1bea15641a08dee837306e417d820505860ff418041b9840a0ce417c80df07ce06e2161c20505860ff419c82f90e560002161c5090a0e0be419c8b2d01be05fc000861d0dae) (ReplayFast.packedGroup 6 0x14b400781990b92523c11292dd1566124422382d7124e0a841298f6a801f117c16b800f04da002401f84630a1a166c38d859d0c4e17a4004803f05ae1c6c023800d0922500c327825d0bce1422136c52d02020b5c01f804700860024299853f04da1244068426d8012011c01f81010a66118c16b826d0466152e49e8485061509b666784f104d914fe231845f007e011c0058415127a333c4994533956a121492e85c88a5b040406c85150c9e0b5c29684630922500a296c1010a2a0b5c01f8047001214b496e85c88a5b08940cc4515abf61bac379450d90e608ca285ca9505ca2c62284c3ef28f9141e1458eea8a07193c2ce82c089a70fbc48f44c5898a00ec0198f34898b25dc82c414b828a052c0ed40658286019217dc01108c20bec231403191ce3bc40188f72896b07b424c44a78c9e220a252c62d10c60af2031d2dd00c6531a24fcad9009510f63148bc3087a29a224cc7092816263224ac3a9123111de0b093c8886b49c497f44218456123c207c48d0d9d06c603981b087630ec443584290bd611dc43143fd8a2209621fcd2030a990f4e1798c728797059ca9d829f0512407a17dc0c105f50f1e0ab80b1040600f430143b180da0d4a1c7c3cd19710dd6a83857d127d0a0e1ae842a8363183442a41a9823651ba0c8c2251a8904ae48a84a11629028636086b9014204ac2b4849882571b2436189a1018e123c36740c78096550c44b83a322a1028636480b10cfa1b0435c84350ad21b2405886c30dce263a044c1b102563462038c29d053605a2025c08900e210140254089a29e02840d44071809602440448247228240fc10380711d0a031c02e819100ee0a9446b81d883230f340388e85008227ca063d17722b60e348b683f71205022604480a180960f341fb89f281133c6c862916d012245dc0448253228201ec81f803328b2012c3b883cd0e7a02841cc928503b1022681f809122ee45b48628f1b081e45e2025c0711d0a012c68a914f0352117c04480c722f2024448184150d0a458a044c04b00e23a1468a914f0352117c117804b00e23a1468a914f032210340d49177120610548b1808922f2095412582531e3643148a09441107e1f5c17b873f10f6152a044c04b00e23a1468a914f035240fc2d187c3076250d403c80891e3506a6937916c832300ec81f40c786be01c474285bd07aa373ca6b819122c50246936807180e20f1c8bb81a9229e02441cd916c81230f1c8bb8071207e453c2b3802d04aa45e4008924d0ee20e243e0915b0b0e0ffc04894a522c501c61ba8253078e45dc112909b018e45b4038839b0506453a063c3c722ee0dd481f80c7229e320c3b4877124921cf44ac80c7229e094c8a080b10496431478d804b092a20e41e5817922c60ff42d382f70a950dd681f8f1b00520f1c8bb804b22f215841e99467013e45b41ef88b7285a0e3c862916322b6081c2dc85870aa2167c1ba842109f2091c40f43d3a9ae27ca1e5c5870b3e004420a89ef13b61184af1801306e60f2c15e40c787f20a5a04fc3f7052d01c678d903f22da0e6c8a780c7009a458c1e9809f00e21cf40ec8771249a1594249917a892b161c8a78f1b079a0f5c0489162878f165c0339585092a45e423c909b00960e541d083c722b6453c8b195b7247e103478d943500521f0c81f44958c4212548b6804b018e092c129903f218a4504ab2839b054a0f344624495a07e4a244f581d904a60a948a043c7872a0e848ad83c7229d11e6106879687cb0f9414b447388e6258223ac56122a511cea1188d0832f1cec722418d831a065c0ed403780761d9a015c039006e00aa200c1f7171d0afe55e8ad7057e2b3a14bc29708c61c6c2b6822d06d2003c2cd86270a8e10042b68369001e268a200c401052e118c38d856d06d20024116867f04ba34549418941088600342f389ac880315b414b859b08c613cc2008369001e1f1c31984f9057a221419a825888db2b7c2588ae888cf1c3c3848bf888132bac0378a80852f118c2b69271141608b42b6859f0b124a0c1b4800b08c6003c35d858529b6333c006840912560a5a204c6cf08c6148423344018ada0da423684190012345494184012ad61024667847328461934a01846288e7003423194030c9e09fc2e5800d04fe56ca07ac2ab040203d2236c99f11c500d620e8034834b0f7c0d2446b8892111c541446984f6264c13f446784e60c1c24f445da62621bc46a4433854a0a9c0b443fb9a2a14d4a1343ef854228121f4cc572419049625584a7024a51921dec32926410eb676f8fcf07c23fca1c9c393075a3bb41fd8b9104a21b3a1d6c1d9091a0aac07a43938902025c11786dd03b20eb41e68d150ae603d4155904107260f1c81b839100950eb624683ac875f15844fb43ad87ee0eb407a8223045e07641d782ab20790ebe3408d15009615741aa8601055641040a99003136615ec1c89037078e495c81c840d0b461f54a1a43ad8dba076424680f50556410a1c9d04320720f6477640f587ee076482280f5075a46041d78e8b07263c84152825122890e4e68a804b208a519c3b4924b077a514c1c943bd872245fa1d7d17b01ea0ea48bf43ad87ee03d48bf88951d160ea48bd40f587ee0764240917b22ea03d439c918081eb035c1aa8d1b1d1604bc3e38f21208a00dc0fe89b7044a427402694572ae6)) (q (ReplayFast.packedGroup 6 0x16cc960862b255210645644367845a00ec025839f0ace0924246878d12c622048609153206a106c4ed83dd28ae117c8a487690eda0f3405492490e4234bc5454003845a08bc058859b068219b433985670ad60b041b38003048612344bc878c8bc708bc2b3822d0b2e2b942f1804b00760e942978ac3116a2a8a2f1c59b044a19b4116856b0bc6047e334899d059e072408f85b326fa33d22f1c56704d1167e2f18e3e8b0700ec093804a8acf08bc11689c28abf27fc4208c268833209492143e592562ad21edc1ed03c628ca015c02b1ee5071e71782931cd500ee2f983db052e258c2b383db0be60f9414b8e7d08323a242af85870b06397422f8e45081a105401d9223038e3a022b3c3db0be60a5c06f896287cb17cc20c8e8907b60a5c73e83d507ca3a021edc04b1d0615ac1ed859f0b0e0e2c73f43db8be610641ed8e830122159a2f9c4750c42384c73e83410be63a22313c0330cb50f6e7418e8907b6123473e462187fe3a0c2b3c5671cf918367a78e4487cb0f94305c3e70c0320dc4b145f3932e39122b3c397009511d62468e8b091e07641558e4487bb159c23a43cf87ba4a6c1e7451f83de114c28f889b0fb5174e36686d50bf111b623684bf0ba5160683a8e4f075241da101c0ff0405128e38b868f1111024e32285810945022e0458093085917be7ee8ff1072a38d2211c021084517b6a13878310d917ae2f588d91ced17ae1c483a1223114f607f850e878f03fc0f992e3078d0c5636388930629047608e87a688771ed42a68747277104c6954853d04bd033e067923302610b7e22a843b14ae286c16f8a488b8b1714229845515c917165118451144116e634a8699138d16b684485ad04564604247829f02d116b611791e1242a0e7490b45a38ac255e2096c12d0e9916561898595136906360c6826489a708b447942c381421b2a12ec32b0585093648f84d32905007600e824d05420972260cecf05463c02041c1e1013a020a1e7c95d0d3e46841e7918e839f1e0c49d81ce88df4ceca22885c85f31cd49af825e85871c1c52893da81470be4008846f007a028c054822b05850be607f934101fe0be443a84c085f313cc17c81f301fe1ba45bc8bb5172650ec27f8bb685f30bcc23780ff03e6004417c815488df13fc27985b90b8a13cc2d185b9176e139c5d783170b5a0b5c279943b08de4f2c5da8ba90f4e381c3d58465299517161768b788b73168c18b84f301fe07cc27f84e709fa2edc5d78ba102aa046c5bc85b9113e2e4c9e5879f108e503c5d945b996f22edc5da943b0b5b0cb45c945a788c623f22d1c0ff0f0a069c0ce86af258d14ce29982d28b4307c40f78a5c8b2325c416c82e71715162e2f28d048b130e74025458587de1f3a23bc31f08ed090e34d8242887f0cac21f43af87b20eba0f5c64b0fc101c603888de806307ac01844678e26119a0d7c58b035d0ed63638cfa842b00ec10a42d180360b4211fc2ed07690116022823e8a0f0c5c4e044b787de272a240c56b0d69093e127882888f32fb425b441193d2269219bc0b110b10afe21785ec84f309e43d1426b840e235a12ec28b05463db2126c169004e0a2400e4017802e0fbc2838f00844f230c3d2417391d656020a3c163263104be1438f8281771c1c9fc400182e604bc56b8abd028e0c7455c8a9b062e000405d8ad115a622ec45f95bd0e8a28620a3cabd00022b44569935b1431000655e84f3028e2af40b9812f15ae2b4c16b822709e60bf4194824d00024d3c54d424d957a04bc56b84f305fa0ca438d82d702e62b4c31d86db0ede165c33d861d04b9000655e812f15ae0b5c27982fd0652286456984110f5a0cdc382824d0002097626d82be849b2af40978ad709e60bf41948a1915a607b40b981e91535089e50c8ad3157a10443d9882b0f6220f40b9812f15ae2b542cc952b0db61c0a0b9cad308aa2862097cabd025e13fc0a3ca1915a6115417e8325265a1ecc41587ad25521ed43a387131536179439a84d108f21ff2097c4f111ea2af416b894e824f04bc0ec40918fba0a5c68d826b286600240ab809109e213ccab68481091a136c17e81c314f21b9ca11842b087a0dd455e8ad7143217fc5678acd044e2b2a048c7dd28660a5c0488673266e2352048c48d0fba346ca1981570cfe083c32788a70a2a0242043c25d0cf502162b882532506123409386ce8107171c31b40778a0a08bc12a807701064964043822b20c245948be9151218e05cc64182fd0ed21db4924872104a234bc8a14083a4b20214041942f1a3616140a3822b009645bc1c5915c828f346ca17803d13c21bdc2c4824d12cd01de2c8803d24b250bc03b8975010602140a381d900960e7412882a52279161601e85848b2300f45c89259285e01dc4ba8083010a051c1c9804b074623522c4d2590dee020c04281468b0b25d41c9814700ed15f61d1804a8af3123c0ec456d84a2108218dc29f05320c6a2b1c2a305423df22aeca4b08a229322acc45317650d6605988232b46165c1ac88028a9b02cc0f687132b3207a43d6859706b34aa41ac823284c317943a08747255220bc13085f9041a1e5229fd49105ca0b9c5754533a5d2194c6cc450d8b8a1432296c52d05ce2cfa296cb3905ba2d5a286cb7b05ba2ee2136cba308aa2952021cba1035a2e7a007c2d7007e011c02180090202) (q (ReplayFast.packedGroup 6 0x2cc21d834881c71a240b180b301c606543c782b50e6912960088ad928e21ee4256449991b63a9c1c88ebc89031574229845517090216ae4836501090a3e279933683a70f2c0e981d9054a0a3c80e4477865606b2222c011003600544e940f581ea0762220c5650b4510b64888ff082170bcc2478157045e1f72084c10902161cba20cc3cd00ed105e56e94348827243483a43e596ea556c5c043098612076a1eec923073e065a1ebc33501aa059a1dcca9901e62bca1bac2ef11910d9e1b7893c86830cbc349433f864e4c8219cc837127902e65e980b917450ba6aab85f485bf0ca40b942cf800203cc17e42c7920a193c001940285830f44a4e42bd888a133a154c5c702e509ae037851e8077123c016d059005a434c123918700760a947e7403b805a434c123918720b212444f2402d805a473c01d8253230d00ee01691cf138a452c14c9058805b416401d9187058200b4135403b855241642b082511e6a131495b402d805a3cd415e905900760b0614c914a807700ec0168f3504a2461c82c82c123a2000c8e68cbd0ed248e411090a528860ac43be828d22150b060168f3504a2461c1539058805b416401682a90ac24ada01dcfcf00764734160833f1d3900ee82c803b05564742160c22b0582416215ec251230d0aa615491d10922416415e82c1a2960a7c7e742bd8552474400191cd23960ea413542a985ee41641548fcf057a442c16093c705620b1c852822b1d3a515c3b49239288608b48e642c1a0b20a848a542bd852a4162154c2ab20b109ae1158e9c8163255429f80b1126e2064512424d823e22f40254243866a035430b4209920608bc4b141f5882e117a050c0a103ea0f5c10440a18142153a0efc1df1e2607d61038e1283bf077c1eb83e103ea02842a782099d02081e1cf804a83eb0f3478c9167106e21fa0efc3cd03be3c64300916683bf000c050856904a63dd43c6895b11c106ee3ce9042814b0a7c1438fa280ab13ec052832f029a088c0a1848f09e2118c99b824d00aa51549e340a5837601cc0ef8073007e053410380a503e9081e01f8073037605340a1814904b214440fac2092441077e0a18149007e03fc4a5826b04b106ee0a6822300e6050c01f801104a617542e7824b126a156c3b24131877210b2096c12d02d20a9c712412d854a0aa472b411f823e2a2c16c8a88823f0b9416d8b00816306ec174850a800715ac001811f29b602c466784810869047e248848d0006047c30886c725fd047e00189950869030e22580c281bf171c98640cd8b8e030e27e8000816b33ec29b83e4807708bc01d848d099900ee06f8003892208bc001811f007619b43398567016a16c406180cd1565030e339866d0b62151c008803b085e166c112822d0ad6134c33480c303824ffc21c40cd885e033416f85e9082503362288268816b00442bf403b8076000c1178341045a02d4248837507fe033412c411f845a160a066c633002208b42b584fd09de0cd42308323094902d6001822f092218cc008822d0ad60dd422f8463094a13cc442833501aa04b201dc59b0cda19cc11682070b661af2001c003019a11440018011019a00ec05a8225045a04c4346811e826307bc2b3856b0b2e04c205ac0030076033405a8225045e0d042b3822d03be12c408f8a1d09a604845ca41df9d7642b490290750b8655ca05ac03b0022000c2cd82250cda19cc2b3822d0b2e077c3198a2703de1af42d9811f0d1a22149f28ac9062e02d20efc0030ace5454066803b00220894116856b0b2e047c3468131910a12942cf411f8922135a066c567158a000c28b85c50b360894066403b8006166c1128567085e00ec56280cda642211418b811e8077000c28b8461085e159c066852f0b2e159c50885e5088220bc405856b0cda166c008803b26ee289a066c0030a2e11842b5866d0b36004401d8463085e0d042b3822d0c3a165c0f780cd15322aa49b18a87015238fc2ee82bd09f216e412c8aa1062e1262066c1ef0bca38fa01dc8770581000e1168567000600ec18b822f15ca2b0c51085c50a9a2a8a01dc59b044a08bc116856b007607d4ab68011037e07043638669048e0cd434b92cb172a49dc2468951002a172205acaed03d22aa201dc4f327fa0044116856b0d8e129419183348007178c1168003007608941ee85b306ce02d4ab681bf26fa340c90f40b587ba15ac336859b059e151c06684f3044a0d9c09880030076159c2cb80b503da0b640e681e9152d033605882c109ea268a05ac22507ba0d9c2b38aab0ce619b42d885b3059e04c4001803b0682165c56484f30e0a2a2c9f880b50f4e20bc2e985f908ee17741218ab6816b13cc54581df0e8e22c40008459067202d43fd80cc87bb02c42bf42cf800608b42cd82250cda159c2b583dd059e09ba1eec003044a159c13783678b6608b42b58669133a07249be868c8263000c2cd82250ace047e336822d0ad6047c559403b844a159c116856b085e55b40e08669156610bc0fa81df0c3a115450784470002137450b8a1f09ea289c1948498800708b4117804b00760e94116859b068219b42b38003158a288c55280b3280a2bb43848a030262025c2ee84f904b104c60598753140604c43d640038ace165c00185dd06ce11f427981de86cf000c2ee80b1045e0d042b38597142e2a641b38259046a) (ReplayFast.packedGroup 6 0x1e32077c0eb011a037413f8541172a27141d88d7f046503ae073808d01ba09fc30a8619172a2714a018ab509de271447182530569039e04680dd04fe185429c85470a822e5413d9277138a16c4073940303ee35fc2f6823301d214e412582530b29039e04680dd04fe09ec29c8541138a00943c180e584a6092c4da40dd938a023406e80e5002a087ca2486fb0a82092c2ec825301ce1b8c1918871010a254a072c0dd044a069c06e8015011a2714439800d01de00546dd823911ed037604280e1138a039406e84f911ed03764e280252bd631ca04ac67904023de2046c095138a0374482808d0c2613c49ea408d811a271439c408d812a03e404680eb01ba152c2b8928281f3088c046c0eb012a271406e92dd01f2048447181c5011a1b94169933f0246039411993cd112a11fa0e2c0eb0242238c4e2809501ba06fc0e081c305a61bb411981c50502092c1298312811b271404a80dd04662714075812111c603e496e8095112a0234072806508fd02360758895012a149c22f89c501f24b7416984f309b623dc2fe808d04ce01b44fa412189e2025207cc095138a037448286130d864f52075c4ef012903764e282c709de12ea062c4d50a4d025604a81a7138a17442eb856b018a089433492dd267e07240e081d112120374373828306ba10e428f40dd834e175c4e285bd093e2b6416d853f12aa24dc2978920818b069c2eb85d1004a031410e861b0616021449e40c5938a00941194095804a069c4e280030c2622942b24025834e27141d8800303360dd4901807300ea00942178439077603e40128439085e0ec400189c506ea480c0cd80dd034d00964bd819b138a094c03a807304460f2c0d383750762000c9018095004a0314075877d243d03ae0d389c501bb0d4ca2e40c58a16271406280dd037e0524075856507f204841bd409584aa066c0d383b1049612444e2835303060fcc04a43cb86ea066c1118d4486eb27140cd81a70bae17441ba82230b050dd64e28375009608140cd824b034e17644e28253078e0dd41d8897b0a0e468a1bac19b0446271412983c70762000c0d385d900ce1ffc1ec840f07d5066e11183b10006069c2ec85d70ba227140cd93cd00ba0dd438e84a486eb0fe42a8419b876231cc0d3824b04a6175c2ec819b00062714968837519ea131a1bac5d70ba2153c962830f0626159413f81c906e9066e4e2819b19f613f406a83ca894b019401f93cd11a6017455a84a500950ec612989c50b46069c1f9897b0bae0954125807300ea249c1d884388b47069c1f9897b04a627142d184390d9e1a949e645a3938a249a263c9c503a5006622b80192b45069e23181a68853204c4b7865e834f4cdc28f86c311f612342b78003138a480c23185a3283219bc12a8253034e05b4901958d0c9a5634263842903a2553a0d3d4190bb619bc4e2920302da131cac684290b5e0ddc07d81a68ba7114c5194559840253141518f7285b710bc504426f84de0b9416d8a468a3f271412989268103020482344f9800608ca262c25106910e362ac8a5a826313e428f8130842b3f7c1c68ff6806f07b4518402b806e085401540118022131205ac01101690096008802480c7004403145038022140a0d8c01103610ec600883b0864700441914237802208da186c0110619173e00887868b87004435d40e9802203a20bbc01102ed001e008800681f7004407d45b9802224aa2d9c01112e50eee00883ba8183004406042d580220b522d8c01112d9168e00886aa8b3f004449c4583802225aa06ec01101b915fe008888c8ad7004432b45698022180a2b3c0110da501b6008806c8acb004444e455d802222622a8c0110c69153e00888908a3f004443145118022206a285c0110fbd13e6008855089af0e2c71844cf8be20692265d035055645521b9c2511e310bfea998b5483770bfc1b940a58f7a02940dd44c985de0bcc580936d15150e16a5989ed070a0e747f0446f8842185a207c421007208ac3c0839d0f16019414394550efa43ea1f5c03908420faa1ecc37104560dc41ec803902ce108414f83eb873a411a1ecc37108421e2c01c43d1853e059a1b8c3711d1a391c247848d02ce0aac74b437186e200e41ce8e9286e3000c74b8e47054208b473d4361a3020a5487b431b8bd6444465f910685ff000c35642bf8c660d02157c1e3055e11bc19483d926e506f61da80fd172906860d08076810341342108e47074a0ea4825809f00730c6c8a189c5236200e4040918d132e413a040c4cf0102059a01cc2bf1e5a00e41f595c302ce06f48d982ab209d06f624691ad2a220c6c26b40398072463427c8039231a0206827848d055646ca01cc249209e0c6c8a189c523620f44207850b02ce00e48cf90cd01020afc21782ab23660d840de83710f76120c14987052492492c8d5823d105a509426584c905fe54a494e450b8636450c055c1a10155103e1ff82be8637133c207918d0636413a207c4cf05ae103a15fc2bf0842243c8d242bf857e469227cc48f02cd133e24791ad231a543c26784d78456450a267d04f054212448d941bd837a0d82262c07503ee01cc06e44998932545a256c573076910ee1ce88dc86930d2421d822f1eb20e747ab443b9c363d5c1cf834980763b7c1a48f5b05563bda1a4c48d1e690b0e21c803a856b1c64161419583da))))) (q (q (q (ReplayFast.packedGroup 6 0x2f349a38bd881ef1d5c5e740698df201a422a8a6d268e2992034c59914561be4021834b0f6620ac3d8883d2a56260c36d85df0bc21c0c2a989bd1372189403440e385e601ea062c287063501ee062808f0d2207dc27981590f06073c08c80e309e203dc14b81090e360484a1180031282152403d4109a4e251bc21a94230a12048a07bc08f039e0314348848f0a42124449e8279001206bc4a940e383ee023c07181590232031422f849101b6500c34086490b1a0f042ae40e3891e13c40fb808f02b204640e786910aae038a06ec0dd0581038e00281231d5e14342e38590818b023c34881f702b2046424785c8811f123c0478437045e1214036865508be05b2047c14d0396004404780e90a7613cc002825909e20cd203dc23b050901ae2f685870b1e1a0a021c02d09e2008e5d1806b04da231c0358ba500862e740118b4c80d700b403582f30e3601ec03fc59b0c961a0a03dcb4d005a01ac5d185e514aa02245158043173a0d445ba8647067613cc17e86f902160bcc0fb8ba70bda082407187ea80d729540218b9d000212e4136806b16ea2d3405987770e861d3c28a939680d700b417782c6808700b452a804300d60d4404482ef000228ac5a68ba304da1ab4059822f04c21dda035c0430cb229545d289fd06d609b41068b4d01661e245d140698c3e1cda021c02d09e62e8c136804309e200b2021c06900860bf45cf8163005a1c6c52a8b4d01662dd42a4818b00020bcc7038483041d01a60168ba50fd62dd431f8a2b174e2d342f2833b0d1216640c2404389b600b65a68ba1005a000452a898112fa2e8c42484bf0bca02cc19e81ef25e200644908823018a200c407806900d64aa496087350b4a01ec07b807f008606d207bc16501ee510c084877a808702cc021402d827e019c231802c827f2e8c52a849b1741010e0b0815f05f100b65d18b4d0bca21245d0804317462d342f28a55016607bc00c882328ea0e845d2802d05e60242021cba117461c444248a5503de51d42588ba5173a022429e850f093a0bf407685490085047e22b84b30c7a4e9c0db80c4811313ec27881a7023e271404480a90002094422481ab037204fc231802d073e23720dcc089034e000422480a9023e094427889c508c600b421d8f66835702240d38001089202a408f825109e213fc319822d139e123c23183490bfe027445e41a785e6047a09fc22f08c64a6209cc6db08f904a623184c4823f022427f80a90c661c5c33f820f0c9e047c09484f109f61714231824d00020274262412980ce18cc38b867f0c92193c002810b02ae2df403386330e2e19fc327820f09fe02a418b84f109f6118c99b802d099a17241cf836f285e012c46e9127215a0acc1f2411f8c661c5c33f864f0d021b9c08f810b09e213ec4a98463266e08bc7388e8305163b0208fc0890c661c5c33f864f041e1a0427884fb0b8a118c1178e8311963aea044c6330e2e04a4037808909f6047c340867f045e193c2788463266e09a4741411f8d4202a4037811f09f6001412884f108c64cdc1a482470456026c04e8e4f1cc221e475f411f811201bc27f813909ea2cbc06a811e827313fc17e8449011201bc2788b2f023f2c5438982e5264e02cc57c408988a612fc03784ff28d2047c0798089027e146208fc0a9062e12fc229955b09fe18cc38b8b1708a612fc09495a30e2204fc2648347023d022605483170a32201c402874f254a022409c40a9815218cc4e286ef0d1e34ca054c633000a128a053c0a9014d066e4108a58829f053c0404197801a111201ac1d10069057607f8568825716b476640d1800a0342091c47312790486070884c814f029c2e740458082011208bc44b2a3100d602f803481f325140cb40ef88460842075c4f30a55018e32c806281cf166c28140e5845a13cc0f980ff09fa118c99b80e504564b1c97d93b5093221b408b85350a82262422e40e581fe042c072802d0b820e7421640e5913e0bc40f980ff114609ec1e9934081bb125437f40d5876e11442e940c588ae06e428d4037894200da046c5b704f100de48a8037025502161c6845508a22962012c53f08aa2892003c431087900164e28005000e06aa004c3ef07ba1612002c6c30ade023400288fb0c7214dc483860f24e20024ab5802508b205741bc8007138a092c129830f0486240c1e38ab4804b001429b80092ad615bc31c92710e3a00942308871083624f2004c0050ade18e49388009004a12340cc400983ba001600189c5000a023400485d1004a13e4a1b80852ad624f2042c08502d900264e2920325a2001438d81eb08b61592002c1a709e615bc2ed85ab000e5034129830f01aa271447180050d5a19bc046800909f2509c2374009a86e087c111800906d20d3a046c9c5011a069c47188fb000a2412046c007138a1ca42b785d10b72223c2bf856b06de07040e8808d09de10d40cd848d06cd02362b789c5011a066c001920305060d7421c8498811b1c6c0624007811a49dc06e827f04f61854003822501ca072404284ab06de088c49e40e58a7215040724007811a037413f86150a7215045ca827b24ee271407380eb04a6092c4da81c90956001c465881e800f271404680dd04fe150429c80ef01d6069c003824b04f62e54129833701ce49dc30a89b5039212ac12683b10096230423683290806) (ReplayFast.packedGroup 6 0x27e247822f069a0d7c1d2809f03c9035607980d483fb0bec2d9419b81521c5c19784f681cf08b400186e7128208bc2cb84d301ce0b1c221870100ef07f42978077033612fc228804b0cf23d4c172826b0bca28e20cdc21d05ca23040cd8e5105423b1a10ec04b01ba12e40378a7480ef08745f38bb3097201da10ec4bf009619e4172826b14b507f62e2821d15ca2b6c5628aed096207f210ec5c5016208745748ac315460c9c0ca421d816208745548a99153e0c9c2588900843b14bc26888231062230423687b7064e4caa099c1330423084414c829d20c60e7c72b421186e20e7c04082a1232104ce08581ca8173010c00080b92ab61c4c0998bc6841f1104911420b86b2255207dc24101f50316062838283fb0c9caad41fba39220fc86c41cb891e072c0fd81fd09e213cc246847103d61664a7a8b1706562eea0fec1d7091a07f2104c20b075238d41528e4e83fb07ec24781cb0c0a10cc30383a313b907ee24781fb039708b40e541fb86e2123c01c83a9091a18120fac371075200e209cc1390abd07ae219897e825704ac71d82ab1ca903d610080f483cb00ec46a41dd89622eb2061c705089e171c06141db852639d20e8c9af1471072e00186ce82eb03740ba804a82db08040b641c5924612dc4a341c19c660e847f441b9a862089c48141b588c210e446a41af857621a20d5c3a10752244a0d3d2a725aa0ea42e541a580ce0d7c246803303ae19c2090c12117ea114c540411987de0d82084c119208604248c041a188ae4aca066cb950b51032e1ce83a10195030e458882f10a24ca2058ca170186069c0d080011446288422581a5108a033405841a59446068400081a71442112c0618a0f03ca22e450840cd834a289c0618a0f034e07940d08001144628846ec8805254a200c3fb8005019a287c054863306820c5c50a8a531a49069e2788a27034b068400080cd143e030c50782af142d068650b80c3141e13ec513832909de28842e29320819b288c06684db1442112c2718000819b288c2728a271422030c50780cd1442285c194934f0b8e137400040cd89ca289c0618a0f077a285a061c4e70342030c0668a22818713cc5108a230186287c34484f31442285c29783272679068627f8a2683170b9c328418581520c5c9ad417fa5a2000c4a0407b862e02a4459889f0641006e006801b18e6142c03d815482fb0caca4b40c5818a52b20bdc7a91e9e00ca0bac39f22a105be0b78bbd14ba2ee40ba8b1916ae4f74271804282eb05bc5de8083176a168452e8bb909d600b46ec8809105607ec5ab416f89d2020c5da8a5d177200b42768b1910322d5a041c4e1163205bc5cb8bb914ba13745d2808309e22ef20b7c4dd1772137c5de8ba502ea1a7452e8b570bca02cc9ee81fb16322094954825f046a554a0b6cf7b0546421a0b2c06700a20d7c1b9913e82bf14fc4ce8ab282b328347ea415185d600020a2c29521d9022e179808b09de031a045c1f70a2207dc38d807f060217b403a810b2aee0d44279808f02aa0d4c0a28387045e1a04968920304860c54045816e828b0ffc1f3944b045e090a047c4ef011d016e1788d450236193c0ac93a900b600fc0a8413f827e114c22a8bf6827f2a0c2288a7e824703741d2804a824311542288a7c823b41741cc907e804f0a3401341198402158c84440ef874200e2075c4f30669031e03d815681472a640518af281430ea4840407785ca012a029ceed00a6123c0ec82ab00ed014e7898053045e0282029c3cd1e2e3c641df805280ef000c7904053845e1e6a028c033045e0372019c0e3206a00cc07781d905562802019c0e301ba40d4af980c7000a454c075817900ee3c4c07781d902fe05ec0be915101ae0d5489e82472182169481a803303fa3554111946b2132315c3b4857b102255ec304805100a60472077c0e301ba031c0758179206a01dc7898119048e43040778485229903be002915322a203bc81a95f328d61da405f849122a903be2bd80ee823340d489e849112b501de1ff807681d7038c06e80c7206a03ac7898251227a0ffc0d082a503b103ae07180dd018e012c002903501d6454c1d7914881df088c84c40eb857223ba063c0c701c7037407780e3023203ac090812307e20a3c2824123808208bc0918c6908520f7c99b804b045e0e8c1c584c322ba00041fd807b0a51048e1f68121845e048c246804b0cc210a409089428247048c2029336824708bc025848d080a1984279807681d703740778123009608bc07583a322c903ae06e80ef0096010411780eb027e0fb41d18c69034a1a045eb413f845e133c1f6809108aa29aa075c0dd07e208bc075848d0d022f52091c04b045e048c1d190408247012c11783a3024215b478e41218ac2189a08cc119091a45ca08cd03b055615e2084c2ab03b103be06e822f06b645f4071857d22e1038e06e848f0725037606e84751cf9037606e80051d11037606e8e8107aa183206ec35f00960e5c3058e828157023c03d806901c602ac24789c5045a0372071c08f03ee038cabb848f099a06642c38ccf1b0e03ba071c07b028a023c247810903ee038c19c81f50661038e19c8ccf01c504260fb86e30b6a038c85b40f78bd216ea071cd87095e57040ed406989b613c407184f300f60b5c07682fd00861be4515854906961ed43ad80f700d2)) (q (ReplayFast.packedGroup 6 0x1fe6458311037e1442009c0690002004c0c28a3916aa2d6438884ff15e60c7c031c161263213ec021401380022d64000801309f613fc0e88042802701a405481a10002004c03f8b3905da022c5a7806300ea040490e408b815200040568b551472115c0f784b306fa047c1718807107a0ecc1fa8389053a0a84040407f80d202a400080ad16aa28e40f782dd076501a65a9800180fe01a4000808b09e253fc5148aff0c46045c17e84dd096a2bda045c07f00d213c4a7f8001011605c42788a4501761c4c173811b0689022e05d871300fe01a427894ff00020b9c1a287af106a02bc311872709de136c5ad400189e2000405d8a4315fa2dcc29884ef16c101a6000806916d602b40c5406980fe0b9c01b800101761c4c2cc8091064a53b43da880b024628fc496892908aa1d7c17481390bbe1784312861f00d21cdc04583cd013a04a40028039013e333c27d84e508c60f3a048ca2904e22be203fc00109e601fc27f808b83162db203fc4f3000202ec00f8b6b147e01a60f684550195000605d800103e2114403484ff016e227c03f95bd101e1edc19393e926b602c203fc069000213fc05b889f148a2aa4172854280d300040028069057e02ec228807f148a0ef4514407f800202ec0028069057e53fc9ad4069817600042288713030a02dc0548089062e28a42728a3d035a4cbc40194af0f3e0a2494840018002049c03484fd16b901a62798001824e022c00084ef05f90006045871b0176051c0f6819729fe4cac3da87470f621d3c0938455026e000427782f306a201a404880c700fe2cec2948067045e509c16c817a800302ec2778000826f01bc3bb81b7026d022e0cb94ff028e02ec22a8af9024e2d740f6932b0f5e20d43da87ab0eb6022c2718b65087e1c9caa88aa30eae187423282f301da08a446a4147824e28ec2778a3e824f022c0a38a3f0176111c09385c703c60b7a0a3c08b0176171c0f6844f064e05ca045c1970176051c5228b6d032207b4995808b08aa1ed4554874700de26142798afe832f13c40448a3e832305c45b64147862e02a40a38b6c82e313bc5b1414789e60c5c05494fe824f13cc514411b8f6a113c45841178176113c0f682a915fd02ee52080bb16e213c45b48715022e13fc05484e515f60c5c5b384fb028e2d7a08bc0bb16e2045c27f8afa822f2dbc05d8b7109e22da45208117089a046a08bc0bb16e213c45b4871505ce53b43da880b148207b428e40bb81762bec2798b69022e2a943848239148102ee08b8aa514824cec3da880b024e02ec5b44127a6761ed41948a4109de2d7c22488b0823706445af41178d42049c59e82ed022e062c5b481cf024e2cf4350811703162da408d82ed011e57aa08bc127167a1a845208351044e045c5b441278d42049c0c58b6f16d20b842798afb29321ebc41a86230e4e136c5b341278d420bcc11381270e3607dcabb8171030a0ac419a841f10bd05c60fb871b05e60ac419185c3032e03340b841278d42089c57d8a41024e2da2113c89f09e602dc5b4419189de064427d8b7083232da452084fd022f049c57d40cb8b32188c1738138816f061405b8b59063202dc5ac8b7126b6291205bc185016e032c5208afb08a61d52065c1850196089c88f8af2819728e40658a28816f06143458191148228e405b831d022e13f451d41918316145c0f7823516aa13f45af844d26ee203c3db819127d22a9211cd3f9252a4fa211ac1ef030a1a2c28b84fd044e00b4a9e8116844f0c749ad419183e60bcc07f805b09fa118c2df418b8316089a0c2c185169206440c58239168906465a38185169228dc2788b4508ae06445a04185846a06145a54235846a08e62788b4b047213cc5784239946e2d1c5a0853109de2d0a0c2cb41168e28dc2788185168908d65a38a37168a115c19f8b40844f007c5b940138016004c120855a815b02b427f8afc815b2d5c1928b57015a4d6c5b741a1926e068405682270e1a2a6427f83b92725089e5ab81a1834224dc42241a1815a113422b84fb16bd062e056801f16b22dc425e818a815b290c00f8a45148228e417380ad145222a427d8a3a824712f42a240ad803e13fc522401f815a02dc00f8a3b024613f45144123815a28e4065c32902464c8205bc1f11471007e0568a431482376440787b7003e28e2056c0ad16de2d5c193935a815b02b40658aa5016e2d52065c0ad03de24dc1d940ad819607bc07f80ad08ae039425e83532b46203c3db81a1044e14b46134227834212f41b68b38834303fc0f9811b0d5e5652056cb5501ca03fc0f981ef097a068459e811b2b2a019c35780ad27f6114c94b41a185c22b8a065c0cb15fa2bec22b8af303230b9c94940cb81962d54093c4530779032e065936300864d8c5ab862309c6037e5aa81a116a1032e22683bd16aa113404e81ef26ee20143ec85c701be032c1f1412388a22902000caa9150e14c400040538006027c367834d0212025412881270002048c0ec805307c2132a091c55904020f8426040f981f2064421780f92aee021409182d9090103e60019271013e089c0e2839b01f1089e0ab8b7d039e021409182e70241087e83a9207055600ec7f741c3884e10940e18b98813f000c04f41e583ca048c2e282e5010904d627e8368824f04d4093421d89ae38d204fc22d091e027c04ac0950095) (ReplayFast.packedGroup 6 0xc201fc03d0346003c12382ef05da0884116803d04a20b5c00280ed062e040c01f84f1065e366442b804f10b6151c272899b266e0f2448c80b8807f004466d800520c2488c01dc33500630bdc3b887c10ed249240d7840b1086016a007c03f006200f4007927116f9003e01f8031007a03849388d9906060bdc001800500220944196803b1e9e0f340ef82a1001e3dac08281cf08c500ee01d82a123c23cfc62b90d8807f00f402480110466122c01f404f89f60cd2024c01113620a8406e804b075205d201dd0c122a6315c7894031807a038402480030dce013c2f387170e361c049e3830305ee2df430a927700060014008825100623d3c1e681df08c6257a018c0050006056c00881a304a2336c9118769249601a41e6805501f200ec23083e70061015603483cd000a000c0ad801119b6488c3b4924b0b2e099403b81e52bca04944f78031881a07ec150803122a5013e1128d4501cd012605e803d84a2015411682530022013c008802b007a094c02a822d20c2488c3b49249048e012468182f700b706bc2058c7f13aa1daa024c03d0d8e004402a822d00b614dc02483b500ca0664ac1893c80cb0b2c4cc8273066a139c3bc404980aa0b24008803d045a0124363805b120e184ca43871d09e60cd413a8199127a14942cf405b80aa00f4116861300220bbc33a8b95078a246c00a88ad1279015601e8011000613e4241803f861624f201ec251007a00fc11689c50022013e0d78997081500fe01e822d007a0564008802b138a056c9118769247200fc110804f05563cfc854804d04320ac493b91d5048e0d5406b957b21b1013e1108159002200ac4e2815b24461da401f881502d23e0491c804d0af6086415892771fa2091c05f8f84807f004471782ab1d4900f6100800503b2042415584cb132e3c82018cf13082e4522016cff907463fca00fc34907463b8a00bc9550e22115c00c8195033d0046008848f0456004403380e3091a0802008c02d002205340a48017056e144200bc02d002205240328005003e0044248802d048e004400d822f0446001402a80ff066a0bdc2ba814d002e00c40d880d0802f0fbc00b8119038a161462b839d218d00c607f833501d210dc0a6803f00ce06c40368f4f02ee01445be8a4f0a1a53ac1d584550076148438e401b845e05240a68065000a1e84968805b0d021df400d801f80c605240a68510803703fc11d80e906690046016801104a208ac04480a70832007a008c22b006200b4002818306a608bc83092230ed2492404583cd007a07dc00d84d901222e540e980a5048e013c27984f1066a0bdc00880790479013e097804f1e0d024603382010212025402883e10489022e016822f000a007c143829f0112091c049801f0112080414f861303521b1c9ca83d705ee022a01ec3cd000a025c99b8463053e0a940b2402d80ce08bc1158c73044600b437b80e320e60a1c14f805900ae10840c682010ae606f403f8f9f07223e5a016cc73005a099c03293cd00ae063a016c22b045e02441e6803d13520014033802d079a51c4002829f004a20041c288e9075900f604883cd044651c4639822b045e00f40028067005a31cc002829f012e1c6c4828683019a06e204bc3cd266e118c1d64091844608ac117801f05320a7c0b38091156a08041c292dd284e513c47c80d2812308ac00f8299053e059c1288287045e0244049c07f1f2a0e747cf401f80ce007a048cc73045e08ac3408cf505ee001414c829f02ce091c045cf4f1db23f5c62b8f84807b00f412482511c12129c23481d281130a641e8407f91422032031c2b707f9010e0218063145629ac5eb88e5032901a623193370075018e0a88042805b01442c4952480470cf405980ce803f3d3c028401386861fb41ed4001805a004c0008023008613c45ac8b551472145c00f80a2805b00040118043002613c417f8b5516b21c1451c81e709e6136c57981d102fa2d42011c4ef0025007e19580c2802700040348013062e28e45aa8711003e062c199832f15e6018c0c2401f800228e400f808916b1007e00f8069000228e45aa871100260c5c35080b7065a2bcc01680ed0a1e019c24b802309c6037c30e822f095100b600086a1002601a405b832d14722d5422b8af3031207440118711062e06b4049401f8002007c5ac806914722d5422b8013016e0cb45798711062e0ee40d68b51153204442718022803f01a40008a3916aa1c44009831709fe0cbc579818502c24c6427d802c802701a4009807f000228e45aa845703de025c35080b7003e022c54c889f15e60caca3181892646202407681b324660324033850e8117000451c8b5508ae025c35080b7003e044c579808b0c9e0bbc10d82d1061901fe03480130d4202dc00f800500fe024432782ef0436026404d819d01fa1c8c11182590d9e12342fd409b8c9e0bbc10d832301f64f9204cc6a1000228e45aa84570e0e2bcc1dc825d08ee008c049c4e316a10246034801300fe000454c808b800228e4383936d167101fe0348013003e1a8405b82f3064601fc045864f1a8a086c111850f0f0604044328312811701a4009801f00022ce417986a1016e0c8c03f826304062bcc5aa8a3908ae518c40292a5100e1e643f881ef122e0cac07892771c0e2d3c08a8647058a12c408a8f2b26ba024c04c809b03fd))) (q (q (ReplayFast.packedGroup 6 0x123400382ef04f200340d3400b801600240bc82f50442004c1288247065a001c158885b15b2394483f90071df6405c02683a7043200a483a877b08c61cf41c7401389e60022005c0e50013002400e800704f2004c246800a8027001c0a782790926084c148890b0752261a005c007029e04b40f583a90c0900260038009091e09e2004c00b05de001c005801d002609e4246800705ae00540d3870124ee00ac2c085c5010a120401f810d001204ea005c013003a00d40038279048e088417a81f90016001c01382bd034e0d940274013800e007412882470442004c38d8279091a005600382bd002a069a009c00704f20bd4158800109e20cd417b8317001600f4009802114be2ef456485cd17750086311803b01062c6452e8ac717621154059806f01e6058c3984013800e1554000921b09e20c5c16b846700261ec43da87b30e9e1d1c4158021008a17940178047150a2bbc22a8356808f001c2f2952b0b3219942358efd271e4062022caed166a2a0c5fc84c3027900860038623007600847128f7b07523de2017c0071caa42141d385f6804300842e3802e8077001c204803b1c4900f600390871cae42248048f012036510c2d2923b25ad00ee57580f3166500d627d8026801715cc005402f89de0b3a013c00708c64cdc2c0401d800e09e400e82f3039500760038279091e0072010c0071caa0284842401d800e007413c401f800e0f342d3401d800e0bb4179831705ae007413184ad24ee007c0158581010a01b400987b10f260ab40908623027d007e00382ed258e10040fb898b0a8221b415e401d891a069a008c007210a1dfc80c400f86122472005c2d5039253c419a4009800e0e8c4ef40078016003c0088009000613e4003801107860312004c00700220022007c007013e002c007807f0926001c1f78832801f002c0038011001e03744a28287053e124c714400f801e002c008809f0466124c00383ef072a0f0c0a29160801f002c003848d0039002e007800b045a1244013802f00420e7400f402f800e00440e34027804e001c1cf83a91261009e00381ab2935008600380110281007e003801103b638da007c48d0017003c11680110016007c128950a803f002c007822d0022542c4e2822d0016004466d8247041e1da49258021003e004400389d1033226c40d7840b08be514c14a841522420ea4737401f8022336c4e2820f003e068c013402d8156118a013c4fb0075008600380111392544c1d0881d1361007e00380110b25003e00382a7004d002e116848f000e00440d34007801e1234007800b04a2003c2468007001e002e04f848f002210cc0fa8604800f003c247804900420bbc15889c5001e027c008921b041e1da491c8007048e0884005805510ae219c01e899a8017012401082c905622714007809f0022486c10787692472091c11082ab0016215c17b8065005a016c62b8f8d0752389a005c2b1138a027c008921b041e007c17b802f001600d40eb84f103260cd2005c2ab0ee21cf44e2809f06be004400586a31dca3e3c7fe92b91fe1002e155876d0e421da491c89c50022002c016805b03aa38d41d4821e805f004404f82ab005e0fdc231803d89e203aa017c4992a2e0e9410e40218092271400382f5001e027c335819b24ee091c00682f7065a007c0b48021002a1c6c015803f00790056335802f002a021a01fc0d50b8900860088410803f271400882ab007e0192006c27b066a09f400685390269001e024800f05da53e4003801f008e03840a58b7d0182017c2a094390701007e003804905da53e4008801f03ee10044c580210a820dfa01fc00b005a315c4d583a91dc500b6155801102560ea47fc401f80922714007809f0022486c10782ed24ee1da492580112682091c02489c5001e027c015806d00ee0bdc00f803d08724cdc20683cd07da00b443e403d86920fa486f402d802200b41d183a91d8100b60089207074e3b1a00fc9c505560194005801f18ae00b2005cf8d075200fa003c247001e01e427884f3066a0bdc247801100920bb40fb898b0a72151c4e29277001e13bc26d809f00220da400583c90822027c008921b041e1da492582ab00ca001c22f840d013e011401e40078022070c00385ee80f3012417694f9001e0d7c03c804701c2052c060810f058501e602489c5001e027c008934105da49dc123806d00ee0bdc015841100220aac03285ef0746085203bc33503e6228a036c32f09f609ec13e800d13ad0156158800f013e0bdc13a827700a901967728f8f18ae3ff202dc01100ca26aa02ac0551ed2485c62b90e680ab05a4008805500b6315c10b944321190196a218ed080b700444d594431e090156008812b288642c2027c2c90e3a0cd4182830704ea11ec2cf4049801e123c04f8011069a080407a81d911aa0aac1d3917e807f004473282ab1c4d00f6127892f286a279a018c04706be0bec0fe82c2805708a4231400f806227141169061001e0044a8581af054e0a944d88491002224f40cc802b24461dc43e0803d1fa63f541d48e2e807b00447a794a5079a20dc0e04031801e00c4001803d103e004401f8299054e259201fc39f06e100c60248491006100f64ad89bf232100c600786cf0006004404480dd03b20a94077913c801f004401e800f04a2336c002822d20c2488c01f93c70606) (ReplayFast.packedGroup 5 0x6ec035810b00fe08bc034400780020054004802300ce088c11780751a8a1e84340801d0036001c1e3801703a600dc03d896912ae073414d861324560b64024891b246607744049376800f00241a98183002a0944123801f02ba1bc40c9810b000e05aa00fc01504a2091c00481830d021e846a2817f000a08ec19a861305ee246c085801180fe007c2bb8011007e009c023877f007500462068011004210540404011873a0044022401b80360052011c0150012042c041805500d201b4001846308c20f34206841500720054004810b0106000c373859d011214f40bf800504a2091c2dd8567066a0bdc0178021073e00ac01a803d25a60132010c065107e008200ac02d045e019c0048001006200cc27881f709e6060c1a9801d02aa136400a81070a1a293c2c885e508aa02cc3828195110e0784318802302de058c5d84033806200b4117806700120074019801705360124014839d0746069402f4033801200b4033822f003a00c41118001009600cc10281a480670d4c00292e906d608fc36c84ad0dea18540da80330855012e033801d00fe1b6402d4031805a023c01681430292088c039822f00ce001400480310096018c06d404b80020024123804a8063050c166836b28aa14cc13a86f5006201fa025c04b00b6013c1ce805080b71a1c286849b149d012e025805b007e1a1c2868a4f04b60062016c0090126027c0018055005a00e6099881e805b00e4049809f00da01a400487830122118420a840d005a0f3407f8037085e00042cb80ed000a0c5c1288247266213ec06d84e3066a0ddc17b802f08f217940f48e3f162a2ed45db9347175d00be118802f007e4b4c01d409380720024041808b0912101a02ac0dd040e0152048c1f70d222422046c2330786022a01cc00902ad00ce231846106c604c200ec04f0b1200ca003c07f186e021c0038397010100264e2822d0011005e00e8039073a005a003c0070239022e00382bc8113001c0464087800e104a042c00702a5020e00382788103001c425407f800e1e9203cc0070a0101de0038efe80db001ca474069800e51f2032c0072021017e0038f7280b7001c8034055800e40d2027c007208101360038e408093001c7bc4047800e4172022c0071df900fe0039016807b001c708403b800e3bea01ac0071c9900be003906e8057001c72a4029800e3dea013c007210100860039056803b001c8264017800e020200ac47105ba0732009ca250166005c29f400d8a7e082c512400b816202cc5738aeb03022b1a004c22b0016002427984fd266e001c13c835f029e118c034820920ed002e0038009001609e427f832d0346)) (q (ReplayFast.packedGroup 4 0x28940b685990a9a01bc5634003801600040038009000a0044041806900da01540448003156a134c492837f083a116420a806101b2014c006851300ed000e00180050016002438d82c7037605fc373859d2bc626ec11b8415048e03da008c00500ce08bc00e807f00ba004465793cd004a2ad40438925082a116440080d8801b1164006942f00ed004638d807c801b13c421784590085002e00980110002001c004800b001a027c119808b0616122424386ce801b020c02a800304220032005c013002200040038009062e005404f8233041a022c046830b095a122404280790015005604180550b2e14fc4aa858b1449004e0088001000e002400980150b2e027c02a826904de162c5594015846650dc045401381ce08cc340808b0106121c18540118002001c0048067045e088c008801d0a7e25545128ab501664b7456c8018802300440039471044608bc6398009017a019c00e868103a6005c5ca829b094e01240148041073a017a008c007001200040338223062e0044009822f0039004e55a92dd002500461118007045e31cc0338001001200743408011065a33d44ce801502bd00460048007045e1e84033801d048e0944111800500020cd417b801b0c9e086c96e90730021006e559801584d2126c1374007802a0024003871b03ee) (q (ReplayFast.packedGroup 2 0x44002808b04660c2c2448487012a01c41a683a9001a013a002c003091e0024003800b09e2000c0088223013e019c00e800f000a1b3a007c573016900160038223000641cc004800b0022027c033801d156a095c0209471030e009402c8057000a0944256800f0a4619c2008c09f0fb900361a680250a7e) (ReplayFast.packedGroup 0 0x2001c0048003013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31108 : (runProg 6 (evenMask 217) (s31108,get4 s31108 0) p31108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h82 h84 h86 h88 h106 h108 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31108 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7172,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4718,Z7817,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u49 Z2920 49),Z6703,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3998 u72 72),(R (R Z7285 u82 82) u108 108),(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),(R (R Z4901 u72 72) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6108,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3121 u108 108),Z6821,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4176,Z7585,(R u106 Z500 106)⟩,⟨Z1471,(R Z5116 u96 96),Z1471,Z1471⟩,⟨(R u110 Z2394 110),(R Z6232 u82 82),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3264,(R Z6916 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4519 u96 96),Z7687,Z692⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7058,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R Z7217 u82 82),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4747 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2015,Z5990,Z2015,Z2015⟩,⟨(R u26 Z2972 26),Z6729,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4040 u72 72) u120 120),Z7351,(R Z272 u22 22)⟩,⟨(R u26 Z1303 26),(R Z4961 u87 87),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2205,Z6147,Z2205,Z2205⟩,⟨Z3177,Z6845,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R Z4346 u87 87),Z7609,(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),(R Z5162 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u110 Z2494 110),Z6304,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3318,Z6981,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z715 110),Z4592,Z7710,(R u110 Z715 110)⟩,⟨(R u36 Z1834 36),(R Z5721 u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3591,Z7104,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7235 u82 82),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,Z6020,Z2039,Z2039⟩,⟨(R u63 Z3030 63),(R Z6749 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4088,Z7424,(R u79 Z341 79)⟩,⟨Z1364,(R Z5006 u96 96),Z1364,Z1364⟩,⟨Z2261,(R Z6182 u82 82),Z2261,Z2261⟩,⟨(R u110 Z3217 110),Z6868,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z591,(R Z4428 u96 96),(R Z7638 u108 108),Z591⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5443 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7001,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4628,Z7742,(R u79 Z743 79)⟩,⟨Z1913,Z5791,Z1913,Z1913⟩,⟨Z2756,Z6603,Z2756,Z2756⟩,⟨Z3639,Z7122,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3895 u72 72),(R Z7255 u82 82),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z4868 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6067,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3087,Z6786,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4138,Z7478,(R u65 Z440 65)⟩,⟨Z1401,Z5047,Z1401,Z1401⟩,⟨(R u110 Z2378 110),(R Z6206 u82 82),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3247 63),Z6895,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4472 u96 96),Z7659,(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),(R Z5479 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2548 49),Z6472,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7028 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z760 15),Z4686,Z7768,(R u15 Z760 15)⟩,⟨Z1943,(R Z5854 u120 120),Z1943,Z1943⟩,⟨(R u63 Z2811 63),(R Z6655 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,Z7142,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R Z7187 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4726 u120 120),Z7830,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1970 110),Z5960,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u49 Z2929 49),Z6710,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4008 u72 72) u96 96),(R Z7292 u82 82),(R u65 Z227 65)⟩,⟨(R u26 Z1291 26),Z4908,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2171 106),Z6124,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3127 63),Z6827,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4184,Z7589,(R u15 Z513 15)⟩,⟨Z1490,Z5129,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6250,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z6959,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4532 u96 96),Z7691,(R Z697 u46 46)⟩,⟨(R u36 Z1822 36),(R Z5650 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2624 113),Z6543,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z7075,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R Z7221 u82 82),(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),(R (R Z4753 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2027,Z5995,Z2027,Z2027⟩,⟨(R Z2986 u42 42),Z6735,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4048 u72 72),Z7361,(R u86 Z293 86)⟩,⟨(R u26 Z1307 26),(R Z4965 u87 87),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2237 u108 108),(R Z6152 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3198 u46 46),Z6850,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z565,(R Z4353 u87 87),Z7615,Z565⟩,⟨Z1516,Z5179,Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z6331 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z6986,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z726 15),Z4604,Z7717,(R u15 Z726 15)⟩,⟨(R u36 Z1838 36),(R Z5739 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,Z7108,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,(R Z7240 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4830 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u36 Z2043 36),Z6027,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3045 127),(R Z6754 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z375,Z4102,Z7433,Z375⟩,⟨Z1370,(R Z5011 u96 96),Z1370,Z1370⟩,⟨Z2312,(R Z6190 u82 82),Z2312,Z2312⟩,⟨(R u110 Z3223 110),Z6881,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z602,Z4448,Z7644,Z602⟩,⟨(R Z1630 u24 24),(R Z5452 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6432 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z7007,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4636,Z7747,(R u79 Z747 79)⟩,⟨Z1922,Z5805,Z1922,Z1922⟩,⟨(R Z2776 u22 22),Z6618,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3647,Z7127,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,(R Z3931 u96 96),(R Z7262 u82 82),Z146⟩,⟨(R u26 Z1239 26),(R (R Z4873 u72 72) u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2102,(R Z6082 u108 108),Z2102,Z2102⟩,⟨Z3094,Z6807,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u96 96),Z7567,(R u65 Z452 65)⟩,⟨(R u26 Z1410 26),Z5053,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 Z2382 110),(R Z6212 u82 82),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3251 127),Z6900,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4490,Z7666,(R u79 Z645 79)⟩,⟨(R Z1761 u100 100),(R (R Z5503 u87 87) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2568 113),Z6487,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,Z7035,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z764 15),Z4694,(R Z7777 u108 108),(R u15 Z764 15)⟩,⟨Z1953,Z5858,Z1953,Z1953⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,Z7149,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R Z7192 u82 82),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4736 u72 72) u87 87),(R Z7846 u108 108),Z935⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6714 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4020 u72 72),Z7321,(R u65 Z238 65)⟩,⟨(R u26 Z1295 26),Z4916,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6131,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3152 127),Z6832,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4320 u87 87),Z7594,(R u15 Z524 15)⟩,⟨Z1496,(R Z5139 u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6970,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4540 u96 96),Z7696,(R u110 Z706 110)⟩,⟨(R u36 Z1826 36),(R Z5658 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2635 113),(R Z6551 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,Z7095,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7226 u82 82),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),(R Z4764 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z2031 36),Z6002,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3002,Z6739,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),Z4070,Z7397,(R u15 Z305 15)⟩,⟨Z1341,Z4987,Z1341,Z1341⟩,⟨(R u36 Z2247 36),Z6163,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3203 u46 46),Z6855,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z581,(R (R Z4358 u87 87) u120 120),(R Z7624 u108 108),Z581⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6347,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z4612 u120 120),Z7730,(R u15 Z731 15)⟩,⟨Z1894,(R Z5745 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6590,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7113 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R Z7246 u82 82),(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4838 u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u36 Z2047 36),(R Z6034 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3056 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4110 u120 120),Z7443,(R Z379 u24 24)⟩,⟨Z1390,Z5025,Z1390,Z1390⟩,⟨(R Z2319 u46 46),(R Z6195 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3235 63),Z6885,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z612,Z4456,Z7649,Z612⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5459 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6451,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,Z7013,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),Z4646,Z7753,(R u79 Z751 79)⟩,⟨Z1927,Z5810,Z1927,Z1927⟩,⟨(R u86 Z2789 86),Z6627,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3665,Z7131,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3963 u120 120),(R Z7269 u82 82),(R Z162 u20 20)⟩,⟨Z1247,(R (R Z4880 u72 72) u120 120),Z1247,Z1247⟩,⟨(R Z2108 u42 42),Z6095,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3106,Z6811,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z465 26),Z4155,Z7572,(R u26 Z465 26)⟩,⟨Z1430,(R Z5090 u87 87),Z1430,Z1430⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6222 u82 82),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3255 127),(R Z6907 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4498,Z7671,(R u79 Z658 79)⟩,⟨Z1785,(R (R Z5507 u87 87) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2573 113),Z6494,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R Z7042 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),Z4702,(R Z7790 u108 108),(R u15 Z768 15)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨Z2871,(R Z6680 u108 108),Z2871,Z2871⟩,⟨Z3719,Z7155,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7199 u82 82),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4742 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨(R u113 Z2956 113),Z6723,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,(R Z4032 u72 72),Z7333,Z249⟩,⟨(R u26 Z1299 26),(R (R Z4955 u87 87) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2191,Z6136,Z2191,Z2191⟩,⟨(R u127 Z3164 127),Z6839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4328 u87 87) u96 96),Z7602,(R u79 Z543 79)⟩,⟨(R u26 Z1501 26),(R Z5146 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2476 u46 46),(R Z6276 u108 108),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3293 127),Z6975,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4548 u96 96),Z7702,(R u110 Z710 110)⟩,⟨(R u36 Z1830 36),(R Z5662 u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),Z6560,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3575,Z7099,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7230 u82 82),(R u1 Z44 1)⟩,⟨Z1038,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1038,Z1038⟩,⟨(R u36 Z2035 36),(R Z6011 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3013 u90 90),Z6745,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4080 u96 96),(R Z7418 u108 108),(R u15 Z315 15)⟩,⟨Z1355,Z4993,Z1355,Z1355⟩,⟨(R u36 Z2251 36),(R Z6170 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u110 Z3211 110),Z6862,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z587,(R Z4368 u87 87),Z7631,Z587⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5432 u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6407,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z6996 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),Z4617,(R Z7736 u108 108),(R u15 Z737 15)⟩,⟨Z1900,(R (R Z5750 u96 96) u120 120),Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6596,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,Z7118,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7250 u82 82),(R u65 Z116 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4855 u72 72) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2058,Z6052,Z2058,Z2058⟩,⟨(R u127 Z3063 127),(R Z6774 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4118,Z7452,(R u1 Z423 1)⟩,⟨(R u26 Z1395 26),Z5043,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,(R Z6200 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3240 63),Z6891,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4464,Z7653,(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5463 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6456,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,Z7019,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z755 79),Z4678,(R Z7761 u108 108),(R u79 Z755 79)⟩,⟨Z1934,(R Z5815 u120 120),Z1934,Z1934⟩,⟨(R u86 Z2799 86),Z6642,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3672,Z7136,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,(R Z3978 u72 72),(R Z7276 u82 82),Z194⟩,⟨Z1277,(R (R Z4895 u72 72) u120 120),Z1277,Z1277⟩,⟨(R u106 Z2113 106),(R Z6102 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3115,Z6817,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z489 106),Z4168,Z7577,(R u106 Z489 106)⟩,⟨Z1464,(R Z5098 u87 87),Z1464,Z1464⟩,⟨(R u110 Z2390 110),(R Z6227 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3259 127),(R Z6911 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4508,(R Z7680 u108 108),Z671⟩,⟨(R Z1812 u100 100),(R Z5604 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z6530,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R (R Z7048 u82 82) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4710 u120 120),(R Z7809 u108 108),(R (R Z810 u72 72) u96 96)⟩,⟨Z1962,(R Z5872 u120 120),Z1962,Z1962⟩,⟨(R Z2884 u24 24),(R Z6686 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3735,(R Z7165 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z7176 u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4720,(R Z7824 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 Z1967 110),Z5955,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4000 u72 72),(R (R Z7286 u82 82) u108 108),(R u65 Z221 65)⟩,⟨Z1287,(R (R Z4902 u72 72) u120 120),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6118,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3122 u108 108),Z6822,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4178 u120 120),Z7586,(R u106 Z503 106)⟩,⟨Z1478,Z5118,Z1478,Z1478⟩,⟨(R u110 Z2398 110),Z6242,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3265 63),Z6921,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4520 u96 96),Z7688,(R Z693 u46 46)⟩,⟨(R u36 Z1819 36),Z5643,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z7070,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7218 u82 82),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4748 u72 72) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2016,Z5991,Z2016,Z2016⟩,⟨(R u26 Z2978 26),Z6730,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4042 u72 72),Z7352,(R u86 Z281 86)⟩,⟨(R u26 Z1304 26),(R Z4962 u87 87),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2214,Z6148,Z2214,Z2214⟩,⟨Z3182,Z6846,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R Z4348 u87 87),Z7611,(R u79 Z555 79)⟩,⟨Z1510,Z5163,Z1510,Z1510⟩,⟨(R u110 Z2495 110),Z6311,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3319,Z6982,Z3319,Z3319⟩⟩,⟨⟨(R u110 Z716 110),Z4598,(R Z7713 u108 108),(R u110 Z716 110)⟩,⟨(R u36 Z1835 36),(R (R Z5722 u96 96) u120 120),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7105,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7236 u82 82),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R (R Z4811 u72 72) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,Z6022,Z2040,Z2040⟩,⟨(R u63 Z3031 63),(R Z6751 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4092,Z7425,(R u79 Z344 79)⟩,⟨Z1366,(R Z5008 u96 96),Z1366,Z1366⟩,⟨(R u36 Z2262 36),(R Z6184 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u110 Z3220 110),(R Z6875 u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z593,Z4434,Z7640,Z593⟩,⟨(R Z1627 u24 24),(R Z5445 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z6414,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,Z7003,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4630,(R Z7743 u108 108),(R u79 Z744 79)⟩,⟨Z1918,(R Z5793 u120 120),Z1918,Z1918⟩,⟨Z2764,Z6604,Z2764,Z2764⟩,⟨Z3641,(R Z7123 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R Z7256 u82 82),(R u65 Z130 65)⟩,⟨Z1235,(R Z4870 u72 72),Z1235,Z1235⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6071,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z3091,(R Z6788 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R Z7480 u108 108),(R u65 Z441 65)⟩,⟨Z1404,Z5049,Z1404,Z1404⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6207 u82 82),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3248 127),(R Z6896 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4478,(R Z7662 u108 108),(R u15 Z622 15)⟩,⟨(R u106 Z1755 106),(R Z5480 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2549 49),(R Z6474 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R Z7029 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z761 15),Z4688,(R Z7771 u108 108),(R u15 Z761 15)⟩,⟨(R Z1950 u46 46),Z5855,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 Z2814 63),(R Z6656 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3688,Z7144,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7189 u82 82),(R u65 Z20 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4730,Z7831,(R (R Z887 u20 20) u22 22)⟩,⟨Z1973,(R Z5962 u82 82),Z1973,Z1973⟩,⟨(R u49 Z2932 49),Z6711,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4014 u72 72),Z7296,(R u65 Z232 65)⟩,⟨(R u26 Z1292 26),(R Z4910 u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2172 106),Z6126,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),Z6828,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4186,Z7590,(R u15 Z517 15)⟩,⟨Z1492,Z5134,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6254,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6960,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z4534 u96 96),(R Z7692 u108 108),Z702⟩,⟨(R u36 Z1823 36),Z5652,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2632 113),Z6544,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7076,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R (R Z7222 u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4756 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2028,Z5996,Z2028,Z2028⟩,⟨Z2992,Z6736,Z2992,Z2992⟩⟩,⟨⟨(R Z295 u72 72),Z4052,(R Z7365 u108 108),(R Z295 u72 72)⟩,⟨(R u26 Z1308 26),(R Z4980 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2238 u108 108),Z6158,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,(R Z6851 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z568,(R Z4354 u87 87),Z7617,Z568⟩,⟨(R u26 Z1519 26),Z5182,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),(R Z6332 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z6987 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),Z4606,Z7720,(R u15 Z727 15)⟩,⟨Z1873,(R Z5741 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z6582 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7109,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7241 u82 82),Z88⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4834 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2044,Z6028,Z2044,Z2044⟩,⟨(R u127 Z3049 127),(R Z6755 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4104,Z7437,(R Z376 u24 24)⟩,⟨Z1371,Z5021,Z1371,Z1371⟩,⟨Z2313,(R Z6191 u82 82),Z2313,Z2313⟩,⟨Z3225,Z6882,Z3225,Z3225⟩⟩,⟨⟨Z603,Z4450,Z7645,Z603⟩,⟨(R Z1631 u24 24),(R Z5453 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z6438,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7008,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R Z4638 u120 120),(R Z7749 u108 108),(R u79 Z748 79)⟩,⟨Z1923,Z5807,Z1923,Z1923⟩,⟨(R Z2778 u22 22),Z6619,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3649,Z7128,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3939,(R Z7264 u82 82),Z152⟩,⟨(R u26 Z1241 26),(R Z4874 u72 72),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2104 u42 42),(R Z6083 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3096,Z6808,Z3096,Z3096⟩⟩,⟨⟨Z455,(R Z4148 u96 96),Z7568,Z455⟩,⟨Z1413,(R Z5054 u120 120),Z1413,Z1413⟩,⟨(R u110 Z2383 110),(R (R Z6214 u82 82) u108 108),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3252 127),(R Z6904 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,Z7667,(R u79 Z646 79)⟩,⟨(R u36 Z1771 36),(R Z5504 u87 87),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2569 113),Z6488,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7036,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),Z4696,Z7779,(R u15 Z765 15)⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨(R u127 Z2849 127),Z6671,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7150,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R Z7193 u82 82),(R u65 Z24 65)⟩,⟨Z936,(R Z4738 u72 72),(R Z7847 u108 108),Z936⟩,⟨Z2002,Z5968,Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z6719,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4026 u72 72),Z7322,(R u65 Z239 65)⟩,⟨(R u26 Z1296 26),Z4917,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 Z2182 106),Z6132,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3154 127),(R Z6834 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4322 u87 87),Z7596,(R u15 Z530 15)⟩,⟨Z1497,(R Z5142 u96 96),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6271,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z6972,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4542 u96 96) u120 120),Z7697,(R u110 Z707 110)⟩,⟨(R u36 Z1827 36),(R Z5659 u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2636 113),(R Z6552 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7096,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7227 u82 82),(R u1 Z41 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4765 u72 72) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨(R u106 Z3003 106),Z6740,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4072,Z7411,(R u15 Z308 15)⟩,⟨Z1343,(R Z4988 u120 120),Z1343,Z1343⟩,⟨Z2248,Z6164,Z2248,Z2248⟩,⟨Z3208,(R Z6858 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z583,(R Z4362 u87 87),(R Z7625 u108 108),Z583⟩,⟨(R u86 Z1546 86),(R Z5190 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),Z6348,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),Z4613,Z7731,(R u15 Z732 15)⟩,⟨Z1896,(R (R Z5747 u96 96) u120 120),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6591,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7115,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R Z7247 u82 82),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u36 Z2048 36),(R Z6035 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3057 127),(R Z6761 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4112 u120 120),Z7446,Z406⟩,⟨Z1392,(R Z5026 u120 120),Z1392,Z1392⟩,⟨(R u110 Z2326 110),(R Z6196 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3237 63),Z6888,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4458 u120 120),Z7650,(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5460 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6452,Z2541,Z2541⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),Z4648,Z7757,(R u79 Z752 79)⟩,⟨Z1928,(R Z5811 u120 120),Z1928,Z1928⟩,⟨Z2796,Z6628,Z2796,Z2796⟩,⟨Z3666,(R Z7132 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3967,(R Z7270 u82 82),(R u84 Z175 84)⟩,⟨Z1261,(R Z4889 u72 72),Z1261,Z1261⟩,⟨Z2109,Z6098,Z2109,Z2109⟩,⟨Z3108,Z6812,Z3108,Z3108⟩⟩,⟨⟨(R u26 Z471 26),Z4156,(R Z7573 u108 108),(R u26 Z471 26)⟩,⟨(R u84 Z1440 84),(R (R Z5091 u87 87) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6223 u82 82),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3256 127),(R Z6908 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4500,Z7672,(R u79 Z659 79)⟩,⟨Z1791,(R Z5508 u87 87),Z1791,Z1791⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7043 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z785 79),Z4704,Z7795,(R u79 Z785 79)⟩,⟨(R u110 Z1958 110),Z5865,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2880,(R Z6682 u108 108),Z2880,Z2880⟩,⟨Z3726,Z7156,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7201 u82 82),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R Z4743 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2009,Z5983,Z2009,Z2009⟩,⟨(R u113 Z2958 113),Z6724,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,(R Z4034 u72 72),(R Z7338 u108 108),Z258⟩,⟨(R u26 Z1300 26),(R Z4957 u87 87),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2192,Z6139,Z2192,Z2192⟩,⟨(R u127 Z3165 127),Z6840,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4334 u87 87),Z7604,(R u79 Z544 79)⟩,⟨Z1503,(R Z5147 u96 96),Z1503,Z1503⟩,⟨(R Z2477 u46 46),Z6290,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3296 127),(R Z6977 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4550 u96 96),Z7705,(R u110 Z712 110)⟩,⟨(R u36 Z1831 36),Z5704,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u84 Z2682 84),Z6563,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3577,Z7100,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7231 u82 82),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R (R Z4804 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2036 36),(R Z6012 u108 108),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,Z6746,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),Z4085,Z7420,(R u15 Z317 15)⟩,⟨Z1356,Z5001,Z1356,Z1356⟩,⟨Z2252,(R Z6172 u82 82),Z2252,Z2252⟩,⟨Z3214,(R Z6864 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z588,Z4422,Z7632,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5434 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6408,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,Z6998,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z739 15),Z4618,Z7738,(R u15 Z739 15)⟩,⟨Z1901,(R (R Z5751 u96 96) u120 120),Z1901,Z1901⟩,⟨Z2750,Z6598,Z2750,Z2750⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7251 u82 82),(R u65 Z117 65)⟩,⟨Z1141,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1141,Z1141⟩,⟨(R (R Z2077 u100 100) u120 120),Z6055,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3071,Z6778,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4120,(R Z7456 u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),(R Z5044 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6202 u82 82),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3241 63),Z6892,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4466,(R Z7655 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5476 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6460,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7021,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R Z7762 u108 108),(R u79 Z757 79)⟩,⟨Z1936,Z5816,Z1936,Z1936⟩,⟨(R Z2800 u120 120),Z6643,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3680,Z7137,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3980 u72 72),(R Z7277 u82 82),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R (R Z4898 u72 72) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2119 106),(R Z6103 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3118 u108 108),Z6818,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4170,Z7578,(R u106 Z492 106)⟩,⟨Z1465,(R (R Z5099 u87 87) u120 120),Z1465,Z1465⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6228 u82 82),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3260 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4510,(R Z7681 u108 108),Z676⟩,⟨(R Z1813 u100 100),(R (R Z5605 u96 96) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6531,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7050 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4712 u120 120),(R Z7810 u108 108),Z811⟩,⟨Z1963,(R Z5886 u82 82),Z1963,Z1963⟩,⟨(R Z2885 u24 24),(R Z6687 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3738,(R Z7166 u108 108),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7177 u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4722 u120 120),(R Z7825 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1968 110),Z5958,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u49 Z2926 49),Z6707,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4002 u72 72),(R Z7290 u82 82),(R u65 Z225 65)⟩,⟨(R u26 Z1289 26),(R Z4903 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6120,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3123 u108 108),(R Z6824 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4180 u120 120),Z7587,(R Z506 u90 90)⟩,⟨Z1479,Z5126,Z1479,Z1479⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z6931,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4522 u96 96),Z7689,(R Z694 u46 46)⟩,⟨(R u36 Z1820 36),(R Z5647 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2622 113),Z6539,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z7072,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7219 u82 82),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4749 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2024,Z5992,Z2024,Z2024⟩,⟨(R u26 Z2980 26),(R Z6731 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4044 u72 72),Z7355,(R u86 Z283 86)⟩,⟨(R u26 Z1305 26),(R (R Z4963 u87 87) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2235,(R Z6150 u108 108),Z2235,Z2235⟩,⟨Z3188,Z6847,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),(R Z4350 u87 87),Z7612,(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z5164,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2500,Z6312,Z2500,Z2500⟩,⟨Z3320,Z6983,Z3320,Z3320⟩⟩,⟨⟨(R u110 Z717 110),Z4600,Z7715,(R u110 Z717 110)⟩,⟨(R u36 Z1836 36),(R Z5723 u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2707 49),Z6574,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3594,Z7106,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7237 u82 82),(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R (R Z4812 u72 72) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u36 Z2041 36),Z6023,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z3035 63),(R Z6752 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4098,(R Z7429 u108 108),(R (R Z349 u72 72) u87 87)⟩,⟨Z1367,(R (R Z5009 u96 96) u120 120),Z1367,Z1367⟩,⟨(R Z2265 u42 42),(R Z6186 u82 82),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3221,(R Z6876 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z594,Z4436,Z7642,Z594⟩,⟨(R Z1628 u24 24),(R Z5450 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6430 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R Z7004 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4632,Z7745,(R u79 Z745 79)⟩,⟨Z1919,Z5802,Z1919,Z1919⟩,⟨Z2765,Z6607,Z2765,Z2765⟩,⟨Z3642,Z7125,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,(R Z3915 u87 87),(R Z7257 u82 82),Z139⟩,⟨(R u26 Z1236 26),(R Z4871 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2083,Z6075,Z2083,Z2083⟩,⟨Z3092,Z6792,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7482 u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1406 26),(R Z5051 u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6210 u82 82),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3249 127),Z6898,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4480,Z7664,(R u15 Z630 15)⟩,⟨(R u106 Z1756 106),(R Z5499 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2550 49),(R Z6476 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R Z7030 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z762 15),Z4690,Z7774,(R u15 Z762 15)⟩,⟨Z1951,Z5856,Z1951,Z1951⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,Z7145,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7190 u82 82),(R u65 Z21 65)⟩,⟨Z917,Z4732,Z7832,Z917⟩,⟨Z1977,(R Z5963 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4016 u72 72),Z7306,(R u65 Z233 65)⟩,⟨(R u26 Z1293 26),Z4912,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6128,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3140 63),Z6829,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4188,Z7591,(R u15 Z518 15)⟩,⟨Z1494,(R Z5135 u120 120),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6255,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6966 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R Z4536 u96 96),Z7694,Z703⟩,⟨(R u36 Z1824 36),(R Z5654 u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7077 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7224 u82 82),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4757 u72 72) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,Z5999,Z2029,Z2029⟩,⟨(R u106 Z2994 106),Z6737,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z300,(R Z4062 u87 87),(R Z7378 u108 108),Z300⟩,⟨(R u26 Z1310 26),Z4982,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2240 u108 108),Z6159,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3200 u46 46),Z6853,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z579,(R Z4355 u87 87),(R Z7618 u108 108),Z579⟩,⟨(R u86 Z1534 86),Z5183,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2511 49),Z6338,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6989,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4608,(R Z7724 u108 108),(R u15 Z728 15)⟩,⟨Z1892,(R Z5742 u96 96),Z1892,Z1892⟩,⟨(R u113 Z2732 113),(R Z6583 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,Z7110,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R (R Z7243 u82 82) u108 108),(R u1 Z91 1)⟩,⟨(R u86 Z1111 86),(R (R Z4835 u72 72) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2045,Z6030,Z2045,Z2045⟩,⟨(R u127 Z3050 127),(R Z6756 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4106,Z7441,(R Z377 u24 24)⟩,⟨Z1388,Z5023,Z1388,Z1388⟩,⟨(R Z2317 u46 46),(R Z6192 u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3232 63),Z6883,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z605,Z4452,Z7646,Z605⟩,⟨Z1659,(R (R Z5455 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6446,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7010,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R Z4640 u120 120),Z7751,(R u79 Z749 79)⟩,⟨Z1924,(R Z5808 u120 120),Z1924,Z1924⟩,⟨Z2787,Z6623,Z2787,Z2787⟩,⟨Z3651,Z7129,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3943,(R Z7266 u82 82),(R u36 Z154 36)⟩,⟨(R u26 Z1242 26),(R Z4875 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2105 u42 42),Z6090,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3099,Z6809,Z3099,Z3099⟩⟩,⟨⟨Z459,Z4153,Z7569,Z459⟩,⟨(R u84 Z1428 84),(R Z5055 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 Z2384 110),(R (R Z6215 u82 82) u108 108),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3253 127),(R Z6905 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R Z7668 u108 108),(R u79 Z647 79)⟩,⟨(R u36 Z1772 36),(R Z5505 u87 87),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2570 113),Z6490,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R Z7040 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R Z4698 u120 120),(R Z7788 u108 108),(R u15 Z766 15)⟩,⟨(R u110 Z1955 110),(R Z5860 u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6678 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3704,Z7151,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R Z7196 u82 82),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z4739 u72 72),(R Z7848 u108 108),(R Z938 u20 20)⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6721,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4028 u72 72),Z7331,Z244⟩,⟨(R u26 Z1297 26),Z4919,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6134,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3162 127),Z6836,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4326 u87 87) u96 96),Z7599,(R u15 Z531 15)⟩,⟨Z1499,(R Z5144 u96 96),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6274 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z6973,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,(R (R Z4544 u96 96) u120 120),Z7699,Z708⟩,⟨(R u36 Z1828 36),(R (R Z5660 u96 96) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R Z7228 u82 82),(R u1 Z42 1)⟩,⟨Z1023,(R Z4767 u72 72),Z1023,Z1023⟩,⟨Z2033,Z6007,Z2033,Z2033⟩,⟨(R u106 Z3005 106),Z6741,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4076,Z7412,(R u15 Z309 15)⟩,⟨Z1349,Z4989,Z1349,Z1349⟩,⟨Z2249,Z6166,Z2249,Z2249⟩,⟨(R u110 Z3209 110),Z6860,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z585,(R Z4364 u87 87),(R Z7626 u108 108),Z585⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5191 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6404,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z6994,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),Z4614,Z7733,(R u15 Z734 15)⟩,⟨Z1897,(R Z5748 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7116,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7248 u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u36 Z2049 36),(R Z6036 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3061 127),(R Z6762 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4114,(R Z7448 u108 108),(R u1 Z414 1)⟩,⟨Z1393,Z5027,Z1393,Z1393⟩,⟨(R u110 Z2329 110),(R Z6198 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3238 63),Z6889,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4460 u120 120),Z7651,(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6453,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7015,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),Z4674,Z7758,(R u79 Z753 79)⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨(R u86 Z2797 86),Z6631,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3668,Z7134,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3974 u72 72),(R (R Z7273 u82 82) u108 108),(R u84 Z181 84)⟩,⟨Z1273,(R Z4890 u72 72),Z1273,Z1273⟩,⟨(R u106 Z2110 106),Z6099,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3110,(R Z6813 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z481 u42 42),Z4158,Z7575,(R Z481 u42 42)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5093 u87 87),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u110 Z2388 110),(R Z6224 u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3257 127),(R Z6909 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4502 u120 120),Z7677,(R u79 Z660 79)⟩,⟨Z1808,(R Z5599 u96 96),Z1808,Z1808⟩,⟨(R Z2593 u82 82),Z6507,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3498,(R Z7044 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),Z4706,Z7806,(R u79 Z788 79)⟩,⟨(R u110 Z1959 110),(R Z5869 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2882 u24 24),(R Z6683 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3729,Z7157,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7215 u82 82),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z4745 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2010,Z5984,Z2010,Z2010⟩,⟨Z2965,(R Z6726 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z262,(R Z4036 u72 72),Z7342,Z262⟩,⟨(R u26 Z1301 26),(R Z4958 u87 87),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2193,Z6140,Z2193,Z2193⟩,⟨(R u127 Z3166 127),Z6841,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4336 u87 87),Z7605,(R u79 Z545 79)⟩,⟨Z1504,Z5160,Z1504,Z1504⟩,⟨(R Z2478 u46 46),Z6291,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6979,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4552 u96 96),Z7706,(R u110 Z713 110)⟩,⟨(R u36 Z1832 36),(R Z5719 u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u84 Z2688 84),Z6564,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3578,Z7101,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7232 u82 82),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),(R (R Z4808 u72 72) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2037 36),Z6018,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3024 63),Z6747,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4086,Z7422,(R u15 Z318 15)⟩,⟨Z1361,(R Z5003 u96 96),Z1361,Z1361⟩,⟨(R u36 Z2259 36),(R Z6174 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u110 Z3215 110),Z6866,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z589,Z4424,Z7633,Z589⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5440 u87 87) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z6999,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),Z4619,Z7739,(R u15 Z741 15)⟩,⟨Z1911,(R Z5752 u96 96),Z1911,Z1911⟩,⟨Z2753,Z6599,Z2753,Z2753⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R (R Z7252 u82 82) u108 108),(R u65 Z118 65)⟩,⟨Z1142,(R (R Z4857 u72 72) u96 96),Z1142,Z1142⟩,⟨(R (R Z2078 u72 72) u100 100),Z6056,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨Z3085,Z6781,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u87 87),Z7460,(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),Z5045,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 Z2376 110),(R Z6203 u82 82),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3242 63),Z6893,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,Z4468,Z7657,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5477 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6464,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7025,Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4682 u120 120),Z7766,Z758⟩,⟨Z1937,Z5828,Z1937,Z1937⟩,⟨Z2806,Z6647,Z2806,Z2806⟩,⟨Z3682,Z7138,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3990 u72 72) u87 87),(R Z7282 u82 82),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z4899 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2121,(R Z6104 u82 82),Z2121,Z2121⟩,⟨Z3119,Z6819,Z3119,Z3119⟩⟩,⟨⟨Z496,Z4172,Z7580,Z496⟩,⟨Z1467,(R Z5100 u87 87),Z1467,Z1467⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6230 u82 82),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3261 127),(R Z6914 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z682,(R Z4517 u96 96),Z7685,Z682⟩,⟨(R Z1814 u100 100),(R Z5606 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),Z6532,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R Z7051 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4714,Z7815,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z1964 110),Z5915,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2912,(R Z6688 u108 108),Z2912,Z2912⟩,⟨Z3739,Z7170,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R (R Z7183 u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4724 u120 120),(R Z7826 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1969,Z5959,Z1969,Z1969⟩,⟨(R u49 Z2927 49),Z6708,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4006 u72 72) u96 96),(R Z7291 u82 82),(R u65 Z226 65)⟩,⟨(R u26 Z1290 26),(R Z4906 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 Z2170 106),Z6122,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,Z6826,Z3124,Z3124⟩⟩,⟨⟨Z512,Z4182,Z7588,Z512⟩,⟨Z1480,(R Z5127 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6933,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4530 u96 96),Z7690,(R Z695 u46 46)⟩,⟨(R u36 Z1821 36),Z5648,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2623 113),Z6540,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7073,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R Z7220 u82 82),Z35⟩,⟨(R u84 Z1004 84),(R Z4750 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2025,Z5994,Z2025,Z2025⟩,⟨(R u26 Z2983 26),Z6733,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4046 u72 72),(R Z7357 u108 108),(R u86 Z290 86)⟩,⟨(R u26 Z1306 26),(R Z4964 u87 87),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2236 u108 108),(R Z6151 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,Z6849,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4352 u87 87),(R Z7613 u108 108),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),Z5178,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2505 u108 108),(R Z6330 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3321,Z6985,Z3321,Z3321⟩⟩,⟨⟨Z718,Z4602,Z7716,Z718⟩,⟨(R u36 Z1837 36),(R Z5724 u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2719 49),Z6575,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7107,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7238 u82 82),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u36 Z2042 36),Z6026,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3037 63),(R Z6753 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z366,Z4100,Z7431,Z366⟩,⟨Z1369,(R Z5010 u96 96),Z1369,Z1369⟩,⟨Z2295,(R Z6188 u82 82),Z2295,Z2295⟩,⟨(R u110 Z3222 110),(R Z6877 u108 108),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z599,Z4446,Z7643,Z599⟩,⟨Z1629,(R (R Z5451 u87 87) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6431 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7006,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4634,Z7746,(R u79 Z746 79)⟩,⟨Z1920,Z5803,Z1920,Z1920⟩,⟨Z2767,(R Z6611 u108 108),Z2767,Z2767⟩,⟨Z3644,Z7126,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R (R Z7260 u82 82) u108 108),Z141⟩,⟨(R u26 Z1238 26),(R Z4872 u72 72),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2099,Z6079,Z2099,Z2099⟩,⟨Z3093,Z6806,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),Z4144,Z7487,(R u65 Z449 65)⟩,⟨(R u26 Z1407 26),Z5052,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6211 u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3250 127),Z6899,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,Z7665,(R u15 Z634 15)⟩,⟨(R u106 Z1758 106),(R (R Z5500 u87 87) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2551 49),Z6482,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z7034,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z763 15),Z4692,Z7775,(R u15 Z763 15)⟩,⟨(R u110 Z1952 110),(R Z5857 u120 120),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u63 Z2826 63),Z6667,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7146,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z7191 u82 82),(R u65 Z22 65)⟩,⟨Z934,(R Z4733 u72 72),Z7841,Z934⟩,⟨Z1978,(R Z5964 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4018 u72 72),Z7320,(R u65 Z237 65)⟩,⟨(R u26 Z1294 26),Z4915,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6130,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3151 127),Z6830,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4318 u87 87),(R Z7592 u108 108),(R u15 Z519 15)⟩,⟨Z1495,Z5137,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6256,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z6968,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4538 u96 96),Z7695,(R u110 Z704 110)⟩,⟨(R u36 Z1825 36),(R Z5657 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7079,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R Z7225 u82 82),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4759 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨(R u106 Z2997 106),Z6738,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u87 87),(R Z7391 u108 108),(R u15 Z302 15)⟩,⟨(R u26 Z1311 26),Z4985,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨(R Z3201 u46 46),Z6854,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z580,(R Z4356 u87 87),Z7622,Z580⟩,⟨(R u86 Z1535 86),(R Z5187 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),Z6346,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R Z4610 u120 120),(R Z7726 u108 108),(R u15 Z730 15)⟩,⟨Z1893,(R Z5743 u96 96),Z1893,Z1893⟩,⟨(R u113 Z2733 113),(R Z6584 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,Z7111,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R Z7245 u82 82),(R u1 Z92 1)⟩,⟨(R u86 Z1112 86),(R Z4836 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2046,Z6031,Z2046,Z2046⟩,⟨(R u127 Z3051 127),(R Z6757 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4108,Z7442,(R Z378 u24 24)⟩,⟨Z1389,Z5024,Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R Z6194 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3234 63),(R Z6884 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z608,Z4454,(R Z7647 u108 108),Z608⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5458 u87 87) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6448,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7011 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),Z4644,Z7752,(R u79 Z750 79)⟩,⟨Z1925,Z5809,Z1925,Z1925⟩,⟨(R u86 Z2788 86),Z6626,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3661,Z7130,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3955,(R (R Z7267 u82 82) u108 108),(R u36 Z159 36)⟩,⟨(R u26 Z1245 26),(R Z4879 u72 72),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R Z2107 u42 42),Z6091,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,Z6810,Z3101,Z3101⟩⟩,⟨⟨(R u26 Z462 26),Z4154,Z7571,(R u26 Z462 26)⟩,⟨(R u84 Z1429 84),Z5056,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z6216 u82 82) u108 108),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3254 127),(R Z6906 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4496,Z7670,(R u79 Z656 79)⟩,⟨Z1784,(R (R Z5506 u87 87) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2572 113),Z6492,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7041 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R Z4700 u120 120),(R Z7789 u108 108),(R u15 Z767 15)⟩,⟨Z1956,(R Z5863 u120 120),Z1956,Z1956⟩,⟨Z2860,(R Z6679 u108 108),Z2860,Z2860⟩,⟨Z3706,(R Z7153 u108 108),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R (R Z7197 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z4740 u72 72) u96 96),Z7852,(R Z940 u20 20)⟩,⟨Z2006,Z5980,Z2006,Z2006⟩,⟨(R u113 Z2955 113),Z6722,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R Z4030 u72 72),Z7332,Z247⟩,⟨(R u26 Z1298 26),(R Z4953 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6838,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4327 u87 87) u96 96),(R Z7600 u108 108),(R u79 Z539 79)⟩,⟨Z1500,(R (R Z5145 u96 96) u120 120),Z1500,Z1500⟩,⟨Z2454,(R Z6275 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z6974,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,(R Z4546 u96 96),(R Z7700 u108 108),Z709⟩,⟨(R u36 Z1829 36),(R Z5661 u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2647,Z6559,Z2647,Z2647⟩,⟨Z3574,Z7098,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R Z7229 u82 82),(R u1 Z43 1)⟩,⟨Z1037,(R (R Z4801 u72 72) u87 87),Z1037,Z1037⟩,⟨Z2034,(R Z6010 u108 108),Z2034,Z2034⟩,⟨(R u106 Z3008 106),(R Z6743 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4078 u96 96),Z7413,(R u15 Z314 15)⟩,⟨Z1350,(R Z4991 u96 96),Z1350,Z1350⟩,⟨(R u36 Z2250 36),Z6168,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3210,Z6861,Z3210,Z3210⟩⟩,⟨⟨Z586,(R Z4366 u87 87),Z7630,Z586⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6406,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6995,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),Z4616,Z7734,(R u15 Z735 15)⟩,⟨Z1899,(R Z5749 u96 96),Z1899,Z1899⟩,⟨(R u113 Z2744 113),Z6595,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7117,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7249 u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1122 86),(R (R Z4851 u72 72) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R Z6763 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4116,Z7450,(R u1 Z415 1)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨(R u110 Z2330 110),(R Z6199 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3239 63),Z6890,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4462,Z7652,(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6455,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7017 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R Z7760 u108 108),(R u79 Z754 79)⟩,⟨Z1931,(R Z5814 u120 120),Z1931,Z1931⟩,⟨(R u86 Z2798 86),(R Z6635 u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3670,Z7135,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z3976 u72 72),(R Z7275 u82 82),(R (R Z189 u72 72) u100 100)⟩,⟨Z1274,(R Z4894 u72 72),Z1274,Z1274⟩,⟨(R u106 Z2112 106),Z6100,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3112,Z6815,Z3112,Z3112⟩⟩,⟨⟨Z486,Z4160,Z7576,Z486⟩,⟨Z1447,(R Z5097 u87 87),Z1447,Z1447⟩,⟨(R u110 Z2389 110),(R Z6226 u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3258 127),(R Z6910 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4506,(R Z7679 u108 108),Z669⟩,⟨Z1809,(R Z5600 u96 96),Z1809,Z1809⟩,⟨Z2594,(R Z6514 u108 108),Z2594,Z2594⟩,⟨Z3500,(R Z7046 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z791 79),Z4708,Z7807,(R u79 Z791 79)⟩,⟨(R u110 Z1961 110),(R Z5870 u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2883 u24 24),(R Z6684 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3733,(R Z7164 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R Z7216 u82 82),(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R Z4746 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2013,Z5986,Z2013,Z2013⟩,⟨(R u26 Z2969 26),Z6728,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4038 u72 72) u120 120),Z7346,(R Z270 u22 22)⟩,⟨(R u26 Z1302 26),(R Z4960 u87 87),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2198,Z6143,Z2198,Z2198⟩,⟨Z3175,(R Z6843 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R Z4340 u87 87),Z7606,(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z5161,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2479,Z6292,Z2479,Z2479⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨Z714,Z4590,Z7709,Z714⟩,⟨(R u36 Z1833 36),(R Z5720 u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6566,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3589,(R Z7102 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z7233 u82 82) u108 108),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z4809 u72 72) u87 87),Z1049,Z1049⟩,⟨Z2038,Z6019,Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z6748 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4087,Z7423,(R u15 Z320 15)⟩,⟨Z1362,(R Z5004 u96 96),Z1362,Z1362⟩,⟨(R u36 Z2260 36),(R Z6176 u82 82),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3216,Z6867,Z3216,Z3216⟩⟩,⟨⟨Z590,(R Z4426 u96 96),Z7636,Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5441 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),Z4620,Z7740,(R u79 Z742 79)⟩,⟨Z1912,Z5790,Z1912,Z1912⟩,⟨Z2755,Z6600,Z2755,Z2755⟩,⟨Z3637,Z7121,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7254 u82 82),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z4858 u72 72) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6063,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨Z3086,Z6783,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4132 u87 87),Z7473,(R u65 Z437 65)⟩,⟨Z1400,Z5046,Z1400,Z1400⟩,⟨(R u110 Z2377 110),(R Z6204 u82 82),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3244 63),Z6894,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4470 u96 96),Z7658,(R u15 Z619 15)⟩,⟨Z1712,(R (R Z5478 u87 87) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6471,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7026,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z759 15),(R Z4684 u120 120),Z7767,(R u15 Z759 15)⟩,⟨Z1940,(R Z5832 u120 120),Z1940,Z1940⟩,⟨(R u63 Z2808 63),Z6651,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3684,(R Z7140 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3992 u72 72) u87 87),(R (R Z7284 u82 82) u108 108),(R u1 Z211 1)⟩,⟨(R Z1285 u90 90),(R Z4900 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,Z6106,Z2135,Z2135⟩,⟨(R Z3120 u108 108),Z6820,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4174,Z7581,(R u106 Z498 106)⟩,⟨Z1470,(R Z5101 u87 87),Z1470,Z1470⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6231 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3263 127),(R Z6915 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R Z4518 u96 96),Z7686,Z688⟩,⟨(R Z1815 u100 100),(R Z5607 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2609 49),Z6534,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R Z7052 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4716,Z7816,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z1965 110),(R Z5935 u108 108),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u49 Z2914 49),Z6702,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3741,Z7171,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31108 ok31108)
