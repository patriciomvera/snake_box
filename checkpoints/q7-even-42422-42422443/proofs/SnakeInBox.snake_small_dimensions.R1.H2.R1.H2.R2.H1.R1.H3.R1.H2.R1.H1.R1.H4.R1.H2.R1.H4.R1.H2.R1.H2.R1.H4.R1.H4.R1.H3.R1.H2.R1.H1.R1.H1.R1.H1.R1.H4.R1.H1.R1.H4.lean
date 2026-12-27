import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1008892084881031196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1098969576328626214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454313395251101828) (lf 1117009268907638868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349415) (lf 7822203208151649861676) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 7231871349203642138632) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 1062960569982206000) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 819734302119346192) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825541145) (lf 9298167915131978907694) (lf 3825541145) (lf 3825541145)) (node (lf 68725718491165) (lf 8707610877302113878028) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 16375513148) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 819750793317302296) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 1135017065582559304) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 828743699055116308) (lf 16443547845) (lf 16443547845)) (lf 3440943))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 1134992876326748188) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231057) (lf 14966784056) (lf 5302231057) (lf 5302231057)) (node (lf 62129722695729) (lf 828755793683021866) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624500363) (lf 79172353589264) (lf 13624500363) (lf 13624500363)) (node (lf 26941055115281) (lf 9298059827641410191404) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098999269653364884) (lf 7305712368694143107080) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775456441) (lf 1044932977064640562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 9150485859658302554128) (lf 14161207443) (lf 14161207443)) (node (lf 137451504287914) (lf 8265069186607118663734) (lf 137451504287914) (lf 137451504287914)) (node (lf 794719) (lf 1044912086343614476) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 120959433146436) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 113254932774936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047028805) (lf 117655261069388) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 8117396136133673811988) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1220741) (lf 107212048302096) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 9297942731852075089960) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096273) (lf 990902975072010314) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 134151828045866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 7379454313390888255504) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 9150593961442522431532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 7453367386077380771848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 108863999754296) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558232961156) (lf 9150539902853831098384) (lf 116558232961156) (lf 116558232961156)) (node (lf 2097336) (lf 102262098198586) (lf 2097336) (lf 2097336)) (node (lf 876645) (lf 7453367388276404027404) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 127556905664586) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 123152819290136) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 9298167932724164952142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425576) (lf 115458653700116) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 900827140072210486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 8265069178910537269288) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211795902611) (lf 7231754255613330292744) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 491568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 7895981161854204739600) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 927837185985052718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 8707854069482969071624) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 1044942872669356092) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 85769423388696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681115941660810297348) (lf 1117002666804346952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8707908114877520871436) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 134155988795496) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 7822203199355556839452) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 1008926170815397978) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 91263492030502) (lf 15772246187) (lf 15772246187)) (lf 3244381)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 8265069172313467502620) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 9932890132) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817644) (lf 9002893904764476096550) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1138699) (lf 1117015865977405536) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 9150368781461153497132) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 6789167505832317108232) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 15570108464) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170760) (lf 819734304535265296) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416639145) (lf 837769591349788726) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 765688906493804556) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 1099005860212703292) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 95665028186136) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 981897974504865868) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 909808493555744788) (lf 7047274535) (lf 7047274535)) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 774711499985092648) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096335) (lf 909834883244310596) (lf 7584096335) (lf 7584096335)) (node (lf 1990771) (lf 828755793951522858) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 6420169578360718196752) (lf 24740957921293) (lf 24740957921293)) (node (lf 91882494582086001678942224) (lf 981879282807177260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426781003847) (lf 7231952413996934955016) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 127555295051826) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 981863889644388368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 8265105215404137693238) (lf 4094124061) (lf 4094124061)) (node (lf 1843423) (lf 7231952416195958210572) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 8560280149878373056580) (lf 17249050849) (lf 17249050849))) (node (node (lf 990878240020267148) (lf 136347495530520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147973) (lf 123152819290188) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1044916484390223892) (lf 66527500509225) (lf 66527500509225)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 123158389325848) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 8264979106917989695528) (lf 96218878664843) (lf 96218878664843)) (node (lf 12396716473472877428752) (lf 1062964968028889170) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 8121131123) (lf 828760191729549360) (lf 8121131123) (lf 8121131123))) (node (node (lf 6346382602072256233604) (lf 7895963147455695224848) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094058517) (lf 9298276000423524368428) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357961242) (lf 8707745983091911983112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 115461069619256) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 8265123208911926280208) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 8265096210403906191418) (lf 565315) (lf 565315)) (node (lf 942147) (lf 9002893890470824935436) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 8707908148962381332554) (lf 3211529) (lf 3211529))) (node (node (lf 999887088542466190) (lf 1135043453861691416) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120410416439435) (lf 963886876006727764) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 127553281785876) (lf 1925227) (lf 1925227)) (lf 3162451))) (node (node (node (lf 79791760533807327459983364) (lf 927851487487967304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 9298113868637915480104) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 8707493781512778776584) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513108) (lf 134148203708464) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 9150359758868735950864) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669463) (lf 1116988373153185838) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 666609713886167052) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 1044943972181000252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 900812289282998296) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 7896161336625625464904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852597349) (lf 6789149498030877360148) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 7379535384781250838556) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 1135030259722092640) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478765) (lf 6789203551122010554406) (lf 68726792478765) (lf 68726792478765)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 9150539909450900865052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978770998051014) (lf 11409285162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 120957419880486) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 774698303697911824) (lf 9597722763) (lf 9597722763)) (node (lf 130853629149326) (lf 819749697698054188) (lf 130853629149326) (lf 130853629149326)) (node (lf 117112149942421) (lf 74770817613832) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 1062970465587003440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 7822257235954015617040) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 900819988549009462) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 8560054939110678544396) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 111063828348996) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 100063074762776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 963886874261880908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1062930883168043028) (lf 15638257863) (lf 15638257863)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 9150359772062875484200) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583932489) (lf 1044942872669577284) (lf 7583932489) (lf 7583932489)) (node (lf 16846332147) (lf 990885382684377130) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000833945388945089052676) (lf 7822122127965194256400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 1135001672419475500) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 882780298319200264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531563521933496) (lf 12348522552) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677893637) (lf 1134986279256686608) (lf 1677893637) (lf 1677893637)) (node (lf 8389107757) (lf 1116992771199991862) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 8707691942095406694412) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 9003056050843736145988) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 1117005965339246616) (lf 778273) (lf 778273)) (node (lf 127556839325892) (lf 138546787516492) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 7748515297854340235284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 927848736091652124) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 8265042157312772997160) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 16375513183) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389599349) (lf 101159096746032) (lf 8389599349) (lf 8389599349))) (node (node (lf 774704907278172292) (lf 9297915697060171284496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852236857) (lf 819750797209681966) (lf 7852236857) (lf 7852236857)) (node (lf 121510733373595) (lf 9002902895471056437256) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 129754720993336) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 9298167898639304491024) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 8707773006888699510796) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 129756465823826) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 8264898035527627112476) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 9298167936022699835476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 8707854076080038838292) (lf 16040960235) (lf 16040960235)) (lf 3375445))) (node (node (node (lf 110510650499207) (lf 113262784528460) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723149) (lf 9150593959243499175976) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 6567707497755597504520) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 990899676335603760) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140973577) (lf 783705505100316688) (lf 1140973577) (lf 1140973577)) (node (lf 1107986675685179542) (lf 8265096203806836424750) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057749) (lf 7453151215494289850380) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 1044946171204288572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361555) (lf 1116985074618007576) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276495052932) (lf 9298113886230101524552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 7748380189865518874644) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 11544100996) (lf 900805692481929244) (lf 11544100996) (lf 11544100996)) (node (lf 5167947789) (lf 666609717040283660) (lf 5167947789) (lf 5167947789)) (node (lf 68726792233005) (lf 8707691956389057855526) (lf 68726792233005) (lf 68726792233005)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 9298140883638609985564) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 882806688410271800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 8707854085975643488294) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 79169937670160) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 7600959372857044434988) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 1044909887320358920) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259417144) (lf 828760191998033970) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 7600959357463881646096) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1008906378532192310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 882782497342357516) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058960071049438) (lf 9002920942854914785348) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663781805736230924) (lf 927851479636181016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 1117009263874179148) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 97866467393556) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 878296495001272336) (lf 13221568645) (lf 13221568645)) (node (lf 15637749897) (lf 7822203205952626606120) (lf 15637749897) (lf 15637749897)) (node (lf 7583932433) (lf 1044943972181205062) (lf 7583932433) (lf 7583932433)) (node (lf 16577880243) (lf 8707746001783609655338) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136398098436) (lf 9150287701274697891856) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102266796662930) (lf 954857686519414828) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951430) (lf 990866690986704904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 1098979471933276216) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 9150512881256066826256) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 900822187572265018) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 9395732492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 1135023662652096536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325832) (lf 8265105228598277226574) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 8707745989688981749780) (lf 136904835899593) (lf 136904835899593)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 94565516730412) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 1008898681950797864) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102158438020455122562727954) (lf 6124949611188743929864) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 107756703416368) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 7379472327789397770256) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 9150422825756193669166) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9002956938666584981512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 9003056044246666379320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 963870385950048390) (lf 774704900767711256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 963880277192048712) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 127558113624156) (lf 3408153) (lf 3408153))) (node (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 5167996997) (lf 8265123247394833252438) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 9003074038853966594068) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 138551552344140) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125901) (lf 9298275998224501112872) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 81372987424776) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 13288128560) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 783705507516235792) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 8265105211006091182126) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 6789149493632830849036) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256988) (lf 1044950569250865212) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 954857684640038936) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1008916275210747976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908965) (lf 765693303735009300) (lf 1908965) (lf 1908965)) (lf 3162411)) (node (node (lf 15302230148) (lf 927827290380402716) (lf 15302230148) (lf 15302230148)) (node (lf 59929625468997) (lf 9396019212) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630434348) (lf 11140562982) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 85769423781916) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214727) (lf 891794096455729172) (lf 5302214727) (lf 5302214727)) (node (lf 138554371817700) (lf 7453367402570055188518) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 900812293645844612) (lf 1008923977362178134) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189316623) (lf 7895990184446622285868) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 91268592222216) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 14093533232) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 7600878292670588829712) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639529) (lf 1116988373153480750) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983244) (lf 9002758782482003574796) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974943) (lf 1044956066809086012) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 837765192095219736) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 9298276015816687157320) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 81367887380500) (lf 2007269) (lf 2007269)) (lf 3506479))) (node (node (node (lf 873778601320824964) (lf 3416479) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339370061833) (lf 9298275991627431346204) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510207049) (lf 778300) (lf 6510207049) (lf 6510207049)) (node (lf 8657969261) (lf 93462515286058) (lf 8657969261) (lf 8657969261))) (node (node (lf 7453250302387237781643) (lf 1116971880478343184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 927836086473424940) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098995421161226388) (lf 7453286321284087955464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283625) (lf 1062947375842558002) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013756563) (lf 9298059812248247402512) (lf 12013756563) (lf 12013756563)) (node (lf 137451504287898) (lf 927841586313281590) (lf 137451504287898) (lf 137451504287898)) (node (lf 778331) (lf 1062926485121531916) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 127556503011396) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117288054694580748428) (lf 116553870311448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899512329) (lf 1008926169741606988) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 9002839851673342902292) (lf 66528037642313) (lf 66528037642313)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 107214866432024) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 819747496258879528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473472877428808) (lf 1044946171204460618) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 2007157) (lf 8707854088174666743850) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 756683907336044560) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094107699) (lf 9298167914032467279916) (lf 4094107699) (lf 4094107699)) (node (lf 1794139) (lf 7748515291257270468616) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 111063023042616) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 9298113855443775946768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2097312) (lf 1116994970222952506) (lf 2097312) (lf 2097312)) (node (lf 876647) (lf 107761535320076) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 129755928952906) (lf 3449251) (lf 3449251))) (node (node (lf 1269911) (lf 1117015860944044056) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 1117005965339525198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1049465172316979368) (lf 8117513229723985657876) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211601))) (node (node (node (lf 1122313) (lf 1116999922454822970) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 927833889731887144) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361361107) (lf 76974940848136) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 120952453562416) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 8043555114444149587984) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 954858784151928878) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 9003056017858387312648) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 1062957271447273532) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428896601853558792) (lf 1116978477548142616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115943859833552900) (lf 1135017065582264392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1089999768121016514) (lf 9003056020057410568204) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3391773) (lf 134156257230956) (lf 3391773) (lf 3391773))) (node (node (lf 1843361) (lf 8264925057125391384604) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 9150593986731289870426) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 882796790993518630) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 100617059360903) (lf 927827292662120476) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1044916484390510612) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598572) (lf 9002920926362240368678) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885787659) (lf 1135030264486920288) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 7379517379178834346028) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 765686707470549000) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 15838576688) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662154376) (lf 9150404794865009737744) (lf 87970662154376) (lf 87970662154376)) (node (lf 16711622839) (lf 900819986133090358) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 7231889365801174908940) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 1099008059235991612) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 1116988373152940056) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 1008919572671742028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 9932505108) (lf 6912794663) (lf 6912794663)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 12416524455) (lf 7600833269868454576168) (lf 12416524455) (lf 12416524455)) (node (lf 6510206993) (lf 945863680263340100) (lf 6510206993) (lf 6510206993)) (node (lf 7852679251) (lf 101166478721066) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 7379400270195359711248) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795094032) (lf 1008900880974053420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 7453313342881852227592) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284712) (lf 129754318340146) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 1008885487811264528) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 8265123229802647207990) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 7453313345080875483148) (lf 1827035) (lf 1827035)) (node (lf 2105597) (lf 8707854102468317904964) (lf 2105597) (lf 2105597))) (node (node (lf 990879889489035404) (lf 138546787221528) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 110514274869385) (lf 1117015860944044108) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820872) (lf 1062930883168141332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 136352529055768) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 900812289551695912) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716473472877395984) (lf 14764728412) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 68727329415253) (lf 97860561813552) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 702640716170477700) (lf 8264898028930557345808) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236851) (lf 6863008546213539004462) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 9002893888271801679880) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 8560235107285029503032) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 981863891120898064) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 954865383100809274) (lf 581699) (lf 581699)) (node (lf 942115) (lf 108861046964236) (lf 942115) (lf 942115)) (node (lf 3227913) (lf 9003074068540780544074) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 6346436651858344083484) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 8265123246295321624660) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 129752305074196) (lf 7315742795) (lf 7315742795)) (lf 3195219))) (node (node (node (lf 79791760605864921497911300) (lf 954873085252239432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 8265105207707556298792) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929188018558074372242) (lf 9002641686692668473352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 891820483057057840) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 1187857) (lf 1187857)) (node (lf 828762948696850582) (lf 1135002771931103278) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398229021) (lf 6789068428839538032652) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719085) (lf 1062958370958917692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 92364077334552) (lf 3959660571) (lf 3959660571)) (node (lf 954873085387358340) (lf 8043735289215570313288) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 747678906030800916) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 11611218053) (lf 837755297698627612) (lf 11611218053) (lf 11611218053)) (node (lf 59928551710733) (lf 1135043453861691504) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 7453286337776762372134) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 9298113862040845713436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 999912930287337614) (lf 516144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 127554489745446) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 783705503086870544) (lf 10403029131) (lf 10403029131)) (node (lf 130853629116558) (lf 837764093791649836) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470319253) (lf 882780298319101960) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943288) (lf 1098999263142838320) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 8264979093723850162192) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 954863182198439990) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 8707628891700623392780) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 8117477227315245695044) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 102259682131992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 981901273039798348) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1098959680723877908) (lf 15638257831) (lf 15638257831)) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 9297933724652820332584) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167980561) (lf 1062957271447494724) (lf 5167980561) (lf 5167980561)) (node (lf 16443662547) (lf 1044928579018129450) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 8043483056850111528976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 8265069181109560524844) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 891787497708158984) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 990893079265771576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5704458261) (lf 7822347307946563190800) (lf 5704458261) (lf 5704458261)) (node (lf 8389107741) (lf 900822185156345914) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695200) (lf 882782497342455820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 9003074065242245660740) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1008922871206674456) (lf 221207) (lf 221207)) (node (lf 110514207752328) (lf 1135043453861691468) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205353373736) (lf 107762072190996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 837765199746654346) (lf 900812291967615016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033483997203) (lf 1062970465587028060) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121131093) (lf 12348489776) (lf 8121131093) (lf 8121131093))) (node (node (lf 774704907479523460) (lf 6420241635954756255760) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7852204053) (lf 9150404811357684154414) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 111059801817096) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 134152767569976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 1116971880479064080) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 9298276008120105762874) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9002920912068589207564) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 134154512400466) (lf 3244301) (lf 3244301))) (node (node (lf 2214797329) (lf 756690506821730332) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1117009263874408532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 9003001981259928535060) (lf 16846266603) (lf 16846266603)) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 7516815395) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973856059404) (lf 9298167911833444024360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 666607515668217864) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 1044942872669356080) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3288473615) (lf 7822203192758487072784) (lf 3288473615) (lf 3288473615)) (node (lf 1107986125593821334) (lf 954858786031042606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555767837) (lf 81373255860236) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 1062960569982206012) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 783720896249823256) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 91269397528596) (lf 15906709733) (lf 15906709733)) (lf 3211559)) (node (node (lf 15302230184) (lf 8265042150715703230492) (lf 15302230184) (lf 15302230184)) (node (lf 7315628109) (lf 828739303625916428) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630988) (lf 9002839861568947552294) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1008892085954936860) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231113) (lf 909828286174543928) (lf 5302231113) (lf 5302231113)) (node (lf 16040714415) (lf 8707908129171172032550) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 927820693310210064) (lf 13624270987) (lf 13624270987)) (node (lf 26941189333009) (lf 8265042159511796252716) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 1098953083654111240) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710125199416) (lf 101167015591986) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 8043681215233716191248) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 100063074943030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 909804095509233676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 115461874925636) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 1008916274136809496) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028807) (lf 1135023662652096588) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 8117369114535909539860) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 900827137522073616) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 8264925063722461151272) (lf 128105521160329) (lf 128105521160329)) (node (lf 7584096329) (lf 1062958370959122502) (lf 7584096329) (lf 7584096329)) (node (lf 16846315731) (lf 115460130095146) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 9297861653864642740240) (lf 86321394720907) (lf 86321394720907)) (node (lf 133053390700723) (lf 963864885774172204) (lf 133053390700723) (lf 133053390700723)) (node (lf 999917328870719638) (lf 1044909887320457224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 7453367412465659838520) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 9298086833846011674640) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 9298059835337991585850) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 1044912086343712780) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3252619) (lf 129755660517446) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 1008923970718318616) (lf 1319067) (lf 1319067)) (node (lf 127556839309448) (lf 8265123242996786741326) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 9002893894868871446548) (lf 128108474212521) (lf 128108474212521)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 107213927350316) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422538) (lf 92366493548584) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020456222074355730) (lf 6272523563778688778248) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 108856349261872) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 774698305845559312) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 7822320302841473335342) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 127552476479496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 909834881834975292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759285257) (lf 783712100156669976) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943860034904130) (lf 981894675969966152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 129757136912476) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 774704905331245084) (lf 1319069) (lf 1319069)) (node (lf 6241755211) (lf 1008923971792142422) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 765703200144965670) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 110512261177481) (lf 1008919579315667022) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 6715398563727063498796) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 8707529810309797806088) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 1044943972181000240) (lf 16712130803) (lf 16712130803))) (node (node (lf 3288473609) (lf 9150368766067990708240) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 8265123225404600696878) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 747674507984289804) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 14764703804) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 1008900880973791256) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 765693304540315668) (lf 16443613413) (lf 16443613413)) (lf 3195179)) (node (node (lf 1368103) (lf 954848888547278876) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1044912086343999500) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824868412175078228012) (lf 990883183661121574) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 1116978477548535836) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 909808494965243924) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 7748515307749944885286) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 900812294115631238) (lf 1008926176385433690) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 91277957943850287122137102) (lf 8264925065921484406828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1098993765584617520) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 7822239221555506102288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 1135002771931398190) (lf 8120639513) (lf 8120639513)) (node (lf 123709890978005) (lf 765688905688498188) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138689183988937637950) (lf 1062970465587003452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 95662612267032) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 954876376337989708) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 882786895388868628) (lf 1876165) (lf 1876165)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 6420241649148895789096) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583948873) (lf 120952655151164) (lf 7583948873) (lf 7583948873)) (node (lf 7584194609) (lf 11408900138) (lf 7584194609) (lf 7584194609))) (node (node (lf 1155085) (lf 6198808649475800924176) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 954857684640301100) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269653250196) (lf 8707664918298619166728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 1098976173398392882) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 927820693310636048) (lf 14161240211) (lf 14161240211)) (node (lf 137451504222362) (lf 8265096208204882935862) (lf 137451504222362) (lf 137451504222362)) (node (lf 778327) (lf 1098955282677366796) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 129755526299716) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 123151745384472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259970569) (lf 119854284357708) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 882786895388966932) (lf 66528037642281) (lf 66528037642281)) (lf 3195205))) (node (node (node (lf 1613957) (lf 109964249595928) (lf 1613957) (lf 1613957)) (node (lf 90068884532266470469812234) (lf 9150404808059149271080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396644405983100600336) (lf 1062960569982378058) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 68727597867123) (lf 8707908131370195288106) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293082253) (lf 7600815242275805528080) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825623061) (lf 1116987273641852972) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 107761266884616) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8117477220718175928376) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747780) (lf 8265105194513416765456) (lf 116558702747780) (lf 116558702747780)) (node (lf 17181376672) (lf 1135009369000869946) (lf 17181376672) (lf 17181376672)) (node (lf 942183) (lf 8117450174931155845132) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 134153975529546) (lf 3383707) (lf 3383707))) (node (node (lf 1269903) (lf 1135030259721961496) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1135020364117442638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129196200) (lf 9002956945263654748180) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 1135014320964337722) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 8265096200508301541416) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410819158163) (lf 8117197971152999383048) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 127550328635440) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 8264916043329066860560) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 1008901980485681198) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 9003074032256896827400) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 1098986069003108412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 774711497837576216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125908377215173) (lf 8265069196502723313736) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 9003074034455920082956) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 9003056064037875679324) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 783712104586002460) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 9298167939321234718810) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 11140464678) (lf 1941613) (lf 1941613)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 8265096193911231774748) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717199) (lf 1062930883168428052) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554371768492) (lf 115459861659686) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5033271307) (lf 702640708586242064) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 819749695282135084) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330785941) (lf 8707628889501600137224) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 16375513136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 7379535378184181071888) (lf 1204243) (lf 1204243)) (node (lf 136901614297257) (lf 7822320307239519846454) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 7305676342096147333132) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 7453376426261984362564) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 100060658843672) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 113257214492748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 990873288056373268) (lf 16040927463) (lf 16040927463)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 8264916056523206393896) (lf 11342766217) (lf 11342766217)) (node (lf 7583948817) (lf 13154115652) (lf 7583948817) (lf 7583948817)) (node (lf 7852679219) (lf 882798990016872490) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217707533) (lf 702640711807500304) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914660876304) (lf 94565516804140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12617996332616565440534) (lf 101164197019656) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445854497302812360888) (lf 134152364916786) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946361877) (lf 79172354015248) (lf 1946361877) (lf 1946361877)) (node (lf 68723570860061) (lf 1008906379606097974) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 101164465455116) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9003002007648207601732) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 1008919572671741976) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 1135030259721961548) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 1098959680723976212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 7600959370658021179432) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 15570108511) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 11945787440) (lf 8389566579) (lf 8389566579))) (node (node (lf 774698310208405636) (lf 756683909751963664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154901) (lf 819750794793762862) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439131) (lf 108860778528776) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 120958627840056) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1008885488885170192) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 8265105217603160948794) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 111060070252556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 120960372670546) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 7379454319987958022172) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 1008922872280514644) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3227987))) (node (node (node (lf 79791760605869319544422404) (lf 109964249923656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 8265123222106065813544) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206032956583854226) (lf 6124985639985762959368) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 909834881834975280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175854093) (lf 6715398548333900709904) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685277862) (lf 8265069182209072152622) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605853) (lf 666609714691473420) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 13556596796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 1008898681950502936) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 8265096218100487585864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 7231871355800711905300) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 15369347241) (lf 8264979100320919928860) (lf 15369347241) (lf 15369347241)) (node (lf 6241755205) (lf 9127583752) (lf 6241755205) (lf 6241755205)) (node (lf 68727060930605) (lf 7453313359374526644262) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 8265105201110486532124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1071978770998050958) (lf 778288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 129753513033766) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 819734300642705424) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 837764096207568940) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 9127198728) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259515448) (lf 1099005860212703280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 837748703044780048) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 963870381587398710) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 801717702841729036) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 8560199085085080240196) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 1008908577555300376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528773) (lf 1008922871206674508) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 6789203541226405904404) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 12416524425) (lf 7379481348182792060968) (lf 12416524425) (lf 12416524425)) (node (lf 7584096333) (lf 909835982755938374) (lf 7584096333) (lf 7584096333)) (node (lf 16443662515) (lf 1062942977796046890) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017453136398098442) (lf 8264843985735028801552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 133603213631667) (lf 927836088755142700) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 909801896486076424) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 1044936275599523896) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5704491029) (lf 8265069165716397735952) (lf 5704491029) (lf 5704491029)) (node (lf 68723570745373) (lf 7822320309438543102010) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 891789696731414540) (lf 140752589668572) (lf 140752589668572)) (node (lf 3187075) (lf 111063962566726) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 116555749425176) (lf 778267) (lf 778267)) (node (lf 1044945627757707400) (lf 8265096221399022469198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 8117450179329202356244) (lf 136904835915977) (lf 136904835915977)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 900827139132686376) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430763) (lf 9150485872852442087464) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102158438020456222141603906) (lf 1062977062656868447) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329300565) (lf 1062950674377408560) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171471) (lf 6715389541134645952528) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 8264979110216524578862) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 8707773004689676255240) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 8707854095871248138296) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 1134986279256981520) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 927851479636213832) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 9003002015344788996178) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 774704902915325980) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 1135023662652325972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 8707908119275567382548) (lf 15906726091) (lf 15906726091)) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 7516815427) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234445) (lf 1116985074618597416) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 7231790284410349322248) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 1062957271447273520) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 7895990169053459496976) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9150539919346505515054) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 8707529812508821061644) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606910172) (lf 1098989367538040892) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550643867) (lf 900814488306286616) (lf 12550643867) (lf 12550643867)) (node (lf 56630151028807) (lf 8265123239698251857992) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443580645) (lf 8707610881700160389140) (lf 16443580645) (lf 16443580645)) (lf 3227943)) (node (node (lf 125355869667460) (lf 900805694897848348) (lf 125355869667460) (lf 125355869667460)) (node (lf 6241755149) (lf 882782499154460684) (lf 6241755149) (lf 6241755149)) (node (lf 110016824881924623630630956) (lf 882796790993616934) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510207053) (lf 12348547128) (lf 6510207053) (lf 6510207053)) (node (lf 1076488969238724782) (lf 9003056034351061729318) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476885643) (lf 954842291477086224) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 900814490990870572) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364932) (lf 801715504489578504) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554793) (lf 9002839868166017318962) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 8265042144118633463824) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 1116992771199696950) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471708) (lf 9395634188) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067569) (lf 8117513256112264724548) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 109958679560216) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899528713) (lf 981902372551442508) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 828743699323617300) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 1155205) (lf 927848735286345744) (lf 1155205) (lf 1155205)) (node (lf 1044936279962468488) (lf 783718701655769128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510157841) (lf 945866978798223434) (lf 6510157841) (lf 6510157841)) (node (lf 16846315699) (lf 127554758180906) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743115) (lf 6346436645261274316816) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122240658) (lf 981879284283686956) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108007568553951382) (lf 1062924286098374664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 107764488110136) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 8265096187314162008080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248493729) (lf 981886979388571706) (lf 17248493729) (lf 17248493729)) (node (lf 140752589668512) (lf 1062926485121630220) (lf 140752589668512) (lf 140752589668512)) (node (lf 3285391) (lf 134153707094086) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1008926169741606936) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 1008919573745631310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835670185) (lf 111060607123476) (lf 136904835670185) (lf 136904835670185)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 900827139535339566) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1116985074618302504) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 630578717843881992) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 111055640952880) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 7600833256674315042832) (lf 11745239183) (lf 11745239183)) (node (lf 93694038668630720082395158) (lf 8265042160611307880494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 129751499767816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 13153894460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 85767007469592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926090784102505085681668) (lf 1008916274136842312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 134149814779916) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 134155183489116) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 6862972507520915324956) (lf 15100813469) (lf 15100813469)) (node (lf 7315497035) (lf 9150593984532266614870) (lf 7315497035) (lf 7315497035)) (node (lf 16846250187) (lf 93469628776486) (lf 16846250187) (lf 16846250187)) (lf 3359067))) (node (node (node (lf 756683911430455428) (lf 113262784806990) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129753983303820) (lf 7379481350381815316524) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158293) (lf 9002677715489687502856) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 1098987168514752560) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 9297942718657935556624) (lf 3288604689) (lf 3288604689)) (node (lf 31339772715033) (lf 1008901981559586862) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995575837) (lf 7231871351402665394188) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 15570108476) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 94565516541976) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 9298167929425630068808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 93468420816916) (lf 15906676933) (lf 15906676933)) (lf 3326251)) (node (node (lf 30239724216359) (lf 963856087936237596) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 1062926485121916940) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 1044926379994873894) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3228009))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 1134992876326453276) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 945837291984273428) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307833233580) (lf 107763280150566) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900812294115631236) (lf 123158389456992) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 96218744414351) (lf 783720900679024684) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 9002758780282980319240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 14764703792) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 8264961079325340647440) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279021593) (lf 9298276001523035996206) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 6789167508031340363788) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1062977062656868412) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 1008901980485435416) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 963883575726948428) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 891794094777827348) (lf 7047274567) (lf 7047274567)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 7379472340983537303592) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198289) (lf 891820484734795844) (lf 5302198289) (lf 5302198289)) (node (lf 7584161841) (lf 1098971775351783466) (lf 7584161841) (lf 7584161841))) (node (node (lf 24740152582155) (lf 6346382602065745772560) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695639569) (lf 963864884029259820) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 828737102253850632) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 120958225186866) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161436819) (lf 954842291477512208) (lf 14161436819) (lf 14161436819)) (node (lf 1126002723126591642) (lf 954863184077553718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 828739301277106188) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 134153572876356) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084556) (lf 7516815384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047028745) (lf 1135026961187029068) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 9932603412) (lf 62129453998121) (lf 62129453998121)) (lf 3227973))) (node (node (node (lf 1105927) (lf 116561319460888) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 837761894768394280) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716463577138528272) (lf 14093639762) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528306159701) (lf 9003056036550084984874) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95118293049477) (lf 7822176171160722800656) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852204083) (lf 1135001672419770412) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978075) (lf 8560172030501967134728) (lf 67626206978075) (lf 67626206978075)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 963849492611383312) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 8707745985290935238668) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 8707854105766852788298) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 136347495825432) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 8265105231896812109908) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020815994978472) (lf 120956211920916) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260753))) (node (node (node (lf 40133852274697) (lf 109964249628744) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723179) (lf 9150539916047970631720) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 8559919828922833928200) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 129749620326448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 774698308261478416) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 95665028431918) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 6124985642184786214924) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 13288128572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 783718697226534936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 117111478853765) (lf 927851481917931592) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 747678905225494548) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 9003074078436385194076) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 819740899189112860) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 1117015860944175200) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478797) (lf 1098969576328527910) (lf 68726792478797) (lf 68726792478797)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 954848890426392604) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532684431) (lf 11140849702) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 9002956955159259398182) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 756683904919994384) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149350) (lf 8264961094718503436332) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470319301) (lf 801715503818473480) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1044956066809086000) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 837748700628860944) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 8265042165009354391606) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 93467883945996) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 1008906378532012056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466154191170060422) (lf 1117005965339246668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1044916484390125588) (lf 16577798375) (lf 16577798375)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 774711502401011752) (lf 15637749927) (lf 15637749927)) (node (lf 6510190665) (lf 990899676537126980) (lf 6510190665) (lf 6510190665)) (node (lf 16577896691) (lf 11408998442) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 7600761199080276983824) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1116987273641558060) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 8707691939896383438856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 8707854092572713254962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 1116971880478769168) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9150593966940080570422) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 8117396131735627300876) (lf 1827023) (lf 1827023)) (node (lf 2105593) (lf 8707908145663846449220) (lf 2105593) (lf 2105593))) (node (node (lf 270359) (lf 113257214492696) (lf 270359) (lf 270359)) (node (lf 128106595131529) (lf 136347495825484) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 7453367392674450538516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 107212853313564) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 7822320299542938452008) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618231379) (lf 15838576735) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 990889780730806320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907479523466) (lf 9150341744470226436112) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094107669) (lf 8264961095818015064110) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139083) (lf 8560181037701221892104) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 127555697705016) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 9150593946049359642640) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 1008908578629353530) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8117477196528920117260) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 127557442535506) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 756690504405811228) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 9150593983432754987092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 8560280123490093989908) (lf 7181262891) (lf 7181262891)) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 1135017070347386952) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416781) (lf 1008898683024703528) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206034056095482002) (lf 666607514862911496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 13153894448) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26939175854089) (lf 7379481334988652527632) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986675685277846) (lf 927837188266770478) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555767885) (lf 7231790286609372577804) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664527069) (lf 990902974870536252) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 92366493253656) (lf 6107389979) (lf 6107389979)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 7453232284685629177876) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 15369314437) (lf 9150422815860589019164) (lf 15369314437) (lf 15369314437)) (node (lf 7315497029) (lf 1062924286098661384) (lf 7315497029) (lf 7315497029)) (node (lf 62129722466349) (lf 101166210285606) (lf 62129722466349) (lf 62129722466349)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 8265123215508996046876) (lf 1384489) (lf 1384489)) (node (lf 1071978770998018190) (lf 11946156082) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 134151559610406) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 900799095143333904) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 900814488574951468) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 990866690986606600) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466164280) (lf 1099008059235991600) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 900799095412162576) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 981884780365316150) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520916) (lf 76969840869388) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 8707773037675025088580) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 1116994970222805016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259987013) (lf 116555749425228) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 801722101559345172) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 1122437) (lf 109964249595939) (lf 1122437) (lf 1122437)) (node (lf 15637881001) (lf 783718699239850024) (lf 15637881001) (lf 15637881001)) (node (lf 6510190609) (lf 13288333382) (lf 6510190609) (lf 6510190609)) (node (lf 16577880275) (lf 107763548586026) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136196747268) (lf 702640714223419408) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213598867) (lf 8265096202707324796972) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 9127297032) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1062950674377441336) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 927820695592353808) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 8265042167208377647162) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 909804095509331980) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195139) (lf 115462009143366) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 1117009263874179096) (lf 778263) (lf 778263)) (node (lf 1044945627757707400) (lf 954876378217087054) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 8560172037099036901396) (lf 128108608430249) (lf 128108608430249)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 94565516541987) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 927833887450169384) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102158438002440724053245970) (lf 5460866824533992112136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 1098979471933243440) (lf 8389566549) (lf 8389566549))) (node (node (lf 3154255887) (lf 6862963493724590800912) (lf 3154255887) (lf 3154255887)) (node (lf 1387172460931514388) (lf 837765195719196718) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9224371956933029675210) (lf 9002920909869565952008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 8707908139066776682552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 9298275985030361579536) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 954873077803089992) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 120955675049996) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 9003074072938827055186) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 7822194192156302082076) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 9298276022413756923988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 9003056024455457079316) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 110510650499205) (lf 13087146060) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218155) (lf 1134999473396514856) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 7748299118475156291592) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098986069003108400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 8264925050528321617936) (lf 1140957193) (lf 1140957193)) (node (lf 3825655849) (lf 9298113871936450363438) (lf 3825655849) (lf 3825655849)) (node (lf 53332555702301) (lf 6272640659568023879692) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548161054703836) (lf 14093533244) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698127515) (lf 94563100622872) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 981894677446475848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 9002758786880050085908) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 15302197380) (lf 9298059818845317169180) (lf 15302197380) (lf 15302197380)) (node (lf 7315496973) (lf 909804096918732812) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 909818389160493094) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342691)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 9298167905236374257692) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583948877) (lf 12348809272) (lf 7583948877) (lf 7583948877)) (node (lf 7584194665) (lf 9003074048749571244070) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624369291) (lf 1008885487810838544) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 9150485875051465343020) (lf 62125695688721) (lf 62125695688721)) (node (lf 990909030104334484) (lf 7231925392399170682888) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775554745) (lf 11945869362) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 900799097828081680) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 1135007169977614390) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 990868890009862156) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9002956971651933814852) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 1117002666804314136) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 1008923970718318668) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 101165002326036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150368779262130241576) (lf 1400875) (lf 1400875)) (node (lf 7583899665) (lf 13556768842) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 129753781469226) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 6420223621556246741008) (lf 95118293049483) (lf 95118293049483)) (node (lf 133053390676114) (lf 1008900882047959084) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553853078) (lf 7305793433487435923464) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 8707746009480191049784) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747794) (lf 954842293356625936) (lf 116558702747794) (lf 116558702747794)) (node (lf 1507488) (lf 1008908577555447866) (lf 1507488) (lf 1507488)) (node (lf 843877) (lf 1098955282677465100) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 120959835799626) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1117012562409111576) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 9150593980134220103758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 8707773011286746021908) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 107214061568046) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 1134999473396219944) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092925651) (lf 630578718649188360) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 115454224334896) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 7822194185559232315408) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 900815590502498350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 134149546344456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 990899676335603772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 1008892084880637976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681079912863791333380) (lf 109958679593032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 8707854071681992327180) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 783712102170083356) (lf 1319057) (lf 1319057)) (node (lf 5167996941) (lf 9298167937122211463254) (lf 5167996941) (lf 5167996941)) (node (lf 16846250155) (lf 8707628905994274553894) (lf 16846250155) (lf 16846250155)) (lf 3195229))) (node (node (node (lf 900799099506311300) (lf 1135020368882270286) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 783720898263105580) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 6567788562548890320904) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 13556596784) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724190736521) (lf 7379517363785671557136) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136281) (lf 9150593962542034059310) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 91268860657676) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 15838576700) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1116987273641295896) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 1117002666804641864) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 8707628896098669903892) (lf 1941733) (lf 1941733)) (lf 3457325)) (node (node (lf 88859811084653856798556166) (lf 981870486714155036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 828743701672427540) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127639725) (lf 1062940778772791334) (lf 139104127639725) (lf 139104127639725)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p26450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7404b8d2d004e161475e8349074a0b643b883610f6e1e1476642d99fc21e9c39d8753010e32b404b8d2d014238ac7f28089004e0fdc07b80b2810f3fcc2c18ed305b2152404385651d363b3423f87b71fbe0d6c3d187350ef2152c69680950c5a38aa2a5c2d90a92160c7698e9b1d9a11fc2b280870f6e3f7c1ad87a30e6a1de4400857f1d86152c0508e2a9d37160c76982d90a92151c043801d0aca3a6c76180a1012e1e147158d2d1fca0fc41d0857f06b63b443d3861f0e7620142fb4e9b9d360f8c7f04e9b810e200469680951c56160c76985651fbe1dc43d187350ef218b62bf854b8b063b4c16c862d1d36152c2a38087011200747688ff50aa63ac2400c5831da60b642a4854707ca3f7c2bf88011da13ac61228313057d2006017900520011ede1fd83e11fd51e162aa855308e211e47ed42d99fc2021c2c18ed30aca161475e8fed1fbe1dc43d3873b05b2201476180a1012e38ac69685cd04d2187c2fb477186920d6c2388fcc85b3172c04385851d7a3fb41a480890b063b4c2d085650a9e0e8430f87710bee097416c87350f6e1e141e083b11fa90b6604380110aca1fe416c47858b063b4c2b285cb0c3e021c2c28ebd1fda0e843b885f704ba0d24044801d002e00442aa85530a9e1edc3e483c30782130c2008391100211b4238835b0f0a1e92400c4a70b0a3af41a4855318423b247e4847908ae04547f847718692022400e85650aaa154c40088050e6a1cec3db87a707860d6c261847108f23f4a2fac5cb0bed021e04385831da615542bf80371da2008c3b88fd104ba04342c28ebd069215fc76885650aaa15447ff8d2d04ea3ac471586d50b9a17d440088050e6a1cec3e487a720060f8c1fc8ec31d9a0f5426184cb1d9211e43158458a0070d247e58d9f0596046c74d4fff84ba0ff401790030f4e1cec4028fff0bf1400e1a48fcb06c6367c23c811d1d913ff636a85f89fdf0e3c76047718afe3b442c28ebd1d621dc41f78ffd1fa215fc76885831da61b547f785f89ffb3ac42bf8ed104da394a7f7c0370aca200c3c2c7390ff60b6616c81f08ee316147f742d9842e08b42d785891bdd021e2bf8ed11d62014c6f78087043a394a043c5650b063b4c02380531bde015476085870032021c3c28e2b0b0a3af41cb82d90e6a1fe430f85ae85b3099c2e6800303ca154c3b887790402091416582d906260b0474d4785810e014c6f780551d820144027800f0b063b4c2a88c210b0a15fc75e8ed1072e00bc0188d2d1b3e09d412b827f0f0a03240cd819d0391021e0298def00aa3b04028804f001e160c76985511842161475e83970afe3b447fe8e2b200634b413a825704b209fc7589007039205d4043878581d6394c10e8784a00f003c08080cca007161475e857f1da2015476083970b0e0d2c023856507fa0d7c3d187350f5e0dec2009003200b09bc72950038afe3b441fe85831da615542a890010b960f4c76150018aca15fc7688ffb1fff1b547584ffd8b0a3af42bf8ed10b9a015476083970696160c76985651d62099c36a83ef1ff70d7c2fd8ff98f4e3fde40788049feb098c7294ff38b0a3af27f8c2bd1d353f5e7eb87789fdf0e8475e4fed87c60ff47f5cec3012e34b27f4cecd09963b227f3c68b02ae0bba7f2c2691fc13f8e2bc8ece9fc315fc7684fdf8af23f761d08ece9fb73b24265846c9fb31edc7ebc81b0f453f5600f80170802100c1c68ec09fa711b47644fd18c42394a7e7c017002201fa7e6c3491f96367c00e801106b60d7c23f802f1d9a34b40cf813c9f9715c4018848506c53f26345815709793f1e0e881b90a661dac41787e69f8b130c2658ec9069e18ac08884589f871edc40d87508d471a7435187189f8300fc1b64fbf829219d47dec1651f771a647dcc75d0fda20627dbc1bf037a0a4c38a82f09f6b0ce40a3867705c21a643c6882f10213ece36184da828b15e40f9413f828a004c09f4087812a0322042c087001e02127d8c5290a793eae1aa8faa9f5f164c11982e50bfb016c10945f98bfa15042fc4fad9f3e04ea7d5c5e101420f4a7d4ceb7045637fa7d3c6cd06411e16310856704da1b5415487850f0e1ce439d88030ffa17d42a185ae9f3f046408b81c89ee33e7c3b844158c36105237cc19b033a02fc0e481171ee11bde37b87070df13dc60658023033606747b84fa58a5e10527d1c81b0f6d3e8639a87ae80030014000858903fd3e7e40d87f88f7f0d443df47cf90361de239ec73d0f9d3e762c3837a9f371ce43fd47b18e721ec27ccc58503f11dce40e87728f7f160424d83708e831d043df477b8ee620743bd4f9790361dc27cac5890b6118360a881550045182630685510c113e4e0a9814f00453e4602f82129f1f076c1a1481f8f2e20bc40f4f8d82360af27c5c06f00ea008a339c249052119b633985530cd93e2613782611c693e1e31386251dad3e160de81c3034d3afe0b9817707a93aee75f8ec707fa3aea75fc3eb07ca3afa7c1c707049a0c927c0c70702ea0c8a7bfcf7f0c4a187c7324f7f9cce189c7834f799ef23dcc7bd8f7d96ba110448b4f7b887610945c54f799ef22ea4496843d16bd3de67ba8f7796f210dc48f4f75885e10cc20d89349ee710c421a841f16c93dc602d81c89edf00fc1b84f6d84e209b41338d049ed73dac6ad83fb1eb53dae1fe83f91aad) (q (ReplayFast.packedGroup 6 0xd341df43c3869a0f0a1dec34d077911661a78458a0bb1484299504186a241021b7c35106dd3ece2958fb2a04708b48114f6f86a23dba810c3512041407e1ab901e848b173c1224fdb83be3f6a3fdc3550ff520061aa88008e6b0d5439a4fcb86923f2a2a4c1dd0a9105be19b816e8e930d543a4414b8696052a261c35109853f061a88fc08d6b14ac35a44198a5e106282dc3551edd0db61a8836c89af14ac26b436b86a20daa82cc35106e10da61a8836887af0d541eb43d186aa0f421e7c355079d104e2978412882314bc20844178a5e105a237c35708dd0e3e1a9838e898314b426044bf8a5a12fa25ec52d09790e461a98390871b0d4c1c6438b86a60e2a1e9c35507a50f561aa83d488db0d5c23644b98a5a12e225dc52d0975137e29584de89b714ac26d44d98a56136226ec52b09b93afe1aa8ebe8a6f14a429b45358a5214d229dc5290a7540f61a9903ca04b15fc81250578b063ac282ac1db1fa93f262968fc88f7f010c3df50538212015c108505183be0d12827c161209b1fac3adc8170eb5412e7c882130b260eda824c11d0285411e0188360a08b15d42e090438ab219aa3edc7ed0fb51e4640b87909aef05d40d0480d8f5620326b8cd711aed41062be8370a07f014c02f83b6a07b017c2ce8390a07703940708022a0731e14818436186920d8229cc50f0a711ebe21a87aea06f363473181871a3d3e0e0be8f829b83370423e84791b6537066e084851e35381670384851ae535c681b8d71090a381281bc47d08f235b278ec47d1e391fbe39184f3206207443f781930ed31e843b4436f80720dba81acd731bf2061c67f50338fd6205640b8814a06314840e884f30a6540be06281a8a05b164c2e04fe3806a01f26a9c3e307fa354a7aac5851fc53cb66e98f2d08f63d52815c35706a2128a707c52d0d0e0e1425f4d779aee383c23d8e089d0b39dc6c9847b1d0940a68148a1d09de2812814c4f309fa2eaa813c3550bc2158a812c03d04f607d2811c03700a601f23bec79f0ef940860228370a03f0474236501d803201f280dc0530425166e2cd85970e314066362832288d70d5c23550178ffe1d363f2874ca02b164c107428581ae0a12809c6c5064940460ba81a6a01f17840508258a01b1c6c32886de9edb076406281069a27076c19f4d098b0607e2682cd051a2634241318d3c9a273db412f8d129a0b341468b82671a453e261358f888b6315ac2d8500b851e402630c86150ac50d761a4835ca00f245c4f880a9152d40168028f23073e3c3a802c3a507323ce27ffc2f905f626a26a8cd511ffe35141f18d5e9fff35447ff83e11a8d400e1d2856b06c1400611582ef04293ffe1f38d519aa2353c1fc8d409feb010409d4ff3974a2ec42728ba89fe30fa41f28f2a848b079c04782449fdf19b4319849e8f571f943d54fed8b0a01140fb4feb8b0619aa7f4c03d03e13f9601e81f89fc701140fa4f918b3a3e42389c7110e260dfc2084fe1826a064a256c73109593f7e39586f49fb703740834fd58e560d0a7e9c1df06851be606280bf0df2015c0114fd186920fbc2b7835e9f9b15b436a85fa9f8b1afc39387189f3b0d4c297852d07211dc60f087708a7b1cc429e46a98d421aa438c4ecd811e090a764cec90bda17bc5d64ec9955617ac5614eb1808207da29ec52903c614f274dc0df020930862b1865b0c050b7e19c82de8227044c3d24c1f8af207d260ec02b06bd201601e81f49003025c1e847fb82ee05cc1e847b78a5a1834011817103911ebe220842912491e163f4876390461d8a35fc6c10d7e158a3bcc1df0ee3037408440d38bb21872067c0cf0022034a3a4c09707a51d16397830b06891d0e2ee83cf0d8e158a39dc5750d4e170239cc35303be042402c80df0721042e0ef810a882b14bc07484148e6b025c1ea46b58d8e118c26d46b18baa181a316c1df0211152e39786bf0cb61bc20b7c6bd02de0c622a4c5290a2214e2261c04306d912b60f1834486b318fc09382bc85b303740d5c1df020506a60d481bb0355052e2c5804d06f9044e40e874881e300ec09d400980123f8a043c1e10e623ec2004c087195a03c400440278d6a1c2435840098afe3b442c18ed3010e32b42c28ebd074a009c0048ec307c6172c1a6856506be1e9439c87fb0f4e1cec4028fd10aca16cc32885f2804f00ac7f94009804e15542a8800906920d3c75e8ec90afa3b441ea84cb1d9a0fcc30f887480133fcc01385550aa200241ea40f1844e394a004c0091d9a160c7698549004e021c65683a506b216842aa85510a9e0f4c1dd83ed16ae1274252844d09aa11740958b5901e2011c0258fee81e316841ac80870b063b4c0138cad074a0b643d187350f5e0eec20087a50e721d242aa854f1f3a3b04078838f0292017c03682211bdd03c60438cad0aaa153c6108c1f1d8212b41c7840b0fae017402f8745039237bc3ab81cb0442058403640098b063b4c2a48027010e32b41d282d90f4a1ce43a487a30e6a1f241ac85a1183a307c2a584c309963f14764862b08b21154004814b02260eec07883ef1fc103c62708b570a16142428289f116c62d740e8871f0a663f1c3f580f10e8601a43ad81608a97009c2aa855107a91526242847f08f2367c7668ec9023a1e1216cc5650aaa15441b0847f08f23fa41ea4027810e32b42c18ed30aca) (ReplayFast.packedGroup 6 0xdf22d8c3970b0e16c289fc11d028144f601c83af06d944ee01c9058a27300dc89bc58303ed18e631e8638a26b1aec3704673804640ec33951338cbe199c804513185220a4c12582070ac544be0e184dea0ef3e9420b83c720ed12c633a8149096144b601b8022a257060436784da8efb1c7c3be512981b2036c01145118a221cb47e3512782d61aec18c512583c614da891c679029a0b82890c1df222f0c3c88b511f852644763858f8e952b0cd41968a94a23713e40ca479b8f221e6a88cc5011055445e397834490570cb44155115812a0342889c67705fe1a4a764d1131d922afa889cec917d217c45d44f47831606346794f1382ae1302564c1d502c9286633a869482e305c40d041259aa21f9478983fd1e8d0486092812103911f767a18d5b07ca3c923eac5ef0bd62b22271c4f509ee138c50c47d188ba12e2277c4f509ee13bc509475f801e005c06844c9890e1f443ea87dd0ebe13240d9815ea22305d40e4510f82ea0c92857c067215d430612b861321812f0e21a8429171d1cfe39f8be6927324e45f3895308562f0a49cc939088210b45df4939929e10a449c480d8c3603a420b4659901a1962878c14d21e1443604a9108a21701ec08451098bae095a3b0c41d086e10bc48c473f975e10745e145c58b8a253c4a98435125d171e0ba90188b8b171421b8441175d17165f3843917550cde31a866e831f17142a785c681df117425e40ed82d60cdc0e780ef031e03b407a876b0eb60572077c7650ec21d6c39f80ef02b9441e2bd866aa1e7186c87951058e621522881c12d039a064a880c75d0f2541ee83d8198a1bf437c0c94a1da20228742808baaa20313e427a8a04829f053c17550ff856205ba87ec4f103aa1df2382c14d0e0943ee08d82b8a1f3055c25f4795854e0a94518477da0ba1df436f47058a4a0cdc33c82b105be1e54382420b852608141058310a1ef40ec14950f58e1e136a879c0e9052543c633c82dea1df10548078fb4a1db006409d50eb8cae04d46e950e982f60722873c76703254396383870b21c71374870c1c51f49435e18483450e121c2c86b50df8ece1e72415c16b0d7620ac0ca50dd8eb61daa86dc7690dbd43660e284dc8a9b3e6c2a650d584060a3c146871521a9435e101829321ab071c17850d388ba3f22123c2471f6b03a47da50d18166433e3aa87aca19b01c401150cb807e4102864c0351062008a863c37f082143163be905ca187071408450c18bc23e92853c1d1025e429c81850bf8236050285ec5512177157433750b98b0607ca85bc0370afe07e285acf93062142561bf83b0a12742541238343037606fc84950b3837e0d0a7c5c1bf067d144e394851282e705c40b98f8a8f6f03043db431b82d60c6a858c17102e6008a18dc32d063542be0a38164a15b077c7ea50ab82ee069a854c171026e0692853d04d02cd42961f28e74a1471a0c38c46398c721c62850c1db2021427e02081f8a13b1c2c149509b8bbe096a84cc6cd0649425e317866ea0fb091c83e81c52025425612387070e160c940e2907ca12741f4388832486371aec18d48039f36200a848c03f06d5423e14682930c2a0962846c0750186042a845cf9305e1422603d810aa10f1b3c26f5085818602f4011508389be137422e851ca103004c15e507f81ba41f61238290a0f71d943ad816090571b843b4c769105541e606f8108a0ef0e042b1507580a60842839c593042141c62be8368a0df15fc0f9506d82ee1372082c1c5020941ae1bf8412a0d304bc0c9506786fe105c832c715097d418e06e82908a27144c7e35061806e07da801c09701a1400602687330f453fee01b88349fe307847d84fc783ba14ea7dac61b0521020606e80809d9b164c80d4e859b823a12610c73d0f511df640487e88edf1df43b74c1d808220d62bc81f69067076c1a24831809e01440e4400d801a1db2417c5730b811fde0dc87f6905b005c03e482386fe12fa410c03703e1207627c905c9037049c31f82be8df300ec37c4817a0020842407c57b1841202e2908fc68fdb0d247fd45338e4614ca29cc2ff1f6914a629485388fcb0fac7f847a18056400a1b8c35506e10a1619d82848f3f0d2460e47438b9e3b3222bc3550e85090e0f38242878b0d341e2437786960dda1bec34b06f90b8619c82e08403079410041ff83ca07fa1e0c34d07810b7619c82dc86bf0d241af435b86920d6a1b1c34906c50d3e1a7845686f30d2c1bc437b86960dea22ac34f08a9116e1a7845a8f2b1e843ca475f8f421d7a0dcc7ed03711d9e3f687668ebb1fb43ae47898f3e1e223aac79f0ea91d3e3cf874e801b1f94006477f90161dfa3e9c8170fa51f6640b87d89013208c410479990461e623c5c8230f151fce41787f28e7f20bc39f47dd905e1f723ebc82f0fad1e5e41787968f1b20bc3c647e390121f8a3f0c80f0fc11f1640787c48f77203c3dd4787901e1e1a3a9c80f0ea51f0e40e87c28fe3206c3f8473390361cca3e4c81b0f911c1641a87048fef20cc38247f590621c123f9c82d0e0915363f9854c8fe31fc42a6476f8fee15323b6c7f50a9906e63b781b88ed71db40dc473f8ed606e2006c73f00191cde39b800c8e671ccc006505f8086125c82c4317866e0c5a18cc33706310c6e19b831a8993148c26444af8a4a12ba258c52509613dee2188f7a877f))) (q (q (ReplayFast.packedGroup 6 0x1b549148e08a46b2ab41508fd31259459e2a8854f07de0fdc1ee8cb11bea34cc9228eda9c3f491c51742c18c4e1c4438585830de20b048b3821d14421c4438585830de248cc70f5167a46a28ba160c6272466160c2c285651dc63c2c6d583a10062121416083611bfe1e942c4821d22cd491e52d85f114ed491683a861b0e9148d63858a210e163e3c91a4e1f952a48a470f82d51ae93a8e3858a3306663e3c4e542c1a46636ac2c18f0b24520b041668ea2a487150c8a647418c4e15442b287412476322c13f91d6a48316846fa83a107762a7291fc055071948ee2c4923aa47b0bd42b287110e1616142c182350de248dc510922ea4770e842d787f90ffe3e5c3d5800106bd48a62a985510e2248ac914832505c6048c15e52399a6633ec3a08c5e94430cc41978f8f144148de10b8ee31f521d0465e522f8e221c2c2c186f1245d1d062c48740a45f48bc563522b8aa2153c9155235854a0d0c0ef88d1066a2292919c04103e148c60ec8102a45f0ccc916cf8f13b52a567c78a948e8300ac1d28741232701243d187ad0f4a3e5c3a78f9b232548ae1448211002e095a914c71106420c8c144809d04ad489e1a18f8f152a0a9c0ef88a711ae0cb44755225853a2a7254ac9db152a2b1a160c5530a9e0b8c8d08019058144c680491308417039410547ed8ade1fb28f0c03123c146e638d91b8a3130f8c8c451638ace458a88dc1d1223543f638f90fca15f074c85750eb89fe43aa906c58d241948060e8920086c700bc1b151858ace46122fdc56f0bf545862b391608a67148429952158e4614e28a0c48b2281449e19691268a531ca429447a186921e823a1c1e70e85443601b921484f309e488652238376071408347418ad61d02910c03f2005423e8478252a43f3e7c0a1521d81c6104a87cc68b21f1486e2c6858f0e3144f62bb913ca42f142c90b42df8cee0b7a90cc09501220a4290bc45d2425485611c8c1ea42705dc26d41dd83ba14da908c55b0aaa16fa907d20f07460e74787520f999a0e54662520d8ba215cc2b1520b8b2a0e32904c05903913dd67ba92091256109c5c55209887a108c4925205a40a10f421d842f12594816902894d086224aa902c43f08662ea2802d00501ee03ec68e500598c603e464a4dcf83b2036c0e44ccf88fe12146e74cc7a00a4814667839b198d48168029204a40f08d40425205999e32fa901c58903fd333e1d08395199d3fee11c8ffa8a5f14bc06f81c8a403139c82e4eef8fc21f321fcd20107f20f8c77752019dbe0f9c76d51ff8a4214945ee4a1192c604cc50851fd89e6371a8fdc6130ac547e63888fa4a3ef025412c51f58e4e1aaa8f9c16b06521c8c0e884e720ba1fac3f387e9102a1e5c3b1869b02de0b340c950e98a5643a28f8c1d1032947be319846ea3db18d433547d78fae20428f5c583045607da8f4cbb7179a10ac49f51e7846a020a8f2c41f14c145ae014916aa3c7046c0a151e188f60d8a8efc22d227147761158feca03708c480d51db9f2e1d1a8ecc1e704be0a043a151d7812a095a5c9c47307c22e4a8eac57d1f81461e8c58ff4a2bf079c2b3915e8b5b15342d64bd58ca62f52810c28105511ef600e813a8edb046c09d470d8b0a40820e0c70d03820d0a3a0c3a50f3d13162c48049044207fa22cc5d704b1002e262834d230e1ef43a0873d0eda002c22c51d380a6020a820c043208147462eb8604a39f046c15f51cd846a41828bdc583006e07e21bdc04d0b160dea827c14903aa1c7c827905c8fef0c1c7df44ab8a9e45ea254c57d20bd0d8e1f28362880f18d415f4405895612a420384050fed472e20e8429134d47264d08435135d471e2c18fe4a38b010468451c382363fd28e0c57f20c1464e2d7919300d546fe2bf909ea37b1b3c0c08324a313172c2b79188a37713d434a903320b946e629084f10c9e14cc8198694a2c7089c8b14105837604128dbc04d03fd46d62c991a0a30f02341f49186a3671e6418c51b18b220e325c9c4c5172546be2eb8606a35b17541e951ab84ae46a62ab8210a34f17841ea51a5811a0fac05945178a2e05dc28e51a382ee137a8b0c5cb0c3e45828cfc08d0b96467a8d0c2e304251dce36286f08e6f1dcc39b519f87d60f028cec2e30579466e1fe835e9e27027c05083248eeb1a2c789438b87160e4402a83ba855307fc15487870ee9466600e80d0a03f132c80f5197803a03328cac03301a117ee1f185cb0bf5464e14f81fea28315ec8a051919f2e07fa8c7c5cd0bed463600b80cca317004c00e80caa3130d8c7fc85f6a30f13141e151858b0e187c1cd85aea30701ac80b85aea303161c2d7446b8c6611aa8bfc49b028145f60158361022601aa7ebcfd706bd45ee2ab860aa2f3155c3015177829228648bacfb902c145ce2ea8748a2e315ec377866880db012c036516f8aba19aa8b6c00f003205028b5c04b02b601b28b4c08b0165459e7cd85aea2cb1784050825aa2c718842d7516187ba17da8afc5cd0fe1457600790588f6b1cf43da47618ec23dd45b284211239456e2ce805f04290dbe1d5836ea2b3005c06543778b0e0dda8abc4cb0e6945562c084951edd454e2ea8602a2a300e41b6514f8da2180a8a6c5670c4217da8a5c635057545262bf827b1fc9451e24c819f027d451600e8140a28715d433751418c661bbc338437d8096) (ReplayFast.packedGroup 6 0x226c214889e945728ac4e9529394ee0a844aa5291825a04cc5074741825a1d020b2c1470eb620540b2822701714a1e1509286a51f3ea449b5275825a1c840a3927502c14a36559842d11c94a2e2209236a513242c5624a3394662afa064c57f01914a1e2158a62918b10a4462528586161ab22a6c54d11cd28ae4ed82a1116d231646282a514554a0e46582a514594a060ea81d311952cc63ca82a3166149fe3918a74a4fb29d41508952a4f70c241a04a33929a0a5c57e49cb94660a8c4e5485790ae49e614c82a511f529ee53d8299054a23b2544ca8905320a944775277a4ee0a9414f8a84a4ef23dc14c88e4a4eb189c3ae8819017149ce0968a10a4e306ec26d526f889e12ba936c1d90a5d49ae1579018a4d3051c16f52679012204a932c5090de5491e2d19246a23f275c88f80d0a4c73e7c0ac52618cee0bfc34c525f86fe187286ed0dd02c1497609181c8a4b7109421d8ab2a4b33ee40b24ebb8c4a386c1408e449a533aec6988d2907c634aa92bcd5d1f9633ca66ad25719aa0f94634525787c6334a475c4ad11d62afa92ac72324a705947dc86949a1b055c178439f98b634341cf8d10a4a31c2c1a0524f88762392923c7210a71491629e8abea4831c4438586f4a36f391464683a51c713d262c591b69e5f3d246b083e51e5d48e67af8d5907fa3c8a414ccdd1e4a0e6479d415d825a05723b2c41d155906b63858fd283331d940cbc197035a06623b2c6510e3a1d943b388151052403437186ff247106be2158abe82cf1384892416382ce06bc0b147ef826a1fba91ec1b3032548e63108692a46f10a446e52358ca204b46d6522f917a10b451549cb944e0a94460464d93960a8c32649cb914a0a944e54a25947a289451788e705362a1a072c38d01ca0a32915c895054a2642485cb03052e254a44ac90b060a0bec44a490b92160be44514b31919e0a9453a499196620c1417d899096632cc417c89c6a2c7298c8b18a6ea45314148925227812e03328fbc81b05e528f651e82a505320a8c45f51db846a208251ac5ed0bde2d8a14aca3514a60a5456f4a3585320a8c51a5169970217c45af5163883a296a860c05f042142be2f685ef14bd3eee33b8fbb215d41ee024811293af03844eb50178b1213147b885aea01f24dc4a68fa9883a24b2789c1331b993c263288a1897ab19445ea4a3d947a233414a88f8947b0a5c1508a3c9deb294c150891e9dcb286c5e690eb17d13aa63ad8791102a0b7c0b082cd0d2936de6db8ccf1bad3a8e31386251ba9376609986531bae18846ec4e098a922ae26fbc71b0ca21a52671c011002e020a65ac05300a20bca643c8e5054e28b2512ca25053a0a9c4694c7f87c61e7a550caa10bd62a5a512c8bd053e28924b9c891053e25ca53dca7b053e2352544c8d9053e29f2519ca27054e23623c3c7870f4d28867b08dc9059a3aa24ebc09505191e563ca88e891d710dc55648a7990e0b3463f48758a2a033a439c1c70205216680b806a90af23a414f8a888583073483d41ef8e161c5435540c98e1607bc16080c906811d0609989d68193160c064464d854e229a05cc6770d3102d605c80030169044e01581128bcf0eb402a91b08a9b10ac55a40c98e221c2c37885530aa215e42a685e704de09b41318d3b1c66025406491f6822701ac089879e8bcf1c4438586f10bce189491745e78a9a15e4784830f0c4a2b1c3288ac48a9b15e42a6826f04da3fa469d45ad946617ac514454d8af21c2c1a181df0b5a3a8c913922903e200dc2f386d50a9a2b1a2f3ce1d0436338a2d6c70b1f1e48cc2bc8f091b5216b44ed812d12f916b62bc85851dc21c2c1a181df0a9a16b4719922b1bfa07c47f480371a7632ec10d8e088b5b48cc6d485eb1f961eb43aa803103e23fa401b8d3b197603d48b4454d94660a9c47542c183de15e47af40c98e221c2c1a18f8f061206ec0ef80c921020c8a0f7c70b06822884160854d042e154438885850b0608ac11a81ef0bce16b4136826f0c9a0fbc699464da48e025406680d104ae17a606e81d9021116b61608217144215342c28583045608d4388870b0de216b22f3c7110e161bc4131826d04de15442f383ef0b59179e71691f71a6516b6131826d04de18842b28bb110e621d491c85e91bf21d042d6454d8c42215c42c8aad042e15442b287110e1616142c1822b046a48bc3788ac70bce16b42a6864d1e260f4c7d4861b081a4302326c621201e2ab22d6cee51bea193432885890b5915362f383e31bee32d477a8589074a19342a69162a01f3ea48078edb87ba0fbc76d4fa98c420fbc9208cb11c5a162402480fb204128862c1924505821c4438586f105ea08d48ed87110e163ea43138a209f5307bc2c282170aa215947718fa9246e32f41f892351a79476e11a8585042e0bd42a8870b0c4e48f45108ee31f5232f48ed80fb1c6a0a048b3524d812a0332922c2c1248a189c917524b9e663d2c1f28d64a46b48d49235249850247643bd84c4a48f0c94887817d01a14916388870b0b061bc411a8585042e0bd42b28ee31f523c2c65e83a50092189c07d8ac70cae45f291ac09504ae033413f80eb22cd476e8fb900f1a7a0f94779516780560e9402484c523b601aa704c0f511792a560ec81a085831c4438585850b061bc431382c11c3e0874113923507de459c1368ac7152a)) (q (ReplayFast.packedGroup 6 0x34242dc1bb218505a60d68168832f0bfc0cb481f8e3613d482e42a1837a437a0b4c0b9054205a414b8299114105a60b482a1112602e415289888ed3207c89a42a19a0a05a4944853d054119e609681cd0e36194493a42a18cf202e415082971a0a05a485687689017037c885476994661c8c82a88b7039a2894064870b24f6216a34dc6b909da05b43b446798cf234140b4870b1fa628ca33cc679054234143858fd301720a5c3858f8f116d19e615081ad0cf11a56273816d101519e605c82971a0a1c8c0ea8955060a19e2150cd0502d22bf475490551a0a05a44f281691a0a3aa4150872303aa03244c88ad1025a49d4321869a854342b4182870b24f602e4391832f025a1a5427b88f1054228da754c3051a0a05a43858ea91f113ea60a3867703aa194407d92549f133e3c4f24ea995fa2a045824d0582d21c2c7e98d050a7a49da682c0b9054a0a6421a88f096630c149554b23819205323c8c67502921a668ba869882d31c2c7e981690f222c8c29e89c0964705a43c880b9054a14f444f41698f2205a4591853d17cd2c8e3858fd301720a940b48791054714f44a74169a23a1c2c7e98168832f1c6c591416985461e4459887d9032e14f4182861b01720324388870b110e286c5de894d165a4024096832f0a4e051c0768b4f068606ec80c863502d1065e15187910a7a02e450d8be9129a04b4197871b0ca202a40cb8ba8966303240f94b23839a04bc543c64f24e928ae287912485471c2c7e9870b1f1e02e415187d924561e4429e872101720a940648907116a073409692750c86194434d8950854702e415187910a7a4a0a4ccc429133125662988f78926f3e246824791835a1e4242dc90905fe04b449b92748f234944298861b1272216c30d8791251d24de32186510d362552462c1470cee3aa23c8c85b0f22186c4628903885626ba462c1d705ea186c064842b01f62c8c33b814724aa190c328869b1789216e298861b127202e4152879105ea186c42d84291135216e152861b0e1610a448188d31f1e22ba3c8c7d90172186c3c8885b14c60a8449b485ba50e3ea23c8c0b90c360a8c462464d8c9a28aa2a6cb3124f90e2e94982a3054a2342170c38b076106460fe91228173064480691210172153454e82e110b60644064870b0e2a4aa455a86170c26170c4ac85628a9b06b40c8854d0f222892170c0b912fa2ae4806854d01722a1c0c8870b20a2448417a830b145e2a440fe82e1256d1bee2c685c285c3051c09981d502c21d5c3ad878d0fd60b8437d9031245940360c8854d0e162a64512461d8ab2157430e476983261da480641918a7a064293ac1470cee1b8a91ec5090d6947ee17782ed02a608420c8c1ad0321215e38f812d10ad46e60e38108a24f1fac82e50df838e041a0c8c19101722b12819c32901d906460c880b9157d06460c892509507117c25e4191a23a06445414fe183760d0a541c0b912f9064605c89db05ea1c8c0968a8306123f840ea905d0fd61fa43ad876302c605840d98147032203d446a4fe1817213dc5564a89860a367a541c54d14492a0638d81d10cf129ee0b583291fc125ce826905c817306b405c48e383aa46e246ec12f0dc5234e0ea927490af13e434a47f58ba218123b2d0330d2d1a6e388870b02d119e619986788d2b073482e87eb0fd21d6c3b1923d02c119e627c86510d2a4172307c58d0b81131e893832d02d6437a141c58d0b7d05a6378814d8ba2181a05cc54d0e16289454c86790a9a25cc30788570e4214f493b87650a42075454088dd0cea052434d8a7b06720bfc0a687f50c4e11043f585390172234c82e8819050613840dc8169098e1ad44714a818a9a14f43b285590aba187493b86790e2a10ec54488e186fe48da46eca83053e23823b2c54d019249dc21484410eca237241cc61723f519e62a6870b144a2a6433c47658c2e184c41c46798a7a15344b9854d10ae19e493b872103aa1a6c95a8a7a8d371534385927b144919e6540829f11bd153634d86790a9a186c55a8765157e1dc49548a9c8ecb186c3b28ab4a56f3fc455f52b5828e0bfc33b92aa8a9b14f433c8abf0c361532959c015003e0342958c717243d4abe0f191168cf314f433c477180f61dc2956cebd07fa34b20a6c815029a190c50c52ab8266194c37150d786ae0d4c25c4fb782ae0bcc7e483570c7e158a33cc61b0cf23edc2128ab29f6f10ec33c4a99861e0d023c8c30f0f211f6618490d704063eda3c8c70b0e2a16f435946798c361a6c3c88a9b156610b433c88e48f2310a42208a9911ba19e603d8778895f00cc041414d8cf2053438887150fb21e4425752a988362ab24bcc5a30b5228ba4acc65d0d551d063a08979026a2562257c4af21e21134643c2af0c8129a6319866e8d371c2c7e9853d14d11a5e34d86fb0d2d29a630d8c8714d120e641c8562a54f19d434c523788be12e2917c0c90c0d321e2a6922f054e48da534cc87157d1e563ca8ac4890f195c09a84868dff194c3288a688d2b1fac3f4881510121a5437f900ca54b026412b4b839706194c5b852a38ca62eca950c4df0386130294fc76903254316862913484830904720529d95362a6420e8a96a0a741d4829529b9036128a799c5850b063cca836c50d20d91b8e8ba8694832f17c428081970ed21b8a94cc2f506814a5e0ab82f2a52b) (ReplayFast.packedGroup 6 0x3632978c5d30c0947de0ab90f91f9243048fb46ab8e0e1c3c35552ef8ae6155c2e986a90b814bb628b8a950a394bae0c4818d1b054b861a992e0a5d32f845f484ed143512360cf848c95071a0c541526985fe49a2799c57f1e6548de3419236a5cf1cb47f8506d8d8641b2686c68b1a1943062ce90c0880b149c20251bb8e3646ea971cb7916ee139c4fa52e18b2a158a6a0c7dd07de0fdc1ee8d40a5b717cc7fc835aa5b33c846ab83e51e7d4b5e009801901054b4e5518aab08522ab2967c5d9079d4ac65298a51086a292a7bdcefd043a37e220dd2b11ef6106c2118b8ca57f15cc30352b19ef6106c5d451e5806a4ac220dcf7b085e106c5de51638386136a52bd16314ae10d48f2529fa53e364c23f8d84a53f120c2408e768b2f165c107476f8b9e1dbc3a1529989121c32947c5790c1d295e52c842914ad49d61fb83dd1a99497e20f8bbea4b332b41d38ece933326644ce4d519aa22d7a8fec04d0019459e5cb8b9508522e1266cc28118f9330e2cb821098fb08848b34c77998631d463b847918f9330e661848508f63362661cccb08fa330a824ce8d090a362a246c03b091a41228ccc013233146ce73c8e6f07323252834cc951d1208846f250338ae6170a814c09301a13f1e891885b021214bc02c4dc39b862d727b9c6130e6a28425b3c41d16cd16a62d485a7175d3c5e20480d28c7f3d8c23c8f5088db18fc2364e7b8e2a435c25c8467201139ce1ee83ef1cd9319e6338e73072a39ea735c2ff24e9370e7b98b789b6b370c23c8db490d3100c4344d5188522d52633c39b074239aa62cce5317af3a243488e8c978704bc8fe48c586a60d441d9482b824e128a40ed29f0dc11f9650e902917ad1e2e0bd928e8ed72f0c39f431988c6147216fc59524bd06ce16f81b306311da66ae83eb1e8904966a881250fca0ffc1fd8f168eb3141c7e34757815620aa371c14720650806026820081e71c2c7c780f28673052492c8a1881e71c2c93d80f285af13fc83442c18e3620720d6c44d1f910666096814705fe0ac40b5903324d21c048d9878e830b1da418d40f38a7a1c2c94c92e3067205a40cc81ad0e1603cc9698341046e08d4115818504ee03e407d8c6718b2316c313828115f906163ab8a1b15fa2cb419d80d70cee051c096870b068606ec0e992bf0582058496a87590eb6190c3c586e305ae1bf40c2876a8eaf0a7c4f1812d159e1c840e992bf24ea190c96a40f3867203cc9714339835a1c2c44a92e30eae4b4c45a8343039a06ec19c4757a5c606b444a88c48673241c0a388b5025a4b5c0b087570f1a49a415782b12032244a079c0f301f610dc2208339134d231646292ce96a335cc1408d7c8d370ccc34d469586662d42151c4211779072e31386251ed106663858f8f0d2a02940d6870b054606641a0853d06860bd418492d3039606ec16092d8a4d70a7c57842c1a5b6286c596812d028e0b040b086fd0eae40cc3c68b4f24d649a296dc721053e278c1608acea5b31c2c1a181cb0a7a4b4c1a082f5014a253445a89070e420b060a3812d0e221c2c93a81610c861d5c379878d09c249a416582c0a24f0ca46d34199833206b434a853d25a5066634a81ad05460c140d686950546449c8c580f1033214f450d8be9025a19e459683091b3d0666052853d053e278c580819915c949963368dcc833304b42808198a24f06b434a82a30a7a449a92ac1cd025a4b0a893c0a525a6253445a8951025a0c140cc8501125506661998198a14f174430142a3854614f496c4fa98e221c2c13d86f08d2b1c2c1a082f50612449c96d92e101f603cc22084370673075c3858f8f0e461c4458d8a03067219dc0a38fa9214e495434a8bb1172e190c9328ba4a24f4b840d69127259f228421a8898a24f0c2417a870b1f1e23160ea8723259e22dc484892d118a13dc89352cf886a4b3a972c6010ac54b8e0d685c4a5c306b429885c4a5bf0dfc87c446d824e11b296ec6510ca6250a96dc4370882269a95fd2db053e4afa96dc9e3159e19e458052d995fe0a7c5f352d792a2227c483867911694b56388870b0de14b4e4c389c1053e227a470c71511c220e2968c11d09394b3e48088d311594b361c18060a59733fc1408d0e93d30cac4f452c9860a215a963c345037a0bc290ac627242945660079158a58b063445d52a18e221c5495052c38562131a4ccd2c31332266a961c43b084a26b2862c4f92189437e15884f921bd4b062bd8602a57f286c5f4867916594af611a822d05e14a6e203929aa577075492a52b987ca3b7295bc12d1b4d4ad62ca83909b730f946dc528fa51e137a954c6350579284606f8412936f26dc5085293883e2822947c4dd08ca1472944c711064645d2519c05b14654a1e09384bca5070c145404ccda5060e9c1cd8ccca507336c1ce8f38a4fb189c3128f5ea4e738541408e3ea4a3077c297522d9dfa3b741d28cb6a3730bd482851758bb6096a75cc1d9018a040a439c1bd10e53a761648e9c9d333ae46ce82cd1d3126de9398135136d26e63298651137144d6388870b0cbe1bc2891c1bd2371437e09684c6a18709f4191825a95c310a421a8ae0a06314042768ba2a01b15bc0894a338e221c5c3858a329f1317641e94ef58c6a3faa754c093012207224e5c9cb1de93416021849120b1016602c838c9467166c10a48938336)))) (q (q (q (ReplayFast.packedGroup 6 0x37c20b4455809611543da83788d6314942908b9f16e610c45ed45038a3e4bd2224cba308622f8204fc09f07a9110e38181b1036e1bf47de43778e2a1024260437181be3db21b7c58f0d06158a001cc5100061ec430f85a1008e149c290836f0f961ee428186b118960dc41bb87b30f8a110c1fb844918590dc66138c3509120dc41b4803907711ac63e5861f0a4e14841f984430f823e843588c368a07314400187b10a051f2e1cd8c3686df314400187b106de140e61687cb18960fcc2818c468f97011c628905f18120b5461147c7807e025c065473d807a07da1b7cc5100061ec40238c2d06de0fcc1fb8c4b08931cf45fc436f8f96314400187b1185a011c1b78bf90892312c39ec4891edd112662880030f6230b401f861f008e149c29087e10fbe1f0c221844587260db21b7c7cb18a2000c3d88c2d0c3e011c2938521088a2fb41b784710912312c62487df0f861cf4224444598a2000c3d88c2d0c3e011c1d384450f721f1c61f80450fc61f84625848906e11f865538c488f97314400187b1185a011c68247b18c3e15a41d083ef0f621ee43e087c31f421e943588fcb06b63f443cf8479004a00bc5fc8c3f06aa025c61b8c0917da311c08e805500451ea62938523203d1ac61cd8376888b149c29083a70d61000e62780030889112e0738022888b45245fc40039876000c62785a1008e314429385210f520114386836d08e20ee42258c4b17da0fd455180f7092211146238bfd0f81112e386847118a2122462384550f961f0c2258c148f530d440238c510072454482c83ab08e21f844708c4b091230dc3d48c4691c3011c29385230a4a148427083f509422e145c48b9d1746238498a8536970b149c292852108c611745cf8b870a6e20e498a47e1808e00e482c847118a2417c2488c4b07ea453c5c287e108aa311a5c2c5d30baa135a551c351008e3144293852509c20fd45519071154e2e449818b84954f120c6044aa38a4e148c292852109422a8c5538b9f170e2e7429a838108c643947ecc5d50ac52a9e293852306fe11745c44aa38a46149455347a986ee1ed422a46b181ee1112001cc3b185a313c00186b107e21ea2358c6b1005e1ea613d8bf88d6331442b485270a420d7c3d287c30f52110a2e7c02f262e3f641af4003808e000c1ec86b1187d000e2d0804718a2149c292852115461824001844501d6181c0a685d50b9e033c5fc80a9200e27e486389fc8b9f148c290851320da2e8a001c5690a4e148c3e087c31f461e941af8025000600bc1df8c3f17f24154801444b8a4e148431380f908950f162938523011e173c1e251578a4e148c292852117b20dfc5dd4ffd8aae181a61dc04707260e841d38c3b18593bbe01b91e6987745445f647b98a4e14841ee931908861f0c3dc40478b0a011a5acc3f717f12a9e5ac845d16b5141e28381dc9547149c2928aa7152e42545514c2184e23ff25f7c25d019d011e6168c512656159499680470afe312c1f6847f17de0d6a5fec7c908a92fbe3d287c3189e1ec6293852107de187c22147a98c4e305239ec0f91829011e996932b0aca149c290804707e200bc1af87a50f86110c30f857f189d011e9968c51265615542a885650a3e2fe45fe847918421154012802b00621f2c39e87b10f520ddc1ad83ef07b215fc6068c3b17de31140cf8047012e1d2401181171ddd2ff62bf8bfca03f1ecc7d087bb0f460efc001835e97fb3144995932d17f213842a8901f07de0f645fe501f8a4e148480f91571f95407e2b285270a42407c1ad91578f4a1f0c8ab501f8a4e148480f91578886187c627501f8aa615442b285270a461f043e18fa30f4a0d7c00183bf203e455a98bc5270a464c5a8abcc0522ae301a996c57918994c8602a83b0a03f11c423f8c4b188e407c61f4c498a46148499040478a4e1494023805506f230ea610c47906c2308422a4bfd98a62ff462291571891115629185250c561152995c579265330b4993c3a118993bbe01987350816025c26881c90202032a281c5230a4a18ac23a85031dde1152281c5230a421b4c23a8502a64b025c0115323812a008a990c6d30a054c7e1f78c4ea63b16141b6531b8122025c7d253198a4e148c2e583bc86ef149c2928376a62f02341df514f8a4e148c292852117462e245ce84c30a6e0dfc0de84ba8fc3148c29087cd0fc2453c28151098e560d0283ac27722110f0e2e583c29f3301147cc476fa0c2153c83a41e783ce1dba8d3c1df10151fde0e980650fed167605091a680bf017c2ce5315837e105a8cbc013232d16762ce838c97071a1c25f4b6f8c720aea31dcb830cae19445b746378c7618dc38c53138d061c6431d84c0a6232e6c3288b9881c30384148530f846e0512986c1cd039e2262985c6310c5e1c62984c5830ce119f639a86cd0bc20c9233dc67d0cf6158a972c5ff25c94c1e34591f6a60b19fc8cfc37f1046071c20b4fc3a34a3f0c8cf530386fe0ee2980c72f20a14bf62da92fca5ff07f46b352fd8b721afa97dc37f101947d632d91f4a5f319fc25f52f7992a3a241d28e6ea5eb166438c52f3a43616fa533c7311f1d1bfe37f8a66a4cf153c0fb400b8c56002a53cc0232076014c1494a6794ce195c53c51ef894a47bc24f46dda4ce1b7294fd20f0b2216fa824d0491cdd39c62ac80589b1b4a7c7388e93090a) (ReplayFast.packedGroup 6 0x14942908379178e11942318367091220e43f184170792112a1b7c1fd05060e4c0018c510a4e14941b78c4d07522fb46238455186d0dbe1d78c4c83fb07f46288047146601e41b783510506000c62683a9082228442098715077a071c41185250a42119e5518bda877b1494290894506fe0de62338f7283fb31440238a3300f20dbc0fe905f0fc10dbe238905900862a9c62584cb03fb302423e8c4680f30a0c5198003008e149c2928521177221ec03c81fd0f7a2d6c1b78f6f0f510dbe0fe828316b60ea42938521008e000c5198525177221ec03c836f0726148c36584bb08ce158c2e48c3717da30fc02583790f661eec1de83c507ba30442eb8c4e8f73010c82c44bb89be070c3dc84ba86df07f4293852110f614945dc82831466000c023836f176a1ef61b38c350f730ea4626465582f6008a1b7c003189a011c0fe847120b601e4293852110f614945dc82831466314432a87a922ba0dba3d4c5250a42149c5dc8e0f0b6e21cc4d68a61126a01945f64655808e0a0c0fe83a908e2416c03c85270a4214945dc84bb10e624d45f680f717f10dbe23484670996158c1e6802300862a9c62541fd80f2148429382831466011c62883bb076616440fe8bb506de173e616847908fe311c2658c4a86df149c2908c51008e28cc03c828307760ecc2c881fd176a195462885cf0a4e14840238a3300f20a0c1dd83b30b2214945dc81fd176a2a9c625836f08d2401a2e7c5270a420a0c03c83b3077616440238525177228cc1b7846918a207f42e780110f522f0483681428f53149c29086571769195632b8bc08b9f14942908527177228cc1b7846910f60a0c03c83b3070e0104011448d94c216f45df436f8a4e14846288047146601e414183bb076616442928bb903fa2ed443d86cb09be070c25e867f1f9507f6290852710f61b2c2928bb90362434c22e849d0946485c59084e10a1204ac5048bc103fa1f7c24641fd8a4e14842848bc110f61b2c2928bb9242e282409584e121a62c8422e81b11f5613440fe83d30aba0dbc00982bd064e12369618b4686df149c290887b0a4a2ee430684bd0cfe19445df41fd8a42149c43d86cb0a4a2ee490b80a380221ef203cc5270a4221ec2928bb9050628cc00180471f7a01e422e84a3006a2e2c61a83ad18621f141f783f118aa45cc5fd407998a2011c0018a3305063ef4293852110f614945dc851f176a31342f3848d00f212ec25c88e1038606f40a8836f09be0f3486440798a4a14842938bb9146611a45da8c51008e0a0c7de83930a3e43e41d88b21091a028c03b8079006a00cc49a89ad14c23b345538e0505fa312c0fe84cb15da401c73d8bc10c9e19545df86a9177a306c60c8bf30872173a051cc51008e28cc14185270a422ed40018fbd076212342928bb921f22c84233887b2006070c30689ad01461ee426e83cd0ac616d45df85fd85fe1a62246c5270a4221ec36186cb178216d468240a38a4a14842938bb910f62ed4801860d02aa071c0e18c51008e28cc1418fbd076243e423384690996401c5e0864f0caa2efc2da85bd0ac617f403e848d01762e2c6a085d7014512362938521135a2ed4141839318a21494504813d091a04bc7028c01180a300c3d4814aa00f28cc62885270a4214342468b8aa007314429285210a4e2ee497c8fcb8ca62efa7dec5270a4221ec2928bb9075600e461a90589a0b193c5df4c3588ba48dc3e884bb0e1e1a1c0e1860d0ac60f3426f4283808e149c290828316ca30d4624c6fb22a230dc1ce8bec986b30d40018d04986b1484293828316ca011c1c6923f18910a0e51980470a4230d41ab86b108ce0a0c41c8f730712158c1e38fa501be3eee48e8b7908722d727b9c8390822105c1e381c71706158a141cc3514661ac422e804705060da437dcc2d072a30da141cc3514661ac42338357008e0e2461586b1186a28cc22e804706d22d6c3588389186a12cc0238c2d07462fb41418fa5037e16fc88b85c285071c2c37d828304761aba61acc350d6134162c88c4c9893003c1b68c43985a0e8c5f64c418386071c8fc84de986b28cc60a8c350e2a30ee3888409225e12f261acc1507120d4c51980470d96000c6268c15186a12dc1c48c3a987b1cbc2df4c3b8a3e1c6439780470b7d30e698f8c2c986b30541c483531466011c25e870f0d06308c7d28c2b878e158a611c1c50816137a60ac4bb0972071c38a8416981f0a0c6264c0783b23a6a5bbc2ff1f752d6e0018c4c946714f4519491b980e2ddc48d8b5a980f301c4a584311251301e219843f1749246e21c891a97fb45440854a338a42148c5198b2b88922dd2519c5210a46149c5dd9157101a2bec2928bd921f22cac5d18be10872252406f84170e2a3dcc25f8873146601ec53681fd181d2fde06f8949173b10cc5d148e191c230ac2428c0691c311e44704b918822104c38a8b89838e13025c3c5250a422f6c292852114222e164a28aa388722e7a470c47d18011f8e20884130e2243623f0c4d709b21c4487047df8302421a246c5210a4e282423889ad091a04bc6148c0107be04f401d8bf48f9730a41f68c4087b70f641ed8c2e8f8b310c1ec8c30891b0fb423c83f107b212146208bf7180a123461e47c1a5421042365c6c70d96158a3dcc485090630ba34cc703036206dc37e86988f6b30e41ca8c308f63)) (q (ReplayFast.packedGroup 6 0x1c62141c1fd0a7a148c290836f05060dfc5954377800616041bb428383fa000c141863318290a0e291853d0a420dbc44281fd01122f2c1418839082e071c1df8003182a2e0c24784bb06f22e8a141c0030a4614842c0857505060ec45ba43bf8a7a1484291836f110a07f4001840b077e2e44208863310710efe29e836f08160f1429180890a422f2c0fe80030c861c0c28f81b1036e1bf41bf8b75077e19743178be3137a0c1492983a7181e1c621dfc53d06de102c2908523110a20e41df440b8a4614841d78ba2877f14841b7853d0a4607f41bf83be878b14f4290852306de07f43888713077f3e945fb8b7486df07f429e8089000614841b787e10fc60d5c319845d09660dfc1c48b6d077e13047d243bf8006184c97083c506ef15d4994436f83fa14f404480030a3e14841b781c5081a102c98584c10e1e1a1c26d845d08b62e521b7c3c703fa14f400183bf06de1c3c3888631082e0dfc1aa80030a42158c25d85810aea133c281436f8a3e000c0fe8377077e0f1c1aa853d0112148434985630b020dbc1bc8b948d27147c00181fd06ee0efc25d43778c66136c0e1837726150dbe0fe853d0006147c290845d09b6070c1bb930b082e0dfc1b7857b0aea0de4281d32916b90dbe0fe83bf078e0d542b141fd8a7a022400185230a4a14845ec8883178e1a4c0fe8bdf0cbe1b0c333883921c60f1c2b1836f0a06105a1b7c5210a4a14f44418089178e000c0fe8bdf0cce197c2918bd90d261b0c41c90e3078e158c28f81c50816136c90d86b1091e0ec20fec53d0a4a14845ed86d10d2602245e3852317b2000c5cf8439128a037c1b787e1091e07f21b7c53d011214842928bc70d261ef45ed8b9f0f761b44441852317b2000c28f83c708124b041bc858106dd1ef6290852517b62e7c21c894501be17ac368852317b2000c5088417078e1c44960837918a6123c280921314291eee29085250c2e2e7c218843916e625141c087b08d2714f4292852101122f1c2918bd9173e14245ef8003092a138444186430e021bf45ed85eb086210e436d8b73128a209406f881503fa0f1c8d38a6b0d2647fc32e86650cf620e48a984ce8d271c0c37e85a523721a4a3dac12f08cd112e2258c4e8f6718c431992128d8f17ac6274467800630341fb83ef17e24554600445583021b3c19140898a4a14f429080891fa62e145ed440f86660b5a044c089037e071c06f840f08aa3ec4291852112922f8c2338b9d16e9119e33f882288ab103c04481c708e2000c29185210d1e11542338b7506fe1b1c84b88228d070ec489d83b888cf103c04484550a4614845fb4455811206fc7d8440f811206fc7d880890a3e000c207930b0982134c208835508ce11547b944678112103c260868309a610441e386870006119c363c5810aea0ec222dc3550006116c7b943ed8006312c1f683f5185a2fe42c0905a8d07103c04484c1182a134e38784b31845130606f81c70a3e1c6426083530712102c1bf85210d960ebc9028b5c898313042698410881f02240e38715081e12fa22dc4bb0b020de622d83788b9f232c21c8a6e899f147c22d8719099e0de661783ef18a507f67d281fd075e429c1bc42d789fe436c16b445b87da0fcc61943c58b02158a1dfc6170712105a141c7b507420e6c61340898006149c29185250a420a0c2e787150c361a0c31486350c66305425e837f0812070c0de8fb116ea2f842188c3f188e305c08a845b0f9a1eec1e283bf1822022494446838e2a435c00185831071173e141841706fe148c2e78ff11235173e2918521165513562c0836889770d542bd8fd886df4c2c2b1428386de105c1bf8455082e0e247d283550a3e0a0a233c3550c66158a22ac0030b0230b4001857b189e15d41f7932716be187c626436f877a0dba225c3ef0c3e30c21b7c00306de18cc38a90d710710ef62c18002875f000c2bd858103fa0de662283d918650dbe38a8c3b18290a0e36587191f4a1a0c61541fd87ba0fbc61440798e161c248cf40478ab20e247b940038a7a28cc0018c510a4a1484141807903fa011c626836f06fe0de43298bdc86f30dfc292852117b6173c20a8af90b7a29ac14e90490a4a1484238865717be41b409f436f80f2314451981fd008e173c141841108261c540e38823170d011e0fe8079050628cc0238c510a4a14841bc836f06a60dfc1c18381178e1b2c24e84a318461384284850b02562f7c5cf8a15075e0f1c1e484090ac60ef4320867b0ca22f721dec5210a4a26ec09587010a3e06d40d886fd055e046c2638023169a00d401d82b507762ca4328833305f247fc40e86a925590ebe292852103621f7c7d28b4d0e2a20e464384c686df0de403c8a330a4a148460a8bc706de0f2490e436f9466011c141807903fa0ec41d985210a4a305444184a3075e1b1c5cf803506de105c38a8bdb0c8210e408d90cd12890dbe292852101be0dbc4a243af806a20e42088417078e037c07385630b6e01f21bcc1fd00f20a0c51980470a3e14942908357075e0ecc1bc8bc708ca118c41c8411082e0f2426a84cb037e432425243af86ae01e41418a33008e1494290837f07022f1c23188390ac60f1c7d280df08ce0ef21b7c43917b507f603c82831466011c292852106a207f41b783af06fe0e0c5e3846508c60d9c01188390792038c7d243af86a2) (ReplayFast.packedGroup 6 0x6c437e8bb502fe47d45e0840f135905fe2938521008e2ed41b78525177201dc33f8089070a01e450483bd10f6148c5dd80030c861c0428f81b503621bf42b189ad025e04fc605817f17823f142e88bbd0c3e30320bfc2d7066a0cb45598b47049e46f209ec467171501de29285210a4e011c5dc83bd000601dc09e81c302fe19ba0dbc5270a422ed45df85251772190c38181b1036e1bf446e82f506ee2c8419b8fe682ff18cc31784bc827b0ef402385270a4614845dd887b0a4a2ee4044836f070a1b2c0bf84df027a004403b800321760f4a0bfc00300ee0ef4534413d8a4e14840238077176a0ef42918bbb10f614945dc808906de0e14365838700f22824001817f0c6611a42b1802317160f3426e89ad027a45c43da417f8006011c29385230a422eec2928bb910f60ef4044836f070a1b2c03b905900f2136c28e86ef0a4e14840238b8b08962ef203bc3bd008e149c2918521177621ec2928bb901120dbc1c286cb070e000c22e817f00ee26b20bfc49506ce136c0aec17f0ca901de29285210a4e011c5dc836f0a462eec22e8089070e01e4504887b03621bf41dd815d02fe06040bd8b47004600d403b8033093e24d4270850917162f040fe875682bb14942908527008e2ee41b7852317760574541845d077a21ec04483850d96000c26d85090cd505762908527008e14945dc836f0a462eec22e8fc916420ddc1de887b01120e14365838700f2282400186430e0206c40db86fd0386054426d84df09c2125428483bb17162f0403183c503fa1b6c412875b02b90f16019932486df1484293804716ca0dbc1e284d500050f1629080470a4e2d941de85251772148c5dd800308ba12547ba91511f8221cc08290f501dd02261de85270a42011c0448c4916c902260238079077a000c04485270a42148c5dd8525177221ec1ed8bb521f22c8450486430e0606c40db86fd135a0f141bb88dd177d0f6e1b38c34878b14842938525177243e459089ad06ee28242918bbb0cfe4be43e88151176a04bc1e28bff0d4e1a0a1e2c04302790dde17a82ff06ee2efc1c4c67f0e5e1aca044c3bd008e149c2918521177621ec03c8a090762022436583b300c614945dc90f91642168400189ad06ee0e2433f8443177d0e262938521135a168450485251772148c5dd851f097e1f440de81c7176a04bc34c8bbf0d4e1a8c8f28bfe86ef0bfc17e848c8113149c2908525177243e459085a10a462eec34385b50fa226b45df8bb5025e17f203cc0790ab20dda03cc3890112149c29080470a462eec03c8b8b0a1a0ef443d80030d96158c31991a30e9207f49608c4e8713148402385270a462eec03c850d0a160ef400183798aba19c21bbc5270a42011c0018523177601e428683bd0a1619c21b7c04718864ca42f386fa83fb0fdc1f78bf481130ef402385270a4614845dd80790a16416401c8011000613548aa8b8b10f6022436581fd235a45048d141fd96b2313a044c5270a4214945dc83850f521a0a03cc079077a149c290804710f614945dc8523177602247e0803f20b2485c61a83850d95022600180790f7e149c29080470a462eec0bb81fc80f3000c02385270a4614845dd87b302ee0ef443d8525177202245c5837900f2069c7c281d91c1e1d820fec1db0345022600180470a4e148c2908bbb0f6605dc1de85270a42011c43d85231776000c5c5837907b601e42ab87490f9501e636584bb09b9011e0238377000615d42bd858101120f1403c836f0a422de42258b5c808f022438483c521ae01e41b7838903fa1c2c29080470ac60f1c7d280df240a3eea1e2c3c50a4a0dbc2908883071207f4044870b173e2f6c21c8431128a2dcc06f9076878b0dbc2928521000615ec2c08c39173d0ebe0ef833e8713022429185250a420dbc5ec838900f22dd21c4c36f0a461484224436f8e6202220fec0890e6207f2141c3050cf107f629082830a460224384870b000618cc2928bd903fa0dfc5ba855d174610cc4a480df1f4a1cd438482a109790a0e001863301121c2c38383af0506136c90981bb03860dbc1f6838901121c1c00186330506136c0e187090a4a148425e8b9e8713022438380030c660a0c26d81bb0a6d0dbe29b80030cbe14942908a8317be2e7c50a850106663092141c0890006157429082830a0a126424a850b06de28044d2812d18110dbe00186ed18724b0400142838112000c376828306de0e221d7c41118463e921c4c5250a422f6c5ef85530aba2e7c30186c686df022400186ed0e5a19b2141c089000618cc385870903fa0dfc398800309aa1bb42b0855d0ab21c2c383851f0a4219b440786a326522de45be86c716b907f65c484168113000c044853d03fa0a0c1b786330c5e0e245c8837f075e310425e43af8006154c291851f0a422f2c5ba84950cba4c2c99485a1181d0e26001836f0c6607f428f930b081230521b7c1fd0a7a000c29083890b0215d41bb836f075e42545ae436f80060e242bd837706de0a0c0fe853d011214842658c1506fe2db45ae84990a16119c1dfc9f3025a266a1c4c1fd06de0efc28f8388877f0d5c1aa83530f810e2641c80471ee61b2c2b183c71f4a134c38c436f850607f429e80890006148c28f8521110a2f2c2458495182a0dfc1c48b7526520ddc41c856306de1c3c33f92f286df12f40e38fa50bba))) (q (q (ReplayFast.packedGroup 6 0x2848b08f10848704341a786210faa159c1c985890b5e1fe43e78f97000e0eac71b40078502173490180070485116611a9138869f0eac1d684a70aca17e422c927d012e02547098f5f1c7a0a041a78ae68bf301541a9912c88b349f491c844708b224b22b2c4a7075a0eac02a8353006e44a401180990122026c6a0827d0aca2b9c55682971259159675d88f1054a29fa253c353094e00dc81d44a785260a3402a8353006e008c12480c903f1111e0ef8106869f0fbc3f0410d821a08743da8e15021a189c10e87c1042e41842c18565104209741d683ab0f760e4c1f7835b0f4e3fdc2fc8f7b0daa385a086c7c1042e41842c18565104209741d683ab0f761ed41c9810d1c3a386c1f7862506b61e9c7fb85f90daa37f2086c2190f82085c8308565104209741d683ab0f7600dc1c9805506a60d3c38b83ef0c4a0d6c3d187a50f4e1f243e18ff70bee151c03e810d023a1f2a086d0610a9e208401b83ad072601541a9807d01d61f2c223810d0232045c08d8401094e0e443968eca8e2f085c830854f104200dc3da83ad00aa0d4c38b807d0f96047408c81170236129e3e883110dc21f321a7c21720c215943e08393075a0eac3dd87b500aa00dc410854f0aa2160c1a784699baa3da416a8f06869f09741f7862506b61e8c3d687a50f4e1f243aa87c31fee463c2fc85f70a8e172c3f183531c663bc413a80a11a76008c07c810d088e10041c883d7094e11a41a78ef88fc7097436a8dd71c8e09d46b180f9030e02d23e0c3ad07561f043ea47e187ba3c523eac3ab1c0d1f4637d87cda4a20e423e5cff522523db23ddc037042e41842c187bb0f8b381c3e0c21d1e451eee3dd87bd9c2e08747b047bb88e211e43de821d0f7644fc7a747bd88e2381489f8e0c8f7712146e447b5842e47023d9c78b0a351ea614980c90fe909562eb82548f3f0234059424b8aba092a3bfc1bf05251d861f78ed08eaf037c06c83d28e6f37bc1408e2a8e5b129c1a747179dae08746f84713a4320342381c53d14dd1c0613a91d68b331e943d38f9b1fee490c2d7454184fe430222cc0f91ab1095622c825501320a4a25bc35305d60bb40e38f930e2a166431784b70ac60f2e1e58fa4811700bc04580b30ea21d543e787ad048615041af46fd81ba0a4a37dc67f09791b8634592968997132c23646df86fe1ec2125c24b20151b1e19582b121fe1e6c8784443888640f235bc03723a51ac61ea91a90d2716747da83d083ff0a040ff466984060a4a0cac16b065a06521bcc55106f119967f7866a8be3126c09f452d892a1c32295c5730c05131614084c4830306044e388a30a7a11044e14181a15a0602139c1c12615094629690a28303272429e866910961a4c45180dd03be0a4c14882730d6e1aec35c8997137e424c128852b030207242f88107232a04222f8c05b03be037419f832305ca047c188815904621edc16c42739392270c358897f0cca209c3bf85f1066219a406e8291047e077c08380a504e51ac633480dd052208fc0ef907f132e0cac7b689630d3313e418d816b0f3a041c3b380a523e119964e4871f066217c433286e08be317c44d446938a7a270c22089c68d0711c409f8d8c8cf3154c30146698cd214f44e14669938e186c21489b0862f05ac18b466589ea26a20bdc17b08ca136225bc4b70721171e2e383230d9219c232ac6551382269420f89ac8cab472c8e4464b8e5e2a62323c6c51fbd19167f482d88bfb0dfc50845e78e5e3f4a2d5c9b50a7a26cc21a89a28a8b1cbc1a1451f8ad60e948be450d8e5e3e3a0d9c32b0365140e38887170e16486c39d44d586161a0435944d3a622195c95144cf87ea0fcc6a344c18baa0f5225fd263039102c686780b0897715bc2b585711ed112ce2b9845b0c0512362b585711ec1122e93a8d5b07be3d0a233c7d5158a17c45f5445b8aae15442e041fd83fa3c3a225c55f0aaa180a224c5570aa216fa221cfc91f2110ce87c90c11a19103e85881a083ff1cdc0ff440d805a061c05b440b8b1216ba1f6cdcb1e4a11ec7a843dba5d633a40c58d16879b27ec5cd84f917290ef62a38545077a16ac322864725b50ef62a387ff0ffa1eac7fb835b0c9617ca1bbc04526390dbe0f291fc864f10d455942d7a1a21e7a0fecf3d08f23cda0dbc57d22a506ce17d82b10cee1aec0d988111bed06ce3c68797036506d686080e900bd057e033815e836306f41a2417f826607540b0413d8cca19742b140898c321c6203cc1d9018a069a03bc1df2215011e319848f0cd1000e29e80470006149c292852117720ef403c8a0901120dbc1c28077027a26b42938521176a282409781b70d4e16f4530813f06022ffa09ec5a10a4e148c2908bbb0a4a2ee432181b503621bf422e8fc9164226b409e865f0cba2a0c5e08bbf038604b419991130d6a206427090e6827b1484293887b0ac614945dc8523177611747e48b210b421b2c32187010dfa04f45df91131022204c3c6880924d20abc0bf818105622d1a0bfc87b0d96137c26d902709c214241938bc1168e0cb436f413d88ba147c33f80ef03861a8c2ec84de80ef0ef402385270a4614845dd887b0a4a2ee4044836f070a1b2c03c8a09000601dc33f817f08ba197407781c3135a04b426f84db0976126409e417f8a4a14842938047177201dc33f80791412000c3218701036a) (ReplayFast.packedGroup 6 0x127c77f45b1805601ac3a787ad0ade403463f83fd1a99156e1a983551e6a0c34462855b1e76452434c8d4a8ab70d4c1aa8f35093f0f8c433430d86a60d4466388c50aaa156c2e19211046e171a16dc5cb07c617da08ac22f042501b64628561004215541a38351002a0d4c1aa8357192a39bc74191b31cf239fc025802b106e217c10b830d10c207e415e8e4d022a0ac424f87470f461fe4035806d028e074c17c8e53046e08ac7448de50b6215ac8c087a105b61c84955449f84ba1f3c3998245011a389413a8d1c861b23141a88353236639bc1aa8e7f06ae3a0c010830d0c8611e4435849d20563fd40cf886707ca3472186c85f1d1a0c34184802108f7344c7fa430d918a0d441a991b3192a217c1ab8e831cde15842aa8d8b08f62114435815b025a127c729884d061a145433548638152347242fc555002a07da429d2b91a7121461d780ca909f344c06548498abe217a100c58b0401210e1a88357108337047938dcd08f63d4a3f4c70f0de11a661f288668abf1fa42af884101d2008400a8851027614f442781df06861c2c831823f0ac21554397866b0a7a424c42186991116222491a884890870ccc19488648d33424c34c886510c64b24421469983be0374074869910ee21fa428d2b31fb5210685687e88abf1fa42aa80150abe1f640fb455f8ac2008400f855f0ab60af4420876304b24474831484181ba3f4c75c8d130e16406c149483f9a263e3c3978310907b076c88b47e98a7a20f407487e8907b20f429e883e907b03a441e842910811d1639787448fd3214442987e890ef107443c48718e0e0d0a0c2c32d03091fde39085a50fed214e21b842110f52146443887d083a21da427c851109e1074429484b8e563f8480c47e9885a21c2074c61b06a60d5407484188f2f3d3479084791eb9112e856844a8ec73e047c7474586160d020c9c30b0d020bbc0de874482df05ac0e8872324021fac3f387e9102a1e5c3b1816f03260b141668a18904f3e448794825a40a4ac2411c29d11dd1ffe3ff8a6e8c1742b4305410783be041a000c00100aa00dc041410781be041a40ec4291499204e3ab8d40901f29fc514829d15591ffe465829f14751ff62e885d30e311f8e0a382ff15911f8685686088fab10d452e47d192ce0a7c44747cd82d21dfe3bf83428f97153c8bc47c9870a1a2c7db4001a38200023e1c42b17191f0631986708f2b2f3449f8437172d15362a687948f7740242b185d705211ed6948813512c11dce38386408e5b17442eb9062830b1c7c27c81848e2f105422141dd833e077226ad0f31f12135237dc55122dd18fe3478310835f239c0d78ab48bf31b840938fc88b3306fc385829089ab3eac14743cb88c2054437d43ad81c60f2a1adc65b0cc2158a1a7cd130a3904360df8290812b1cbc26a4001869e0ebc1d683ab006e0d3c086822d012a49f42cc821707263af476880091d9e15ac1f780010bf20d6a2f9cbe7165a2fa40d98b4e8b3316642e3c72f0681166600e83531322422c25bc7090681129e17c8ad2821b00dc086434f80aa00dc11a834f00f90fb68798faa869f0d3c11a8fdb10423f4c13a870b20c50d3e11a9061046a00dc02a834f00f90ef651f829f119d0d3e11a882103be01542a78f9d046a430404a801d006e0d4c1a78fd30e121cbc85a831104fa0bcc07f925c869f08d483085510a9e208404a801d00aa09d41a782a124463f4c7ed81df020e037c384870707224a1c861434f812a004c086c05500f90016395877280030004002810d1b9612147b1410d8756000400283ed08e2160c31990610ce208d4884400588e2025408e85f30c7d00061c9810d048611c404a801d07560d3c2d787f90ffe1ff43e78f970f563fdc1af8031094e001c000827f096e047408c811b000a4b2c1de8583238a09748a6813f0b92171c12d43bd9aaa11e46ae4005823a09fc1c985af0ffe1eac1af80050ff211c400e83bd0b3209d472085f3a0ae08d42d9cd13027d166600e91c5213e154412b8e40877b0d2423c83bd0b3238ea25bc39306be00c40028349003a12dc32183bd24ae35f42ccc7f104ea172412b44b7802633cc6e68d7d04ea3422253c4a719fe35cc70b91c504ba09d48c78ddc869f0e4c08680950756150c2c484a7069e16cc3ff87fd0f563fdc1af85f7006209741368d6b238a38021a7c3ab012a16242538393021a090c347834f06be00c400980551ae6385c82b811b0b0608d46f784b71321129e23c8e05023a38321a7c68f0b12150c238810d07261e9c2cc8ff704ba17cc368864f069e19b4681434fa38e385a121c02f06be1e947cd85af0b1238541378598812b0d3c121856b021a0e4c02a8353006e008c04a862107de1c5c39684a724762b9c4eb8cfe894f01ec1f78621125a0e4c086872d006e15ac14b85991fa20d6c018847102822d442538cf28e5b0fbc310856b04de16642b24717812a090c1f7834f0c42043452d45f98b3209740fc400784c6001a04ace15069e189c1a98055006e008c121856b021a0e4c2c485af0ffe1eac2b28d5b078a02542fc835b24760d7c2388281006205046bf45f987b23d0a2b2c3f1005e0d7a121c24307563c92121c3ab048609bc131826d1c5a0eac6a184a780aa0d4c01993228487090c1a7810d0c42159c1c987d50b1216bc3fe8ff7075601541a980370046)) (q (ReplayFast.packedGroup 6 0x138c430487b99f608b462f476b8ed6497a3f8c58b0fe107fe1d985910b8104462a985c0811f04441a681e5011e07fa43cc27523ae15447f248778ab219ba438c2371fd91e8610e87a090df08cc8da47a1874a464c3d0486d801e43b2435c00f042104562c9811490d300d409d4867801e084a432c5930b85139645d88b309ca22d242ac855176921862738a0709ca27fa273c4e709f22e9a303c55d0aa6181a42fc57d0c0d2176539865114e1215e007918c905b00444164855885610b45e6476b8a621daa41cc5791071214e2c2909e90a31244820484d8aea1a9c8f648498ece446a423c707242d21160e690de80bb017490448438b7216d42b145e18142178412b459b8382166a41dc0e7004520e611b8eb0906f1b0c37847f38126224a3f3c6b909ca1fcc3f38346903f141429d81bd01dd2026021811d09220502403c6350b06101c15d8013040607da3ddc59525e9005600a87ba86b700541ad4803802a4b923f6c01521ed092e00a824a827b005409e43c5802a0f12365c0150d95057600a815c881f005420747dd802a29e23dbc0150f6d1f5e00a90b08f3f005497e467b802a19ea3bdc015211505ce00a81728edf005441c4761802a48323a9c015226519ce00a86728ea30054894474b802a44c237cc01520111b1e00a90c88d7f00548424699802a402a349c0150df119a600a86be8c5700547c9460d802a1832011c0150045158e00a85628beb49e448540e19f561a4c96780e08b630fac1fe8e0286bb00bc1ae456183a215821a9c1d106a5161e116876e875b184c1d642fd802a40ea0b2c2fd02c9066619481988ac31c7c862455f860a234a2adc1d52375155620d8dc289db09744e544b18666215a24fc0e7259912361408e3488f3037c7d2445383b642aa175c70b216506c617682eb0e1206c2228c31f037621c419042c183a20b02206c61b1f1110165d58b8f08521cfa1fcd2a70fae12c21f2c26320410f865be89f309da2dd21edc441086a236a1e1cb6b166a2dc45b486c716190f061ed9036872f137c26c86c30a390dd668d8e6d07fa3a021b7c15b19290d8e21c841f11350d5e2b8836086ab0c3c884435389e629ea1a8c7110de509163bd8244868f1c7c82e41fd8cee07f217bc70f0de5090e68988508473492c6a98f1907d635220fec2ff11c5079e1fc8ef31dc60f8478241918e42168c5bb416f8652139c0b7414ba09a14ca05bc72b20a102ce0ea881e80db0374334402185ee064200fc8090f1d006e34086ae802b006c12e8555002a07e200dc06d06a2006c42f82351d7a007c79382d11db9007e036885f046a1584010401b80360d54776801b00da15841aa801f1e8a1164010c5c722123faa00fc01b06aa01b42aa82d51b7a007c1688ec2803f08d4758401b829602cc036801b003e02341f2802f0042155400a81f703f23fec116827703ce07f43d680b7047107f61f2802f06c607f41af41e7868e0d4c1ab8e611e023bdc7738efd1bf238bc31585870502079a0a5c14b00da1164059801f011a0f94017802104861eb405bc755016e060c7fa42438ac21554121414b8036155400a81f904ee01b48ef84590166007c1f2802f0ac2052c11c824386c611c42e3866e8473023405287a30f5a1f3c3aa80b7081a40d46be91d91b15052e046802f068e0d4c1ab8ef71dce369c6fc91e10222079480040b380da006c2b0885f047208d424685c72212441a00dc06d003615bc2b58478803701b400d8351002a0d4c121814b0726217c11c822d18ce02cc075807e8167172c00f808d07ca00bc1a3835306ae02cc7e187510eaa3e8c3d6880707860d8c8a68f4f1e72384c228845306ea0dba0a5c5cb003e02341f2802f0aaa00541af87ed0f461eb43d38fa11f2e3e8c3aa8ff707820f0c05980b70bea1ae40b681cf0e3a07dc036835306ae085c11c822d072e39e47418c131bca10140a543978c420a7c79c8f491c25090e00f808d07ca00bc03683531e760e5c1af87a30f5a3e5c3aa80b310be085c11c822d1d163d7c70a8243053e3d221cbc3531e7601b41cb84799ff63d7a225c175063d007e2aa801503ee01b400f8351002a08e4116844b1a8639bc7918e0708f203341a8827b04ea3c9471b86210502212223cc35106aa3c441a98f0f00da01ec508839b10d1112e225847900da08d42b080210b8e44246898feb1fea210c8158847060a220223cc06d046a34b40368239046a3b3c2b583531d820d547618e53042e155400a81f9229209d47688f871c560f8c8c08803231d112e036823906a60e5220cc2f5075d0e561ca83a11e7107f61a8835306ae07f41cb8f4f08f23d821fdc7611d790c3696c83fb1e220fa46a140e98d4e171a036c35306a2483c186835106a63c3c1aa8f11118a01b4225883b10d20d4c1aa80e901be21744368419053a215489080f288970d441868cc501f601b21fdc3e107f63532186c30d08962314036855f10ba0a7c436444b893e155400a81f9118a0c3441d844b018a2134856833310dd112e18688c51076155400a81f7042e156c1a883550d321d2c02585b108961f723a5ccd307ca318a34cc8c5061a219a24fc555002a07e412e81f7042e156c18688c506a20d5465b8eed0056012c34c806b0e961d4c24f8d3910a61e7a24fc355093e3bb234cccb706aa3bb4186806d118a03d469c849fa292) (ReplayFast.packedGroup 6 0x29a413183a50299096611681fb01a23e947bf826100be247c40b8258866b098c1378d3b074a34ca131cf07074a3b8a130cfa500be098c1308cba84c709841ce8ee884c30e6c1d38cb284b321ec2018918821b0cfc553810c81a309740688f551fd207cc41081450afe1d7a0b4c33f068206fc84e414d84c638ca068c0d11a26034412c839304ba08dc11a8f9902d21d7c2bf81f90022053483a8260829b15fc1c5814d052505a612e8f99046a08dc12c803d1fca45242a880c9066a05a48eb42f1846a0aae11b83ba84ab041454a41698dfa4932068c25904ba03442bc82370b7a0ebc19f834102d206ec0de81bf0e121c1c14982f11fca07e4008801304aa48ac53c4255a11e095c191855d0579034612c825d01a2123412a823d067e0d0401b81bd0e121cbc0fc82f10afe48ac389425584ba3e6412c839306120c3c11a81690ebe0954130c8a90bd20aac51982611c660a6471642558afe07e4009825510b22a9a3afc259072615862d78a3d0d2228cc1378f0705323b8a246c25d00f60b641d781df215a041418483430206182438380d9126e094c12b83230aa2157484081f881a3097406880ce866b09641c98aa10d5a2a0c5348299054b38cc1318f06852f22dc48a894d0ac225520f3c2a503ce0a5c582833513c9079e45b833512a9034601e853d042e09641c9825d01d601ec1d781df215a469c890902906120d0c0b48f991fca452438386fd0aa2475c068875f23321d2444581592106146c55086ad150629a40f3848c9543097c1368ddf1c8a323414c8e38950732f41318c8a891b012429f900d091929a671682631dc528f665e826f18bd28ce69d82991a6522a612f826b19ee344462d82991a1516be136826b18d235846808d47053329a414c85ae8d5b376c1318dfe8d2333ec1378dfe8c9b2a0c71745e99bb6098467d454d8c321ab2155cc8b04c2317a12cc25d1542153415588a904ba17a449b81f103e600440208551116609622f4c25d20de153615584ab8456344a1c5c1c5037e46fc0d042ab8bd212ac51e84ab115217a41c9827f04ba19343489109067e0d041c59023037e1c2c3978335052215345538713055642e451942ab866a09747aa826f197a3b8c1558f06954f15fc8e8469184ba41bc49b8691071607c40f9800f0022153c2a891a1109609623fac54f04251a46197825d03e207cc007854f0b06084c3a2854d0ca234fc1378f0a8beb097483744ab915217a4115822d09561c4c5539109067e0d040de87090e5e17d43fa8ac904de32f478380f50d2222545598f0a959322a469c47f5854a1fd44c88ab39dea0bba553c8a9045612ac38985e904062a8e1a08a998e5e48aa40bc26f01ea32f23fac26b04da0b446b244ab845609742bf81f9001e004c884833f06821fd48e8860525e212ac0dd81bd037e1c242ae832505220afc40b487b81f621ea389c71304da09ac6984a33946634ea53cca7904be09ac68348a984ba3fa41158d130bd22fba152c2a5053222a419a88fc8e27349c1378eb68bd309742f48a9914e6077c85687130206182406c80db235624da541c2611a7129e669382611c510e5e1cb851882b7056c6d345e984ba17a416c871384ba2a0a2f4cfe9007a01ec53c85e90e252a861178144953309745398fe8950708b44104a7b8e4e1bc253cc0c91fc929ce11583ae8f9b084c3eb87898c5607223a3c1c5037e069229fc02b009214fa396c0dd0e5a1f32119c23320591ab638a870b019205a42e887f506b61ab22b2cb23052514fe03581130e8e14fc8c842ab8ad603d411386270aca1eb43c482aa94d316bc1528c7c94c714f47bc47cda45e0a4a15bc2b70ac51ea63d4872b061e1f32530c6eb04e51ea619f9109037e1ea201fc03f0199293613985628b5f01242c48227005615ac2d748598e5618e442545afa02e16bc14b8858947f01242c49182946b30f41a044039a6e100c69a4a338d2234fa50cc88b0199285612e860893ff046c01147c18b02123c3e0489d913a04cc09a888c913b227409688b0937b1b2c4de49cb82ba136a4e4c6cb09ad26fe73082d51d1918e631c82bc937b17741eb49bb8d9613724d8c1290ea105f60be817900452216442875e932f34641ef8e6c92cf47542be8bfc92c739cc74083d91ce9232e4b188cb118229443d8881c919710ec21288cb0f6229824b1ca5314de233421187b114c500562be801492c3141407787090a75016e02d805703911fee0e287fb1d7e184c20b491b84ea471a485c5691f2923be12e8f98888b16140228444864f107c19348e38ae2411a470c4bd02a2050246ec8dd11c2371423f8db091c311cc23a8dba91bb36d46e948d38e4649847dc87e2918b02740e448bb8d024a12459c1db1aed226e1e98aa115390f4e51a916887a30f4c1e885dd09b51a2e14491748bf3040407f886103910706345815723ee17e4011875102fa072202ec1c100b91eee0e087ba912707045b747fd83821ff225fc1c1097d02260e08088911f0704989488b83823aa231bc1c10c6d22260e092ee910f070490f48858382373a441c1c1243518e60e0863891030704888412183820482363c1c10d8d20c60e088308d27070434946a983821aa2351c1c10d4521fe0e08fac90fb07047cf471983821c620e4c1c1039104be0978e6a90c307040cd8fac871b070402e838c89c7))))) (q (q (q (ReplayFast.packedGroup 6 0x28fe4aa829b160928f650588b70856286a47dca3d053a0a9c47d4a3d96060a6c4a943bd877a29d251ac76f082d28ce52d88c3088229624fcc29b054e2b9a4f0ca4b16c216945af49cd940627e42148a00938b3cc42418f289377153c7fe49b384ae1dea33cc55d0cf1265e009901c932b1694497498f9e02369c2418efa931b3a3472682cd1b15262e73089819d1a0b546c5469f8d3e1ff409e495f8aa241824adc30b258d13fe0de81a0825f0734097448789fe121a444c71b1111139e27b84e68497154412542ad80d60ab223bc04108ed09be13a826e927b09dc55342d780560b5a444c2ff150d0aa603582a88f931f2487c45d18ba22222045c0f9011502e603580b8926f384410e8f5889fb13bc27e8a0c87bf34b41ef8ec2856f008c0bcc179056d24ce7908f27090636ca3bac6350ee915fe0e6857e923305ac88148cf8c560bba26ec4df09ba122428e4477a39e154c0fb438b88ee0e2c78f44cd8a3a146c26684a29177390466f8f611e4e385c66c8e8c8ed31da47b148a989be12244dd473b8e7626a23a6c9c3132a1d344e242b7856e0c92447c635261121ee75a8e51044e329a435c0490b120f9242cc3eb1d8920de7bd8e608a032d845998b6303662c2a27ec4fd0a022f4240bc95f138a43ac4d9460d8dee20dc28c44f396022b3c57f81b315a90a6614c8b7c856f093c15b8322897b183425e409d813a096a1c2cf2d070a3c7446e44ef8a6213bc1e684f109e6281a402d2ed205d094612887188eeb18cc094405b80b60842060c0bb0182008a370c6c30e31166e2cd820e86bb1b848608774816300bc058835c8feb02ec06087f38c56008c0e4812305e5027e0ae809e873701ac7294395872a3c3c1cd8f228d0f223c5c18562854b1a1c15247e38aae0e423dbc221147d1ed60f981f10a9e21aa3d4ce6519220e9472c475f80d6388472a82671ca10d6e2c28fc084033dc410041ef86b607ba1f0c4e307c11d360d9898e8e7726ac4c981b313191cb64cb83f107b2346a389c751246109a60358e251d1609a468e46b783a622d2356c25705dd1a6e0e38faf0525019e467806714a91a4612b82f2894f0be459742fb85f60c1425342fb85f6262a18cc3190a351a16441873a8c9b086c6b844ed8c9a13b42d5464d826604d44ad46058af2427a2fac03b0fe517a638a870b0d5d17764b48a51139a2f0c52745af81761eda17dc2fb1301161e2bd86fb0c09034600b80d08aff04b434d4299966e0a645874565a506269a2b0c72f1175153627192e889db04b44f041a383b2068a246c0570425100e4b5812d139d0f9e7c883b6873f07c40f9800f0fe90e768cc80f0873303ec3f142c18b36084a0b2c2c102ca1faa086c10d1ecd0e2e24088dc870b23742428f2c84a309443438562866b12146ae42a5870a167a14cc1b316f50a56499842912790a2e6988d2b07ce34ba137c03d249909b6099826b8cae3732131cdb91b7d09866778cf507c633c212fc48509063c8212cc57f235d095e34486850ac5079e3d781e683eb177438c41e7886e403a0acc7210e462de20a6c69f0d4a1c62086c48509063caa068c01d02b1032609482fc81034a443da85aa80d70974068806b021a02040648579183e2014008893704ae155c2e140c984ba01ac410808103ce043412e806b1eaa03240a681f504c10326064808103ce043412e806b1eaa0e2c12f81f58e02154440240c980d602040f390c10b0e09740358f55198d020612e806b028a0974068806b03ea020412c810d019107d603580d10d6e0964086825d00d603267aa82631fd20982040c03703ea03243f682930032020212cc06b04ba208412c826380d6034412e84ed1fd2208416c4259821a09740358f551fd2097a0f3c06b01a20a52086c5f500d70974137810d126e01ac0f3857903f2004412b8557046e034451a41e784ba01ac137810d126e034412c81e7021a09bc12e8f9904be098619a8a3c84bf09b41358d4718d20e946b041e784ba01ac137810d126e03440f38259806e08d40fc855104ae0ebc7e741e7821a09bc12f822b03ce097403589370bc20cfc1a083af037e1c2c12c41e780d6344c88483af03cd097e086826f04ba3e642b0410d80d609bc12e857f03f2004483a864d04de01ac12e857f03f2004483a825f04d6343a035c26f04ba3e6410b80d104fe0a2c0868261053215e4886822f046e07e484f8a3d21e61a44389800f004a46c4024826307323d243bb874d22d601ac40b8cec85330a64152822d02d10a96086826f05321c4c11e820305b22a8a14cc26f045608d4879810b05310436086822f054a05a2086c25d021a0a9611590f304ba1cb414cc0d114c50a2e1458169051609bc14c871304060d041d78a9885330a64117828b02d10a66145825d021b1534884810c851709ac136826f04ba3e6411b822b046a0a2c6a38d610b5e0e94634428b84ba15fc0fc800f046a08ac11b826b04be09bc0688299054a43cc905839f05161592152c25d0afe08ac8d7828e853309747cc826f046e08ac11a88a90f522a9a137c26f0532344c5f74299875e09be12e8fe50aa209bc8eb857922923e64115823507160a9453486ad029a0a64541438b84be09b48db8aa084df09747f280c9007a4864066825d1fca032453986fc82b7056c65b42639dd609bc69a42619dc609bc699414d9506) (q (ReplayFast.packedGroup 6 0x32614681c5038e03224afc1c5037e0682389c13702721c4a49dce631bf632e476f8e3119b23c0a49ac2fd05211a7e34f91069207240c4f489f692070ccc1948b3a85af023416b44cd899a483a47dca07065627aa20fcb0d135a10b44e041c3838624d420f900e918b04043288938915f0ccc1948b449077254421c8be881c7038c41d44c1a40a3df45af435186a2180422383810822105c07184c086a31c2c1a846598e16167a17bc70905ed10a621488ae86af0d5c2b88658899b15cc266481b802245123cbc7cb22a6137a300c6010cd21bca2e8d0fb1f1a18f488744fd8c560bca152c711054911d600c91a088e71e5c239847f08e911ce2398f26879b13f41e6446d88da46f440d452b8ba214aa45aca1f065627b2446ca3d116a10b4504447588ea3c6a186c4c10a320c323eec19d143117de3ee85f689bf1b2c26f42c5858a0b4c1638d96858b36b41628ea4910303e407d8c5e909f345c07b8c9081330264462482d847a019a410c5791fc91fce69083a518b90cd619a80f518f2121466f4335866a33ca26ac0a109a91f767fc835e8e2f0b2c16a8d948d1b04dc0cd805d004519160e7889e8bf3075c0e8888c8bbf197c33385628bbb177410c822319011776649821f1bc5176e01e88348973124425c45ad87ba0fcc79f45a98b5a28ba2d3c9a709ff226421689a0870f047c15e42a1854228ca030c38700c10dbe729836f1b150e9e441856287430e9c66d83a119890e9e1d383a31e45133e38c87bb0d1910ce0358e751cb209c468c438fa3f64052131c8430bb6177c35141f38e2e0ee2033c0671eaa05141dd41f18c8639aa033c5dd09fe098c26790b9031e019c4b8896f0b463d8416992331b91019e2ee818f2172133c27f85a704c60c1403389651eaa07c40f98645198e003c2a78433071d13fe2ee84ff099f177426785a88bbb42e40a2802684c7098c1808303133d16a600481f289ff0e6c5188a2712f2063c76744cf899e13fa033c30500cd169e66f82d3246631e227fc95f06020c0c4bf44cf860201ac0c78303133e271c2d38e8884c7098c52a44cd8b22170a257c123064911568578e1e884744ac1ac845485470ca41998b52826b3dac09a41c388720a8a09ac4cf1e560fdc6a24101910204044a8842d1781040621484411275021620f8bb480a304d4099895c809f186c95a4033838613fa000c001009e12bc0288085006617e4080438b957e108c55a4101809e021400081010a8a0e2c0278376871714f40278085075e013c04285a9215a00041c58101095e20c4027818f0002013c04284af00aa0e54062803323a6116426685dc8b530e2c027818f000212bc02a803325ae338c05c87dd072a23ea1c5c04f0002063c74485a9204a0e2a027c001009e00cc41a477b82ba137a396cb0d0882240a027c001009e1cb43bd44db8d96136a3bdc001006601f4027872f1f1e4562396c1010a891c5e38b90c088871cb4744404f9fda013c18883af08851ac62a790428887013c1888001006620b44274071896e1dea027c821000200cc0278071020203fc05e8fd30d7e18ac384870b024243a43f986b108f2110c1d8404f800200cc03e882d0c56265c0279158910325545f4842b1789013e02781db1f1e22043848cb5057e154c83048dd93be0a745014483883a2ad21c5ce8b07de39ba152c2a50cd10e161c288dd09060e2a131c30512d10986130826307d60ff46d749c590fa05024ccc54506210c7615f831d04f9047e091811f039116a64f085a914b6168c52e497383ea0f524b2c30105f22912413c14d22110dd6413837492bf28c418289649057227415380808bd317a430747d18fa225ba370cdb715062712338c6350ce1187621b8bcc888f1cac37040018002111c53945d98c3a09ca0fac5d903e918e631c82b9057a2c2c05c480f85aa3a523e1c2e114d1111e223895f0ead115e7c484568f5f361c73e82d51cb51cb630f8e8a8b9f2ea45d884b114050de637d92c085c31ebc3e1892c8543173c21b84351199070620d89c882c7058c0ea897281630de496040018a7a0002029c06b101d000653985e71fda014c0008a73006e20d41d892d7147d014e53982a1244600dc41a91c120c23fb40298d410a9e160c7ed81df147e20c429792d705c20704202831118b1020e08d882a80a71cb453980eb00a62c841ca8a110762020c01a8e6f1a3a39fc6c58999011a04b409980b0964329cc7ed90c0961b4a544504b0ba12618724adc72f0d02256a18cc319094524de035893695a742cc2094a73810a00dc41a8fed14e52b2618085aa949f293c46f4ab78dde161a559c899134e11044d2469f8d4a1a7a553c7bd22112a8e1fb83dd1a9d1a1e832868695433a2c54cc3f71a3916c62d88cfc94f329e42954a839b6e333c2408f6489ab13545254827904e4294691445788ae1c62413c3e315052036413880c950f355c0c38dc695070fac68c4a798aae15442e14a73a64201f2534c92b171610b45d4409d82ea0272528caad07b62aaa527cab708822ae2525c59d08aa459251fc751088d28a673082711a3927266a88b5c926f236c51482a7155904462ac811088e711cc7a9483788c627223e2cb95124e11045cb47bd8ba24afa2eec4a50bba1f143de8837126e1b5c23f8b7091f701ac53e9225144d0ef647d83bc91fb28fc14e82a711f9) (ReplayFast.packedGroup 6 0x139c77e451f99223784024851e8feb339416a8c7a8a3f3964648851f1cc91d867708cb11bea139c71644838ea206aa193d2d3064e120c55f4387870e4a9415d435186a24a044b64645839a1912375ce631d260b2c72746e5833e461a344d30d07f228022c3ccdd043638522bdccc919820fac63044bd803a118425e400b8dde002a29ac57b0015133e26782350d11133e34484cf0b7a0eea267c5ff00160ecc267837f156e161c37585350385133e34483bb001617fc1d985870dca1bac18486070ec2133a2bdc57b0fe9201610190f28f2f465c3cb47dd819e00ec3ee44d987a21362344c6890bfe1ef23fac6070cdd1a2600083ba81131a2404447a18bfe182227fc00f003213fa293c34906963c3214ac1010c9e0a52292c5210a4a149c5dc47878f0e0d823cbc03b02811b6e3fa8e608bff1b6c88486db0bfe1e84109870d0bbe1e5c11b84590dd61b943dd83b88feb362c1648e4c8f2f1b6c3cb91088fcf00740bc825a8db71e8436d85c706f1196638486588db702c43d0456b8e361b6a20dc56b08351ad635a84e3852e138c5008a1f09d2285a18cc3190a391ee665b8efd044e3982349cc9d044e3a822b4c1370d25103e20785688f43002c32585c70f2f3fb4109447d9e023bdc23e8da68137026c51a4673856619ca2e9c5bd004d139e10d85d2895f221442b441b805612ba003c21d000d070620d81c0878b45641e2429789ce0a5a35ec3f315451a1e09f88168c03031440245f983b21fd2291c5230fcd179636588a88ba7188443545c983762182257c5890f410a568f484af052916662db856289ff0e0c26f44eb8682166419f41af835e4a2c9464429947a22342208428896710540c6818b19d510a651e8429111912be22088548953447426f41a78fae069a15ec139026e008a15dc2bd095e0aea20acd9d1d660624693440f81f603e463242fd85f6264414f889485570bf4528400b80160aac83743f983aa17e2155c00b0c123e6485b82ab22110fb6395927a86e70fb42f042fd85fa0f6c21b88e685fb239421c8abe82df0bf437c8290801714f40b78373042615f40ed800b04f647348ee80450066103c24f81c286e7344c0b7425187620eec02a8fe282df05bc12884b31fda47041dd42518a7a0944884416f8a7a0fe417a821300160944184857d036e1f2c33c90a70c06174c2eb82f708a208d413d81eb23ba08dc146882f07720dcc0e190e306fe05ba1fcc33f068244240f691530e1606fc29e82b99f4a070a0ffc1ff0775082612b85630ede16dc10483810b3d0a9615c82a4858b0b1474c42f7857a05e415d42df8082221a169ce511cae0b2c72442b98572364c1678e6885730b441698d82854b394472b82d51b010946005821305ea3fb48ee827b04ee08d4386823706123f540dd9013037a0a3439585ff0afa094417b83b90a120dcc0b7c5c51316401435e884f0e4605bc1fc889884a31a1c15282df04a1047e08f82b886a34a042fc400b842615f425480430f724494005813720aa06dc33c8414852f40c4275400b8426010c005918b0275002e109857d0f7211c4254912510a2010c2f2876d027604641a881b70c061e5c2e485d71f4e3fb48ee8839046a0ee4005837f0385002e27f860100160a5c3138efc89ff171434a884f115d0d4610984a9224a0bde17b872b06a2070a1b1c36309fd25161c086170821213e21a843702dd20ee20881c2905f1ecc20ac82f0385039e20a90c101cd20be071876f1f4919ce7c18022898348142604569992e03dc68f4205840a19ca005cd171cca39a46f08e631cbe39742c485690015085633982148fe7004c379d19d0ab24682374c83b086a10dc4aa44df81c6105a0aec15d09bd0f168c583c48d1b08d4000407b80f60002109c213000208d41094231846200022b9c7f31a31133647e8a4114ee0a7c46842138d1a084c2b98393099915ce187868d042615cc1c9929e894b0a4c237c1bf1fa9079e24e84a508dd017e7da805e81cb114419286c90579017e0f3805f0a9e0392346c3a104250bae10d8c74842714f4109428f833a1a32146c28d05d60a3a275cbad09d62f92109c213129608dc29546019102213a15bc9451eb9084e395894b056e084c37286848427252c15b82130e5642b437986010f3e1302300c72b0c0216441d9818e84270adc3958343037642b44a586ef0dd2220c417830b107209dc41a9013001e004c10982b9054226344a28e170436337a15bc237129502868b280a1056d129696884a492d341cc007883492a30fb48b2494b8a7a252a326ce850c9a31da45ac9451e0237341648eac85470a8c511832b13dd1a5645a83290d291c1615387049297252c13d810a929f07ec90a494b877613062608f77087210d448e48fb8b4a2882457c8af11f50fe631383f9162a27f42af8b9e929343041db4945928a0b541668e9e928b36641658da69227366c1658dd2920f253c4a889070366244a382c9e50536274a0b7c8b71296251c0b789148d7b23dc4a48907128a2534489894f0d7a1c8430887048e270a9c14d8afc8aab04143898a94838315540e0843516cd259605f80c700451a7e01d80f10eda046418f40b18cf21f2c34f80b08f87176433744139af636946d48c7319b235aa073c4130822039c6614699930e019451d41e79f6a017c34c8e710519070e3e181e70385))) (q (q (ReplayFast.packedGroup 6 0x16a1d0c74d07230c1425340cd89560a3202dd18700b63fa4066835d846a344a066c05b238a45248c3819f0dee06740cd86051fd23e6401d87dd019a215c1ae822b13ae1e5c24e81c7061212fc25a8cc7076e0e421aecd13230d0b1e7258e69058e394202dc05b230d0b4e48183e11df5016e169835d0922126c02d81ed20be00ec1e882750ba20e821aec6e500760b4c29e91870336067405f8d1321520a3c3638839076e0d7218ac31505022b5c56a8acb13ba2b642af898287a30c2468980a323860f0e18484b7119d0e8613a827b05a6016c0f6803b230e066c0ce80bf1a2642a41478f8f0ad220e432c87070e160e142b185e309be0f4218fc4f30be60a7c48342d380b6192c0f68275007604fc85f913f033e344c0638f8f20aa0b4c17a8839046a0c2438487070cda484c1dd88e1074211cc1e142f3a4d62f32169c2df063d016e02d883f230d016e02d918704ea00ec05f8f8f0c561c2438382f3221e11da02dc2750e7a153c29e91870336067402d8fb503850b0e16982c305a23ab227ec2b11939030e27e82f3018621ca16fc1bb038a05d416f452f81ba130a294cd8b09023a1a292c5d510bd147e0be901286a740e41a942bd83b604e415e80bf034d006e397830b0035089643d8225044632ea277c48511c5139e117886489bb061c06a405580aa0eac03f44d98bfe40ca25dc23710690fbe2b783ef074617da23ac06b0c4e2a721d3c23507190dc638b8e9d1b450dae071906a86bb07041b884c084a71c243f442418d82096a0f9c6ed0dce09cc1d340c7818e41620dac82f0b0629320bfca7f155a0a7c46d41418dee1bd441785830cd104de07880188257154c2a784752339045e0a382f902fd035629e89d913aa10d44ed4035a11212ba00cc001006a00643a88eb9246500660ef83430e5e1c2401a801910fa045c08d80dd06220bcc933821080f301e40da80d514a604ac06f881c8257077c26140d5806a077c06a887d02820dac43f40d5895e037c01a8751023a071406c84bb07a2036c4ff80dd038e077c07f83430e121cbc18882f320e607ca03cc4bb224a077c03c854514e101e600084bb006a077c17a868f0622035409b9055217e45b40a0881b0dfe19b43b187d710fa292403c80dd145a094c1208a3a81ab29bc390868f12da04ac0ef813b10fe1db44e88119023a035406e80df06ba073451d852514d60cec0a4917721ba21740b68fb314d9130e0008108897b12f4392927e897b29bc3908a70829707540a58160897700d40ef80eb0a7a12ec257819f027e21b409d887f0eda125c08b80dd01fe0d0c384870b05e6430483983b7119512ee0ef899886d700040ef8137133106d61b58393006a077c00084bb0bce0d0c0c78709198e0c4409b80a310fe1db431581b505e512ee000839303be179c0c784c30a9e3f1c66644af8002042a1b5c393006a0dac00083930bce063c1d040f1a24219b40784035807600d40854137826e04e40ef87510206172405d878885db0bb431a856288db000411d83ae88cf077c03d907888cb0bd498044558a0a117440f853b0e1e49c212cc27704b110c65af8917085a2d521e6ca9d11b2110454d439d88aa16a21c6d12101e10e16384877281e303c408541e183c214a2086c50f0ded03c60788839021903c68a4810d01e20e1442982f0870b0e740cf86f7017607642fa803b22460424257852f0ea20af408e909107a213640fc854f071a331c44d863b10a23ccc7b38b931e9503c6086803b017a031442d80f1027e1db408e8465077208ac0f682750a7a1a7c0ef90ad068618b48d3870905e212f482f83cd09b2138c3758385086222ba232d12310b614f40ef852f03810e46435889b1d150ade15b8391152d11862308f47150d11866d38d3903123bea086c237021910c679f83dd1eb5104e50183b5887628021c8ca9d086a2a6a15dc96704250ade15d82b6870f15f410943258b2a3c5a15dc42f08622afa15bcaab055b10ec556412980d604a2098c467176617b45d7412995162a7c54d8975242a2a72086c10b2292042c01e822b021a077c88b83090a7a42b41a187070e161bf40988f9903f2153c2a885530e020e1c228885b22460424445852f0ea204a4232846107ae1ce41da8cc7253a01ac4b185008263077c1a187070e1242b429e803d042e03140f6827510b6448c084852f02620ab41b6875101b6216c1dc84bd07220f342ac84dd0f660aec27182b6855b42b40ef83430e0e216c19283bb0742240a098c47101d60ab41b68393070a399c6f08c911cca360c7bf865510c204c43db42ad8a3e48b47bf84130ec20ab401884bb0f0d0f3606d80df0fc61d5a1c2c0eb09cd0436085803d045603ac0ef9117215a0d0c38586fd10b6448c297810d1f3207e42a8870105e20e8443b410d90b6077c1a18707215a14f407580c504ea1c3428e83cd064a24ec457810d1b1a3a3c748861f0ed5043685680c501d614f428e83cd127622bc086876b086a1a52086c6e1070a043423686210102244a1e6c51d09de1f941e686871dca376434148778c7622ea435c06b198e226c9398a7c90c315b42b38e9490ab04448a148518c76226c7ab484f84563fa23b5cbb7083a2f322bdccd50af51cfe3b5873e861b14641868134905f153c43b410d821a374240bd29314351d863b08ee289cf38bc77f8cb71bf2) (ReplayFast.packedGroup 6 0x42b44d591211352269420c8a8088ff42b489081df08fe2ecc29e8bab09620bd419f447fa15a0db423f8bb1250615fc5d49229174911fe1b6853d0e420734856847f175a04b4328857f060a45dc5d18b9f21a60a0c58c447fa15a077c941855f163e0c2419f447792ee2abc941857f155648a4554444da2420c4a1b6c36d0896014c1c790ad14ce344c00c86008897448422590550cda0e9c689444ba24225744fd8a05215a281c327813f0cda3c4a203c053018a0e3e46e89ce86db42b42f38312862b269c4c2829d12d50c4e0c1813f00a2134c9324051830604b402889a28567004c15988ce85bf25045e98441179d0b4e10b84a7054e208a163c21700020876834821d044e086c709421d99b641a410e8c82858709c47e64023804609340fc412b845604ac0fb42b98ade0f8c7eb8742800f1f3c7cb80068483158c12d86c90fcd071e23f8dcc838b08bc81641ab8aee16441d485c2834711b4085418d8c4e11da045c06b011505ce1e6924f11cd036e1828f0881b3250c49f85eb124d016608d803d0ea2071c0df81c500b244dc3ba80c3861e3f547f54059807a12ec07f838d1fd207dc7f680c50a9e15443ab83bb071a06fc278875101b6037c06c8059198e179c7e990ad0a7a030c18887070f16146c33982d2823700f43a8811b01fe03640df8f8b02e60e3491981f70a9e13c4061c5e71fa60c4438480c282e73e2c06f81bf20ae451c29b87bf05e20702082c2c3058d02160429166819306fc12e80c9109e0cfa064c25d007a342407f8fe91fca15e41d3823c817b0974410408f8b0a3dba02dc593071d00c60c680310cbe1c32018c18d0c6618c431786350aba14b40478fed0b0a47348ee80451f3200c4386849b0cba016c0828275017a3a2c06480c306ee44948d3874903550416386849b0b0a4734022810510e61dd4241405b818a05cc0d1403180b6063431986310c6a14b48ee8f9904fa00c426a84d6806316148e68fed061e14b4189805b006206a4892844d080d016e0c686330c6218d42ae852d011e3fb48ee80451f3209d402d80c90c960c2429e8e8b01e6090490980bf0e8e0f5415c42418f8e06ae26b8eff09c6386472183151d5d06367f68585031a06ac2968fde83571c1c7e9870d0e2247740c5870f0b0a06ac334859f008a0db41c08a2b038506ae7f68585031b0c3c335408f831a023c02281ab116616643b141ab831a3fb42c2864b035612543368337109506ae0c6853b1b963bfc16a8f62831b023c0c681ab101244ac850853d09c63d6a0d5c04520aa1bdc24d91e305be40620c6c647011e00c40d58fed0482112c3e0912b089900c60188dab19ea06346e8444d8352356c30284851eb5112e2268031089511366c88cf501ea1722225c1a91dfe0b546b28e971ece112c07a844d2256121629e84e488970c241648ead06b23d5a120c585239a31ec2c291cd197a090416a8ce4848316148e68cbd1fda0c3c77a82408357191c7f683a7011e16148e6870d091e126c4398105008a192c0d58ef51361101e2718ce08627126c336424583123382047d1dd1f32062c13a84070d3e023c0c58f5e811f062c7cc91dd080e09d47f68045011e0c24065918b01260392047cf9923ba16148e68275237a0c4c7f6821704ba0e9c1bb870d091e3a2c2258245090a337470a8e3f1e863d4401480490b12023a242cc7b1afe35d49248dbe8897200433e81bb1015091665e8e351bfe3bcc12284c4880f01142c28275018e112c0ba910f018a426438787070e2218f41b685630a92167c1c081c2831708dc7f68f251ff6062c41c8cbd0fea08dc0c58ffb197a17dc25d8013080e09061648ca4831718ac0c582410bee3d8c1668eaa84831a9c11b88390af23fb40a284bb0022176c13e85030cca49047ef84a5109609020c5c2370976004c0c58f63080f17d420386471099062e31d862b046e3fec2fb8fed0af215c42428e8b01ea38542c38049031645f231dc2370bb6356a315c4bb001e21bc2fb8eab05923bfa302c0f51d1517de41c8dca8a0715e411b86a7208a140c22d81f28beb213437686e70d09062e1c985c30b2220a20c3c22b1f2100c6018818b030e357a018cd3d03123c12016c02d005200c463045f383b6068212fc93304be12047ae45d1925a265446145c999ea36ac6e68dd10dee06a436b92c486970d2c3f845bb9b06099c6bc41138092088401583a50f6e17bc08941ff83fe15e41dd421f843e359a2d7c00118dd16a611680008b33125c85f43dd87ba3d0229dc497027d13c629790528087010c8bf42db8ade0b6a259c55909650d1e27883468a4f0744322434d869a149a147c03b051d0c760ec85ae8247048c18e45238e3e148a29ac2170e0912ce2a9883682e705cc08243cf828e03ec95d434783aa0d1a04dc3d501360f3a042c76b086a021220ec817086a107450542bb8b7616620f0c6070c12432c29d81e1064d09e613c807b057509e6085877904f1105625984151a5e061c6d040b7816e16a42de85950a6916a655385958ad242b42ff40a7814e1cca2b4c49105771f8415d83ae8a030c2418785008a7715f429284e78ede11e21c5d25b071512fe4cd88970882267225ac61708f2251424844a7923e2b7c14d8a52892314f426044778216247a239c57909cd015601c805487c30fac6de415d8022025c0ae43d184de)) (q (ReplayFast.packedGroup 6 0x27ea081c3fd00a501d62f3807503be072c090846d0af208c47f6845b0bb6170408190ad0f96204c57142318396048411b83ae839701d42f38af515e616942d18a3915b601ec8d383af01e20e9c39585830f850486856812100ea16ac2f38af5060a19b457b83a70629048603a85ab0bce2bd41828af314723fb416387b5215a19b457b86511db23a5410981ca80eb077c2a28074823f1c7488c40758ef201d484990ad0cda03740ef800100de1f6408f8fdb0d7e04840f6874b070a0d0a03ad0ad01ba077c03a8103075e03c47f4407581ba000403a8fdb223e08c41d743158ca23b62170c3291231091663d824518d103be077845d22c501e606283af000201e412a41c78902071a15bc09904b508968608cc30f61087e657821b1be10816102821f18dd0816111821918d9060616482cb1b99022606f84c280a701ac044818100a608145468aad12ee08940a3830f20aa2abc06a86770e4207342af8b31155628ac552422580d606044bb8225155a0814044831501aa3e3c39882b705c22aaa18ac225030201ac558847706250896029830f0111005600a84ce840b014c184808880a7014c04491210409014e035818112ee02e40448053155e081455686fd03f6080c5468225248e1dc454b41818112014c3ec9093030242b4890873b06ba0f3c18a8bb1168a2ecc58f87210abe0ac45d692690ee212b43c685011022168c9304315a24242b41e783130e760d4c5848b4325060c5459f4353a2420d4c58e92550a7a28721a9d283036615fc1a98b18879f279c50289eb0366281a1aec1810112060c1ae844a86a748a458b4315836627ac189857f24522cf20c0c0530112424c3ec864b0a7a0c544d2899303021cec82a895d065205ac3f785ab06a60e3e2ff856886a744241158352862b014c84980890c960c541c787d9125a2d0458d8baf0332280a1c7c08900a61f6482a8b4116362ebc0d98bb0862b14f4044864b00a6424c3ec838f17562c6459f8315036641545d6438f811214f432580530fb20b821a9c4a50ea64b52170c72500a60b842e284410c4e43cc48081fb0a710896029806b01722ab44bb8a8d15562abc4a786fc840b344c256808900a61f64102909322120d04397873b062a089404480530fb212b4102909306821cbc884873b062a3ffc17085c521e607ec90a85ce862b2c644958a011756066459f42259202110458d4205895a07f603582aa83df10fc212892482ff08143f640898002014c3bc808903fa07bc0bf868f054208940e190f30af240b20fec35303de02240bf8053075e442468990930542070c260831503fa4bec19689fd14060db645687f712b90d4e04483af126d0ce61d785fe83df12b4044c00100a61de40bf868f062207bc17a8053126e424c18a8339125a1744390808903fa194419586bb0e421a5c31286dc8113014c29e872b20aa24ac1a188ad23e606ec1a98929124e1b0c91e85090112200c7ef433983de014c49b9093062a05fc347831100020bd415389a700ca074c19c8bb120aa280c096832918e6461c4404339934e05fc34786d10e36194419586bb06722e840ab836d14ce078c501857f062625845d2436d8da2269c5d485cf0efa43f47c78ff3108e2e5a18acb41054e243a0fec3cf126107be29e8053000207bc3bc88c283df29642208a5a82ff100c18a838f02fe014c49b836d212614340f782a714062d0498681fc88070e3c0bf893114be0f3e1538bb0871f179c18a417fa15a0c540bf8053126e4424353838f0c32136496a438fa2121aa4252879f08e505fe0bf831594ba0c5449782a7175d0c5602980010ef105fe0bf85e7126e0c5452f836d9186014c52d850d212625ac4e78a4708822964256830b224a290c2709254862b24dc029850d212607bc1538bb1134e280c5a081d303fb07f427084f9224a2ea20fec9a7025a4b0c26381fd163507be4988899115a243c986812d03de4b0c263890103fb0abc0c941ef89c213e4892892a82ff05fc02981ef0e4e42b482a8001126e41f429e91090e8a0bd444981fd118625ac4e78a4714b2100c52185210dc507f60fe82a714062d044d38b1b00ca0ca427e41fd921e22b4480832905621a4a0bfc17f03df2ebc52e82a7215a24ba0bfc0530c2a18640f7405380a607f449689f914b605fc5d8853d17520c54501850d1a262ebc17a83090ca2269c58d8677079d0c562b2864b175d05fe0fe8053125a27e452d817f0a7a442482a864b17521a244d3830914062ebc0968b1b0e46066473585951682190c00241fd80a607f447882a7146e0c54575853d221241543258ae5130a0c244ef8ae90abe2b3218ac1fd00a623c41538a37062a277c533844115c90c5629e864b15ca26149418ae883fb014c14f833b0c220a7446181fd115a192c49788990a7a24ac941855f12620fb448041fd80a641542868a671a2624c4497892b061222640ea890103fa19dc0d989270a46243c494850b084505fe029806b02fd014e18a8053056f077c035853d056e202c193431586da0e3c18a835d818a0d742aa4315862a101e203807b082727c429e8412880f077c29e907913990e3e18a836d0002101c2aa838e862b106418a90ad0a7a11fc242848314b24a0c2f38a5c89070c0414e8482890b2b9494185e715d1120e85681830b9d11fe5758bb1053a297a20cc47f0a7a) (ReplayFast.packedGroup 6 0x2e446c8ed3127a175c046418d83263b447cc831d06ed00fe01f8ed1031a064e0c98d2c831b06ac6f7803f1da2187c1d783d11ca6367c11380fb1142233409684ab116d02967618097048500fe2d08063014a00fc0c683bb0a4a0f7c1e6418d80c602942d0925908ea394a01fce53014a1684031925900d602e423a83af077614f401f931b035d0296052827b1a59029607b80a50b420ce40319259031a394a0e8c03d06b906ae2c48049044207ec2d080631ca608f441680fb0c4e0aa439b8275021623320c9c3f7079906268a48ed082eb1afc43941658e5a107a0a2c22f083903be28280ee822b1dec8d191588207135c90987c681eb2ec42208bac81b31f1437480d90bd6187205bc8830f760eda005d1250e623fc43d080f50016143c35080b681eb1ff47f885ff257d002e00587a081a7169c1b189af08422282046ca610575016e0ed8174809f04fc6e6401b809e006c035805b117a14f42208a2c80b7006c29e806b009e0a9c1ed88e48037077c297853d00d61ed400d8a2d009a013e0358a2f001a01ac562853d009e2a4402d91091a262b1c06a806b157e0744391816512f9016e027800d0621013e0a2800d00d6013c56283030a7a0b1c02d91091a26000456380d5066621ea02dc06b157e0b8c4258763158e2a0406a404f80d6013c51290ef0a7a06ba027c06b248a01ac0ef85310986037c193404d886a014a00dc001028a0872008c21700220e7c1634011842e0512006c745001a006c30b8011058e085c7c8872f262a0d0a00dc21700220b1c006880d041d00567f683b68023179c006821700021cbc02980150b7216d400887150c261dbc05c861b0bfe3e3c00d86a7027a18d4415813f00b601341028fed0bb64ab200dc0110172179c00a85b9001a1dbc2ff854b0e5e3e3c30d853d00a6085c046804f15a606ac00d404f864a013a046c217002a00442dc85e8809f00047f683b2802300542da872f011a013c008408d802a014c2f3800d042e1cbc7d28411037e06ac1a284cf0bb63502008c0150b6a16e4397808d0d42091400884ba811b003400a93050b7214f402982170e5e20cc1a281bf082e06ac35791090cf60eb41e385db061a146c0f3404f8d3a07d41c2401b9072176c18c8124802b15140f185e7098100361da8015042e000439783e7106a004c006896912b618e400d818b009b087c10c82231909006e10b8969106a00442ed85b50b723fb400d804d0bba32a4350805308ae15ea026c217183a176c026810318ad013610b8969106a00942ed804d19060864027810318d5013e1c9806b0bb21a743538263108632240fa8281057232aa026c2cd05aa327200dc21712d220d40088c1d0b6a16e410d82230036034c4de86a90d4635a46f482cd1be5006e111821b042e25a441a8025183a176c7f6839300d6006c2b7808d0d4e01341308ce7009e35ba046c06b19f237b4694804e809b15bc10d806b009a08e47058d03009f03d416b404d80d613bc3d687a70eaa3fdc0c982db0bf60a9c36a91a519f5006e10d85b100a5003610b83e7106a00940098011001e1cbc0a28f8f183a176c1da85b91fda0e4c00a80010d1e0b64849801b12b61dfc12586390e2a1c4437c862906821a9c0c58641022a11c422f8463009e0f5c0c482eb001a086c703400d869a320465f8ccb1982327c63081e50b1601342b685cb021e023400641898ade0d843d18189066a229c0f28413059a335c1a58cd0882707946518ca10697172c1a543358ade0d843d6875500d6086c0c99189054e469467f41939bd60b3470541899b9a0d5c36a8da6822b085c000882b1b9a0bac08a81891c0a086c63c41898b560d5c48288b112221b4c92a41159056373410b8001054e0cd42d58b2706ae2d2c50780650312495200dc21707ce05148498835001e04540c9880700350f9e10b8fed076a00041638413084615841f344239fda00042c190b903ee424c00788070326412a209cfed00022522175c2eb1ad9101e29e81c2876b179c531438b908a2e0200ac06b002a0ed429e838b25390ed600a872f0682085c10991d5095e298a00ac3b50b8e0c2c00a43b58bce17fa00ac217137602e430387bd058e083c24684190029069e0a4926e82731b9c37687188183076485480c1035204e40d3436d884a0ed44e78a03082627f4203836c876b14f42118a03076a27c48d382008847108c45644138826280c29e8a01087a1104456443d887a1c2c36f853d040110f67f884670401109650284230bce22b2211c4230882280a142c28503f6256a211c53d140110768868066883309e4831414380824c2482a814283cf127431b81e6880714a47374375849626ca122c7190d9625ca0c4c4e1048a1b4c63581891b990dce1b98374879b014c729428784ba3f941344201883a2732076ce791d16379474482012309000e00180ec8373000c0dc40e19f6a03820b9c173079a10f421f8abe84bf0a1c3e640ff81fe016411e411b82360f420e3c93304be071c6e343cf80d60c9c23382aa870b15d4526435d8baa182c91340ef88aa1c2438380ee863b00d42ff402f805e15bc8cd422581be0c7460341a1844a165c27f417582ea069204ec09d03410d4e0298e60862b0ee486082c684632bcc29e8af100ea1104479405d80ba46c20e5c5a1058d0426064810882430494029405180a2)))) (q (q (q (ReplayFast.packedGroup 6 0x6c1ce8e8a816719a439586f0816316448d9408980b2133a038cf63006e3fec02e85a9000208d40a1864b1f9e01c4044405d800201747fd8f63046a174c044c0091d1a3d84310899080bb000411a8089037a12dc02e4089800208d419f4061a1aa09241ba4059875e42b4304807b00c20ee403d8089071a42b41c390a70832430410981b708f201ec0308058811342b40584061875e018435390ad06f101861d7807b071a42b4295400f8256003c3f9401180c2239c00882f511d50186008897d00c20c14562406188ca004600880610306021c47380d1019e046c68e4011957e018455684f700222aec4be8149025a052c155832701ba019e0ef808880c3035407180d500c22b14397806705ea20ca033c06712fa03540308ac501662ae409980111576413c55f86570e5e4b9c3ac800911ce2af418781d30d72113c5178065099102ce06a8061158a144455f8129153a02cc0a9800881670184562872f12fa0be40bb86811521019e0308ac501aa2ab427d84f51572144455f406181aa018455f850701aa2af40308abf0a262b1c398871b00222aec4be867501b620643ed81a71c110186071872312fa004455d8aad01661fac40a80da809f075482e878505c100464be853d055614f455f804f002201ec033877901de037c8d3822503420182077c53d064d019e008853d02ae0c9c2fe837f0ff649b2027c1291539004608f8ac701aa019c08b801106162b14328857f157a48a4336804e8023045c54880ef00222b12077c067023e2b1c06a81970afe2ae40778abc80230c3c0084117895a019e55f81171572035408f8ac7025a4a0c0948ac5153a19fc39783cb02ee054c3598d9f0b7a21a4033417785ea0c0435985bd145d045e06a811f158e0d1c3f5875b0fa6045c24381ad1521054e1878152823f42b408f4153861600460088a2e823f0aac51580d5025a04fc3948ff101aa046c47380cf01a233a208dd2450a6204a41e78a9c81c7415456340d1809602a455640c183ca0b12055c1cf0156047a05dcedb1de60f64771407f83b605dc229803b0349017695e800080870ee40e0403b833a067c08d90a903ba00ec071807f04760d0c385805d00860a3c05d931b0385010e26f83b300860e340e1405d80fe00ec0ce819f023642a41a1870b03ba01bc02e84df1ef101760cd819d051e4c6c02e407f81c60c240ce819f023642a40ee803b00fe0a3c05d809711160344260836b080d01fe0718309033a067c08d90a9033600ec0a988310d8e0d0c060807f1116034438484b90761054e0ce819f023642a401d83b9095201bc0ee8f7881c7046c0a9803b033a067c854875101c6101a0a9c19d03360724286831105ca0ba40a985f907a1046e01d819d023627120aac27109b901860aa806083cb002c1b8418d8d9a06320f1c01d056507162bc81c480c7124c03140a1814217820aec01702b907462ba81f2805700ac1f740af809623a405788b882eb05d429e8a7082eb1f5453a415181be01ec1bf906b20ce0ecc9108872826f01ec06f906702a205540ba40ed81da26ac4d3813712ee17b430480530662399a09bc0ed135604dc1b6853d134a07441d785e705ea2a044d4413783a203b40628d13028601ec2aa813704a90426084810a83c31cc4037905081db42b40e840e78a7a0784000822d042e0ebc02a80e700a6171c55985c500120bfc07641e1875e014c2e381e118b214f42e241e180a61efc1b781d18a7a2aca0d7c46106d9062602983c103520db2073c0e701d6124402980e701d617fc3d0905506da033c29e88630555039e0d781d101ce09ec25740e783a206bc2be85ff118613040c48369145629e40db80e7058d07467aa81af9f3215f4029838f211a259c13c807b20b20c7442d8595018a14f43e58603036e0db484c85e5052e146c0d5c8af1cc5047e2f5811e834701bc004419380f6050a0c6c24f0641016629e810b058e295c11e805900ed062621881ef171a109c4964145874a00ac2b787771f2e1eac3fc835f0bde102a094c42f055903768908ac481730c141848008809f1d04027406d80da07f2056c06b11d2224447388e50abe2352036c06d0726050a036c01b015a051405c86fd03f603740368077025102b605684ac828b448400d4143875e01be037814300b218b20a1c06f021502b60568fe9238e0e9a056d1db021501be000806f1ddd029629e899a811b43042cb841680fb3bf477f8efb1cc218842a64063823a18cc0a1404b815602b406a403f860a002201cc66d04d5002e16882cf1b9900261cd80390a7a0aac0058cad00f600fc76780390012394c23a804b22a23af201cc3af0071012e01f8fdc807312b490284c103860ce401c83fb079900e6200800b195a0eac7608039007e0ce47688ecf009601cc000404b801632b403e8217230a1fe41168fa106f637ba01fc00b1ff632b2005c0630312394c0298063007a002c75e83e30149002e01f8ecf06ee0ea40318e5300d600240258ed104f6074400581e1017220ea025c03f1d9e0ddc1d48ec11fda08bc6f7858b0096394c03180fb042e18941f282a91c56022e13f887880c70e6c696803f1d9e064c768818d1d7a0fc41d1806304ee0c747298e2b08e61cdc0454063831a3af41d18d2d07e203dc0c98ed1007e3b3c0318067028a085c6f7907b0a7e394c0d185710e6e) (ReplayFast.packedGroup 6 0x5cc3df81a90402011c204807d00de077c056407d898201541dc40478b02011c24a80eb02e61ac48f686fb0f7e06a4100810709820d9c27f809f00ba04dc03e816d05923a9a0b9c4950d7a00c207ec1a9011219e407e8415036e139c100416d99e60fdc6e5416b832613040c992070959059e82a850d0cd9010e0c980428217064c085415987fa0d4a0a1c03d0975045e85e81b4801f08ac007401f803e15aa07ec53d022e1302052c089095901660449108809f01643d040038286000a015c5cd0055000e001804f0a7a2092027c003001a03f418880fd009e0a9c05240fd809e0a9c001801b05a6424c48684ad2212344c48e8923115603f411f8625030903f62568fb51ef1013e0018a5305a6013c7da8a6281f344247ea808904fa06fc148803d23d63ea2027c06b0022000c52982d321262ce4006818f058e2dfc48f823f04921a2c0b680f91702415429e89f502b22de44ce8311009e0b9c22392e281f301ac008800314a60b4c8498b39065601ac008800314a60b4c8498b39047e247c0b3879d01f203f20b3c31b02d503f63b3806b0022000c52982d321262ce448f80fd02ce05ae4fa8a670981059e0b5911b032a059c5bc416d895a44246898b79170227d4196816b06361e7407c8848814b01ac46c8003061623041699093121a029419583291246415445540a58006063c00188c100021ee2030c1eb03da080c030400382e6000c29e8176800714f4001816d014a05cc48e8b0f16f62cdc0cd8196800705b40528173255e20f448e8b0f02ee27cc0a382f900062cda0b6c1730fb20c24256816c82ef01ac0b6909315350296052817382e62562001c12d0652000a0b9c06b02ee14f40b9417782ee2014123818303324abc2868355123a266c1df8b0f166e27cc34a814705f2000a0ccc18302ee091c402819b033202920cdd05514ce0a620ccc53d123a2c3c59b8b7b032f06644f941838a6212fc0bb8fb5047e43cc0fd8247100a060c0cb88ff121a051c17c92150562248416e850d06aa1e3c45589230f320c6a0cbc177100a091c87981fb0882060e48f8b111672051c17c82b105ba1e4c3ae839916fe14341aa838b13e905de0bb853d02d905de29884c082db2de448e829f15b905966c88c6f201a36120b0c2270af5057e28c84470a39055e075838c82a73a8c6c541518cd612cc271414981da04b41b641378d6a19aa095c3dd1e5d04a62f58e8a81930f747af407ba4fa01e202ec6cb1395001e3108567000e1fe4222840a80ab3e641bb80db00f644f42c291cd01ce0154013853d221201742e286510dd101563868585239a126c29e90611a260ebc325833f068201540df870b082e032208fc11f07ee0fd476a411f9a620fcc697411b9a2611c409f80090236002c4c7929908f9046e23885b3038e12b42389109069d03a62e3872f1fa60c2c08f80e9023604a41ac884109460082094c11f01d222d208fc8390b8d046e3258fec81e344248f640eb81d61a9c2ba8871046e20e489b8311002608cc2e0860f08b6140c82288550f92163c22391ee81d71a9c2ba85bf0d6203ac2c8855908de28d2075c0eb00de3de2075c6a7089215d42df858d0d62074489240d7912a264422083a0819324e42148165025a2a22062c429020203bc0b24051a0aa1462010c53d0a1a16ac07580510192031409f85ab0032283409680211b3e2b2417c8a65164a1f6411882f30c220a1409f8a0d0b5604b40108d9f1592299417c8b250fb208c406b833b0d022f1c0a487810f061d6c0dc816b02da2d245e581e301e216f42b0846b2256442428e40f1978e05240af8b6c8193143409f80510a7a16ac00c80f1141a04b40108d9f15922994064843f16d90086096830f00422992084c4e10c8d03c602880c588820062028c50d018a250c09f889d00a2369a062c0c50d8a1434458872f027e22746d3832f11be0d5484988c7046200345648067061624142cd92fe818b143448888b1027e22748934075825a284a028c3331161008600680650b5d006629e879500ea09fc08d8021003203c4008401980f603148568d1304aa014400c40f18042076408d807b021100860788087023600240108bc9023e0212010c9b5141e073403a814902522f4c890830b00f20204593816122020082094c9b50292283c01a8bcd09ee02040a5411f826e054208dc1a301e326d4564830500f244845e940c98b7a0c3c1c4408981e2022406481178bfe3e62078c53d00de130201cc6d1007103be19992b681d7149c1fc86b6819301640374067827e22746cf4051871a3ae433680df0d4a17649844035819203bc5ab8067006a249c03d90ad01e100d607680eb03a600d453387c4806b032403380ed06122c4c1878b99006a03bc5ab80db06da0144189853d0e562e54306872303e1032603391091a2612b41b68b95172e11342208926806b00d429e87c4806b2a940778b5700ce00d40648076806b03bc01a8b5681df03bc1c9811703c2249a08bc43f172d03be5cb843b172902b603d8e9a80cf14f43e28067010902360c78c9880af083402b808c80db01ac00d806d023603541849277088202b2071c5830e79037614f84ec81b701642ff405b83b6016c01d901081a3006c6378c8f059a42e464d40798a7a0a8438190ad14ee25bc03c89d30bce4a0c0ba4079875e42b4037805900f2)) (q (ReplayFast.packedGroup 6 0x14c39a85ac80f30cfc0de86ad00b307ec00440078a7a000c325805901e6001c01a82050942000c03b931b03da00f41028fc1019613fc45a812712c901c61ac88b4800f016400181ed006a00f41028fc10a7a192c03884bb23ba0c2403c80bf0a163e3c383800710020f54111855d05ee22d2003c00300e214f4325827504f600f48ee84bb00a6085c064800703c619440da407981e6032c98d807680e314f401a8489007a344c1a081c70a361c1c08a4059800609d404240039fda01e413a805901c609ec2ed80710776000a03cc05904ea006c7da800d0a7a086a02cc0e304f6081402c82a50bb6003c163815300f101660718205131900d602c8167006a01642c18275007a09ec06581630126023c022866f0c6618c47ef853d072d023e29e851d030a04d403b403580b2023c02290550a7a160c01e866f105e18cc0568519006902b682a815d0195023e02c803d226e192c3364035806a08140564035806a14f413d80d91d1500d601a803d20aa058a01ac08f04f600d2056c70d0805016613d80591d16031c82a80f9015a036207cca67018f09ec02c80ad007a023c0b1803592c600d2056c70d040a01648244085851a08ac275405980b207b429e80851a26031c17881f0810b14f402c864b04ea081404280f31f523ed406240858a7a00f41028085043e0312042c53d04f61bdc129815e80b3016413a827b040a006c7da800d0a7a0a3427580f914ae04040568203038a003c01c80711d5a0b24112405984ea016400d8fb50a7a021202cc275007a09ec10280190c4e189432585ab0a7a01640428fb508d208c425d829f1a2607246cf41539d16187c7bf880f02a50616325866d0e5605020bac273022e0114984407d82ea01f476a402b9bb600ac6fa40079c2e3d8c0038e40827b04f477a418399e60f846e5417589c201f414583e91d8d05360a686fa82c7025c06541359f6a006a074c1eb02fd034e01e80ca808b008402b8a7b01d21aaa010c66100420d540fb4021807a0104022802120aa015c09a81ae80430084069813320aa198c09f8d8b06aa0032069c65b0cc2058c3b780d282c71b9c41341578d32065a01cc471007102ce02b80b280ff078c03f414580760782018c089006104c60448f24823f015c7ef411380ae4b52084c089031503ce079801a81eb097c108401d803a0902057c221028902a612e813080ff03d403f40a58ade044a02fc25705d90166182820c80af0294026404f815e0db455780a9030501360f88059009d000e00d800d0006063c02f839480370034026805b053a14f414d81850036000411282c703a2015c17a831105c6042408f8a8106520774425819e8213015c00d805b058e003418882e300020894026829b053a41543b181e7013b0cac0cf405b8a7a076200dc53d001a074400d805701d6168404482f5009a0c4402d807903ca12f40f781f5053e068c258812d02ae1e440029307034d016e0068057062214f40e8801b01d6168404482f5009a0a7414d8185023e06b40ef8723096204b40ee8791000a4c1c0c9401b80ae0224006801b08b6076c0a18839013a09f202bc04d00ae0a6c14f807880af003408481750a7a344c02d80568213013414e800d03a206b4183800880b707940d1928303dd015e8848156809b05b429e804d0e26065a026c00d03a205b402682a71312019402d8ad10856234c57780570395016e000804d02da0a9c4c48065196e00340e883070e46016c0ee9055221214d4044812d0652058c0848ad680b70004026816d054e26240328cb7001a074418381d725061944195853515ae344c7c7805b1f021384171853303961d92026c04d01bd05b629e8a3b034a110403c407b82da1b4409f866d04da0652010c6630041003607485c70112003403d413d827a223a112ccb7044e3bf2111c3810cb1087e98d80ca82fb05f4191421d876e07c2067d055019d010e021887480db010c03640c58086031206bc04301ad019e02180668043010c010421b8086231210cc043063d084e0218a4e815f010c05741038086040a08ac0430229036602180d8841f010c20340d38086034a106c04305bd081602183d08407010c14a420180860aaa0fec04304a107ee02182fc83eb010c1a841f380860f120f8c043098107be02187d083cf010c26641e580861ffa0f1c0430dd10786021918683bf010c1fc4101808604020eec04311f9076602182a083a3010c1de41cf808609ba0e4c0431139071e02187c68387010c8ac41c180864b720dcc043112906de021918a836b010c2e240cb8086032a067c043019d06b602188a0834f010c46441a5808622fa0d1c0431149068602188e4833f010c48a419d8086235a0cdc04311d9066602188f0832f010c47b4195808625020c9c043128d0616021894c8307010c4974177808623d20b9c043113d05b602188a282af010c46841378086255a08fc043116d042e0218952820f010c48440ff8086255206fc04311f1021e02188da80ff010c49840778086070a037c50b00fd010e06f83af032601bc0ab810b010e010c0e08779061201dc8ad80fe80df0ebc0858143075e01bc0c98779062a041a06fc0df032618b2083c087032618b406f8a5681fb3bf41148cb6815b1cfc202409f8af2170203ec28b07fe2162023c53d0cda12542c087bf01fa047c230849501d6) (ReplayFast.packedGroup 6 0x22e044853d15c2065c2168aec811314f4042c0df15fa020e21b807281030004046407f81be01944c4407983ae075402740738a7a2b94573806d8882066202bcffb0b7a16e475885bd0b72015c39e800d06de2a84076406b90e20ddc1d484ad06820cfc38581bf082e01da034cacf15fa064456e402f804200ba02ac439009d01462ef8459016d013e0d6853d02e610d40764049804608f201ec6670cbe1d2a01cc64b001900de3618509023d00c623880388047008c0b5402d800609f2011c02308b20024018802d0d1e008c22c80372272477c03981b1095a44247f5863102fa1a3c0dc899108821a3c182874c806300b4347802308b2442477a402d8046116401685830b8e03c2016c023006e44dc116802308b212b40d885c7132206e422083911385008e011910d00ae008402e8010804700b401185a900021a340b485d31a26046c19f834104620a9400c81bd0e120a7c95e8050805b008c34685b2804700dc011868d005a344c3b6402d804616a43468ffb004e0414016868d08f5008e011868d018100b60a7816900b1008e0168055006e020c000807303da008c94d402d8006015c13e402180420814027402180422854016804f0062050c0044031806200840358e8b07a605ac027835b25ed00c6027806b00f223bc0188d851cee0b5472c403180d200c4115825d23b63f942bc8551042e01ac8a48e8b00f201b401e8c6f1b1e359c2dd8049015e022c901406d80d6097464d8e951bce39a402480af2406099c13f91d71c4d00f61c984ef0f4a3e6c3d1834900d200c4115825d1fca15e410b806b22923a2c0e782d51dfa37847118589121619248af403184ba452401e802d0ebe344c88a402d805a013c0358e8b05ea01b403c8bd7004e00c203cc04f04ba471a036c0bd009f01ac68e804f1cc23a2c13282591c49013e0358a28805b2854010c0570042415412e802d005202040358e8b0bde0522016c05704ba471c85c8f9900d609a4884822b06e64154010825d22f63e648e3806b1d164424075806d217208ac21983490ade00b4027835f0f4601e47258cb71a2e378477e81e9021e029402480a680f301ac16482711a2901b6035825d0ae605543d4404fa212160c12e81f900264aa418490b88043415412e8021027e4714014402180ae097403c806b238e33a47cc8d85004201b46cf90551d160ff40768305009d01e6036806b054901b612e806d00f201ac4c08da680f3022412e806d1b4e01ac74582710b76246c674406da0aa010c014813e80d3000c7f440398102373401c8bd517d5019e06e81c880bb49f422140518372019a025c05d20aa012c8aa81f30a7a0eec0f8404b80421bbc37686e70a7a012c2848069217a13442c181750cde18d40284069879201da028c40d1496430c134820080971674377802100a242f428a8069009609f2034c0510aa2167429e82010dde0a1a028c53d00d2199c02840698a7a1b9c37680510cbe177c3dd809a80c71674070404b812e012a02ec0eb2211012e069827c80870514025905700860c3c358404380c6010c09f8499008221b42c1805d0276028c2f8804b238a415c044830f1fd61bec31883d5224a05e4092812102a206aa025d1c520ae160c02080430112012c24c865f00d21d2c05191c30276046480c806d0cd2047a036c55704b609f2034c04b0cbe415c0df80c2809704fc021c043093244948e280430932012c03b81f107060af2025c0430d1a126c075821c8087415433686a51f1d001e00383f71a3a000c7cc403580ae3a2c54c80e68063097406780a8805f14f4100402b80d60802014d055008a015c086910900da015c37b804320aa00a4002802b01aa3984194819d00962a4a015ce8b04e23e640ac8e588053349468b82d5059633a48e18d14804b0a944df8e8d02124c3c12e84bb004a2634007814301123fec0148d8518de33a46b3802f07fa01243d187ad0f4e3e843a787551fee369c61082c30daa150c2a385cb1b1200ac0b28069016a07341e0862300620d5c23884cb0c9900c67fd8c6f046e0bd42d0868f0f22027c1be85910f5d00ae07b8ce8805300a47fd82a50af20e4c11b80b10b8500a61c9816b25ed001e02b8e8a8007000c01e8029226e09d482a81c30a3e001c0db82050e7a154c15f898c805314f413d803d006a000c0f6905502c6032c04880771f4a44d43b74007800641540db802b003600f413a8163006a09ec01480068057000c01a8275007a24d43a98fa8800f01140f6800702de44d40bf400781e6001c32f80b28053000c01e905502c600d425a8a2b00ed001e33485e30ac5000e0188007000600d42388275007a09ec102825d00a601e46d380bb012e090c25d822b046a3bf47bf8cb7245a01fc015802901f6159c3db407f8262106c6ff40798062000c13a803d00f202fc29e80cd0c96090c7c7830900fe1c1c887821900a610dc21a809c80f300c400182750c960214079803d0a7a032c102931b018900c601e80790062058a03cc27b1d16001c00181ed04ea00f47398031036e032c0498e61115e14f40f880e508a2426403b82b5041100c60038003006a44140f882f11a25001e003853d04f63a2c73080310db201fa018c007006245547434031800e08144c54007800609d4042800303da001c01a848f0c963bd437d8079006245547f586310206))) (q (q (ReplayFast.packedGroup 6 0x36c0038003007601040ed801720aa14340168005061242fc3b190050029005e003800303b6036c2868041005a0014178800301b6001c01d81db0a1a010401680050956299c24b82bd1f0a127c03b400580b60c447f68eb1058e0b942a7903f013203d2001c0230006192c0038003000a415c0134005812a1cbc021830f0d56016c43682c1058d000e002801700320eec00380a32386000c02080350786016200cc005002e0eec024807f000e3fd408e8119027e07b400184ad01b6125c07384db00c6007c03e4017800e3fb40fe4005800e036c021806d027e028c00b872b007a001402886f0802f01b417880db005a14f4036822b03da000c00380410276470c09f8309092e13540bd84e300ee02244a2840f003a063400ac05d009d001e011800700d2001c88480db002a07b40f58019005a171c19f83410d621bec77a8feb037606f4383870b0d5a0c8c3ba809b042a005c0394019805e0064005815a8033001c0044015800e442400a85c7067e0d0435886fb037a1c2409e82ef10ce44da00ac00700b6002400580fc800f001c00a905514ce000c2f985170351005600380db0066005400d830f010a0064336872b022d006600d830f010a0c2400c872b000a224c45a401980360c3c00c8067053e00c200ac007002a0c2418781ed006e011436d403781b6011c01b40158066016c00082c70a820052019c00701b600cc016853d0072014c11581ed00d61cac7ea814100aa06ec0898097009618cc1cb406b81b6001c019802d00a608ac044853d0189014e01c802300c2016c18882c7044a0b8c03c80530e56045c0c08a211d5a089c16a8c7080a719b415188fb003100c66e681c100f604da00cc031003100ce03080db00660c24029804722961b6a029c033000e0c3c33680379d1a260403a8da68067008c7f68033006e0eda019c0db000e00cc395805b062200b40a082c705c60b9c03c8139131900ce003866d1d1a1bfc163800f1319001e06d8003000e3e3c82a88b303b617cc383870b005a00cc02980910aba053409188b480a7036c003802d00de167400181db02e23e3c385895f0a1a008c04d80830102016c7f686f30db6014c0b0812a808f1cac00281131126263201ec22b0079001e0038023077500de187830b00b6061c16340078006011c06d802d006e1674003848b00a500f67ea81bf007a044c02a40479fda0c3c00182f5000e014c0238fed061e024c06d80230006001c042853d005a0c248ee836706ca01ac03884a10a361b3c3ef8fab077213fc1c0808e80d7014c4a881830ed20b540354093a3ba02241074051812600b2003c00700a2262a034c04900d101d64db86511372194c03a4051892a062200fc051003d018e031801e80b309fc02c403d807a007a033c27f00cd02760b4801e803709fc00d409b81d2007a04bc6f9003d024e13f909a812309fc15b401d84fe0072047c27f0141022e34d801e811343cc00f408584fe03ca041c20b003d0206149801e80ff081c00f40798512007a039c27f04b501ae7768eff07d634e2022c337008a19c2012c0eb00d620e4012406d80463fb40ff4069858e016a030d093003d0156252801e80a34424030909301ad013e085810701fe06cc0cf402f81da14f40278055086e270200fc53d00e605b4325801f011201fa00fc04d00e605b457e806d003e08c40178079010601fc0028721130e190c82a89e3025e02e4567402f8102007c118819700e605b4042864b130e0c2403f81d302662224567401f805e01b457e807302da261c325807f010a0c2456780511faa2c0432880690ec601bc57282af15f617ac93486b909d2007a034c07302da01447ea8b01010a0c24567864b00fe261c14189e280a301cc0b6806d0c9601fc4c38197010a0c24034804d005a093c19e808b0c8e0014362849500a1022e0ed89e300e605b4325807f130e02141848acf05062c02042c06d130e0134016824d1a26442419f834113c62c040dd870701de0c8c020886d13fd01fe03f8afe8107020c580406d80da0212041c0890105021629e807f130d01b6036807f010a14f4580408580da01fc03c808b00e605b429e804d15fe008454283ed159e415401682b113c608fc93483290f360c5a03cc07302da14f41aa8b0080db14f4368807302da01b40ed80791a26445c042407983b601cc0b6911700f101b629e807302da01b44f1864b00f10216039816d061213ca036c08b0a7a0214036819701562b92036c43500d9022e29e807f15a9020e03c8b0680ff020c03f408980fe01e404484411609022603f808908822622044c07302da41541f682fb00fe075c044812d01161104568408b8e4614c402681471cd6052c32184e10ded01fe06f8435033101e603c819900fe01e6045807908822624182865100e605b4689830915a219dc2ad8ae680f301e4044c44113c901e62208b0325062622039c08900f214f40228073160a1104580407380e6085c00d853d009a0224094853d086e2bf2046c53d03e101e603c808d0a7a2bfa046c0790112022e2208b02811301cc29e819700ff10d406f407980e601e403f82170a7a10d40ab408180422a1203cc68f042e006c04485a50102022c044853d042e01e44c38197060e1fdc57c92df0c7e002203cc089088201e404580890e421694027830711a63efc0cd92df02ed) (ReplayFast.packedGroup 3 0x9601f80088007000c0154023800600a200fc00301a100460018010803b000c109401b80064c3a00cc00301a9005e0019232802b000c764401380060682006c0031585002e0018a8e8013000c5604007800625ea002c087000702340018ffb0006001402b80db000e15d48848d13001216dc37d81c5013a017c017802d003a01647fa836e8013001400180072212015c8224007800e001425680031a26015c0e291c3036200bc0048991037211041c84007800e002c0ad802e800f0024002c003000a16f40068024800b000c11b8579106a4a3c0e2802508b6044400d80130116018415f86910621000e01180031a26)) (q (ReplayFast.packedGroup 2 0x10d400240018006000402d8029004e005c00f800f00360b1a001c0110882004401080150612192c0018007001a002400581d320aa1c840a3867700322cc4096801d1cd6190c01140158022192c01240038022110402680031d161b4400a40298022171c012c44100420094003402780ca00ba008c0210021) (ReplayFast.packedGroup 0 0xa7a004401080010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26450 : (runProg 6 (evenMask 217) (s26450,get4 s26450 0) p26450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h82 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R Z5161 u102 102),Z941,Z941⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨Z2797,(R Z7352 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z190,Z4668,Z190,Z190⟩,⟨Z1130,Z5320,Z1130,Z1130⟩,⟨Z2154,Z6769,Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z7544 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R Z4829 u102 102),Z390,Z390⟩,⟨(R u26 Z1408 26),Z5505,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2368,Z6930,Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4953 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,(R Z5787 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z7083 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5191 u120 120),Z980,Z980⟩,⟨(R u40 Z2034 40),(R (R Z6476 u44 44) u108 108),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2872,(R Z7399 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4748 u76 76) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,Z5381,Z1194,Z1194⟩,⟨(R Z2185 u108 108),Z6809,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3106,(R Z7585 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z447 65),Z4866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5628,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5021 u76 76) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u40 Z1830 40),(R (R Z5804 u102 102) u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2647,Z7114,Z2647,Z2647⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4040 u120 120),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1025,Z5221,Z1025,Z1025⟩,⟨(R u40 Z2050 40),Z6615,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,(R (R Z7482 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z284,Z4774,Z284,Z284⟩,⟨(R Z1287 u81 81),Z5413,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z6840,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4887,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5677 u102 102) u120 120),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2510 49),Z6993,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R (R Z7809 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5051 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,Z5834,Z1894,Z1894⟩,⟨(R Z2695 u120 120),(R (R Z7158 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3689⟩⟩,⟨⟨⟨Z139,Z4432,Z139,Z139⟩,⟨Z1079,Z5288,Z1079,Z1079⟩,⟨Z2113,Z6721,Z2113,Z2113⟩,⟨Z3002,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z4793,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5473 u102 102),Z1366,Z1366⟩,⟨Z2348,Z6879,Z2348,Z2348⟩,⟨Z3201,(R Z7694 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4918 u76 76) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1736,(R Z5759 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z7034,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R (R Z7847 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),Z5095,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1929,(R Z5863 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R (R Z7309 u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,Z5168,Z952,Z952⟩,⟨Z2015,(R (R Z6151 u44 44) u108 108),Z2015,Z2015⟩,⟨(R (R Z2803 u102 102) u120 120),Z7361,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z194,Z4716,Z194,Z194⟩,⟨Z1168,Z5325,Z1168,Z1168⟩,⟨Z2167,Z6781,Z2167,Z2167⟩,⟨(R u127 Z3062 127),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4835 u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u96 Z1425 96),(R Z5589 u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2380,(R Z6935 u94 94),Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R Z7731 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z4963 u76 76) u120 120),Z689,Z689⟩,⟨Z1808,(R Z5791 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z7087 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5199 u102 102),Z990,Z990⟩,⟨(R u40 Z2038 40),Z6539,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2912,(R Z7423 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z261,Z4753,Z261,Z261⟩,⟨Z1205,(R Z5385 u102 102),Z1205,Z1205⟩,⟨Z2203,Z6819,Z2203,Z2203⟩,⟨Z3115,(R (R Z7624 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z455,(R Z4871 u102 102),Z455,Z455⟩,⟨(R u26 Z1506 26),Z5639,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6972,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7763,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5027 u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1847,(R (R Z5811 u102 102) u120 120),Z1847,Z1847⟩,⟨Z2667,(R Z7125 u94 94),Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1052,Z5254,Z1052,Z1052⟩,⟨(R u40 Z2054 40),Z6667,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u26 Z2969 26),(R Z7489 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z294,Z4778,Z294,Z294⟩,⟨(R u26 Z1294 26),Z5417,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2318,Z6846,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4894,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5689,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2521 49),Z7000,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3352,Z7815,Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5056 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1912,(R Z5840 u120 120),Z1912,Z1912⟩,⟨Z2700,(R (R Z7164 u44 44) u108 108),Z2700,Z2700⟩,Z3697⟩⟩,⟨⟨⟨Z163,Z4560,Z163,Z163⟩,⟨Z1086,Z5297,Z1086,Z1086⟩,⟨Z2122,Z6729,Z2122,Z2122⟩,⟨Z3012,(R (R Z7521 u88 88) u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),Z4797,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1377,(R Z5479 u102 102),Z1377,Z1377⟩,⟨Z2356,(R Z6887 u88 88),Z2356,Z2356⟩,⟨Z3211,(R Z7702 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4927 u76 76),Z618,Z618⟩,⟨(R Z1759 u102 102),Z5768,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2543 49),Z7056,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7852,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z5870 u120 120),Z1933,Z1933⟩,⟨Z2762,Z7320,Z2762,Z2762⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u81 81),Z5176,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2024 u104 104),(R (R Z6331 u44 44) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7388 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4735 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5349 u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2171,(R (R Z6795 u88 88) u94 94),Z2171,Z2171⟩,⟨Z3086,(R Z7562 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4842,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5614 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2387,Z6943,Z2387,Z2387⟩,⟨(R u127 Z3254 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R (R Z4988 u76 76) u120 120),Z693,Z693⟩,⟨Z1817,(R Z5796 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z7093 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z5206,Z1004,Z1004⟩,⟨(R u40 Z2042 40),Z6559,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2943 113),(R Z7440 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z269,Z4761,Z269,Z269⟩,⟨(R u26 Z1236 26),(R Z5389 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2214 u44 44),(R Z6829 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3121 u108 108),(R (R (R Z7638 u44 44) u94 94) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4875 u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1518 26),(R Z5650 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2454,Z6980,Z2454,Z2454⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7767,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5034 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5815 u102 102) u120 120),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2671,Z7131,Z2671,Z2671⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,Z5273,Z1063,Z1063⟩,⟨Z2089,(R (R Z6687 u44 44) u108 108),Z2089,Z2089⟩,⟨(R u26 Z2978 26),(R (R Z7501 u88 88) u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z298 u102 102),Z4783,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1301 26),(R Z5440 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2330,Z6855,Z2330,Z2330⟩,⟨Z3177,(R (R Z7680 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4900,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z7014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R (R Z7835 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),Z5069,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5849,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z7168,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3707⟩⟩,⟨⟨⟨Z174,(R Z4592 u102 102),Z174,Z174⟩,⟨Z1096,Z5308,Z1096,Z1096⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z7527 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4804 u102 102),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1392 u95 95),Z5490,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2360,Z6893,Z2360,Z2360⟩,⟨(R Z3225 u94 94),(R Z7709 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4935 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1763 u102 102),Z5773,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),Z7062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5148 u102 102),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u40 Z1937 40),Z6031,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2773,Z7341,Z2773,Z2773⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z5186,Z975,Z975⟩,⟨Z2029,Z6455,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z7393,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4742 u76 76) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z5374,Z1186,Z1186⟩,⟨Z2181,(R Z6803 u88 88),Z2181,Z2181⟩,⟨(R Z3096 u44 44),(R Z7567 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z5621 u102 102),Z1470,Z1470⟩,⟨(R Z2396 u102 102),(R Z6949 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7747,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z697,(R Z5013 u76 76),Z697,Z697⟩,⟨Z1822,(R Z5800 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2634 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1012 82),Z5215,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u40 Z2046 40),Z6591,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2953 113),Z7451,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z273,Z4766,Z273,Z273⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5400 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),(R Z6835 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7642 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,Z4881,Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5669 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3320,(R (R Z7788 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z5041 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5824,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2687,Z7135,Z2687,Z2687⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4303 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),(R Z5281 u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2108,Z6715,Z2108,Z2108⟩,⟨Z2986,(R (R Z7512 u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),Z4789,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨Z2343,Z6873,Z2343,Z2343⟩,⟨Z3197,Z7686,Z3197,Z3197⟩⟩,⟨⟨(R Z562 u76 76),(R Z4905 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,(R Z5755 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,(R (R Z7843 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z786 79),Z5084,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1925 40),Z5853,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2738 113),Z7172,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩⟩,⟨⟨⟨Z183,(R Z4620 u102 102),Z183,Z183⟩,⟨Z1112,Z5312,Z1112,Z1112⟩,⟨Z2144,(R (R Z6743 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4810 u120 120),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1397 26),Z5495,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2364,Z6920,Z2364,Z2364⟩,⟨(R Z3229 u94 94),(R Z7720 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4945 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,(R Z5783 u120 120),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7068 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3517⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5157 u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1941,(R (R Z6083 u44 44) u108 108),Z1941,Z1941⟩,⟨Z2777,(R (R (R Z7348 u44 44) u94 94) u108 108),Z2777,Z2777⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R (R Z5162 u102 102) u120 120),Z948,Z948⟩,⟨(R u40 Z1978 40),Z6135,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7354,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4680,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1135,Z5321,Z1135,Z1135⟩,⟨Z2155,(R (R Z6774 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4830,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1409 26),(R Z5506 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2369,Z6931,Z2369,Z2369⟩,⟨(R u63 Z3242 63),(R Z7727 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,(R Z4954 u76 76),Z671,Z671⟩,⟨Z1798,Z5788,Z1798,Z1798⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7084 u88 88) u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3542⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3875,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z987,Z5192,Z987,Z987⟩,⟨(R u40 Z2035 40),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2873 40),(R (R Z7400 u88 88) u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z244,(R Z4749 u76 76),Z244,Z244⟩,⟨Z1195,(R Z5382 u102 102),Z1195,Z1195⟩,⟨(R Z2186 u108 108),Z6810,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3108,(R Z7586 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z449 65),Z4867,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5629 u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6957 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7760 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z719,(R (R Z5022 u76 76) u102 102),Z719,Z719⟩,⟨(R u40 Z1831 40),(R Z5807 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2664,Z7117,Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4076 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5238 u102 102),Z1046,Z1046⟩,⟨(R u40 Z2051 40),Z6619,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2965,Z7484,Z2965,Z2965⟩⟩,⟨⟨Z285,(R Z4775 u102 102),Z285,Z285⟩,⟨(R u26 Z1289 26),Z5414,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2295,Z6842,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4888,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5678 u102 102),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2514 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3333,(R (R Z7810 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z747 79),(R Z5052 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z5835 u120 120),Z1896,Z1896⟩,⟨(R Z2696 u120 120),Z7159,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3690⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨Z1080,(R Z5289 u120 120),Z1080,Z1080⟩,⟨Z2115,(R (R Z6726 u44 44) u108 108),Z2115,Z2115⟩,⟨Z3003,(R (R Z7518 u88 88) u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4794,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R Z5474 u102 102),Z1369,Z1369⟩,⟨Z2350,Z6882,Z2350,Z2350⟩,⟨Z3203,(R Z7695 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R Z589 u44 44),(R Z4919 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1737,(R Z5760 u102 102),Z1737,Z1737⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7035,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3452,(R (R Z7848 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5098,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1930,Z5864,Z1930,Z1930⟩,⟨Z2750,(R Z7310 u88 88),Z2750,Z2750⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z960,(R Z5169 u120 120),Z960,Z960⟩,⟨Z2016,Z6159,Z2016,Z2016⟩,⟨(R Z2804 u102 102),Z7376,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5342,Z1171,Z1171⟩,⟨Z2168,(R Z6782 u94 94),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4836,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u96 Z1427 96),(R Z5608 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2381,Z6936,Z2381,Z2381⟩,⟨(R u127 Z3250 127),(R Z7732 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R Z4964 u76 76),Z690,Z690⟩,⟨Z1812,(R Z5792 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z998 82),Z5200,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u40 Z2039 40),Z6547,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2920 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,Z4758,Z262,Z262⟩,⟨(R Z1207 u32 32),(R Z5386 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2204,Z6821,Z2204,Z2204⟩,⟨(R Z3118 u108 108),(R (R Z7625 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,(R Z4872 u102 102),Z459,Z459⟩,⟨(R u26 Z1507 26),Z5643,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6974,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7764,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5028 u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1848,(R Z5812 u102 102),Z1848,Z1848⟩,⟨Z2668,(R Z7126 u94 94),Z2668,Z2668⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4116 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1053,(R Z5268 u102 102),Z1053,Z1053⟩,⟨(R u40 Z2055 40),(R (R Z6675 u44 44) u108 108),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2971,(R (R Z7490 u88 88) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R Z295 u102 102),Z4780,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1295 26),Z5431,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,Z6847,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7675,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4895 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5690 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3353,Z7817,Z3353,Z3353⟩⟩,⟨⟨Z758,Z5057,Z758,Z758⟩,⟨Z1913,Z5843,Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3699⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨Z1090,Z5299,Z1090,Z1090⟩,⟨Z2133,Z6730,Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z7522 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,Z4798,Z353,Z353⟩,⟨(R Z1388 u95 95),(R Z5480 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2357,Z6889,Z2357,Z2357⟩,⟨Z3214,(R Z7703 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4928 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1760 u102 102),Z5769,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2544 49),(R Z7057 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3460⟩,⟨⟨(R u82 Z902 82),(R Z5129 u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1934,(R Z5872 u120 120),Z1934,Z1934⟩,⟨Z2767,Z7324,Z2767,Z2767⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u81 81),Z5177,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2025 u104 104),(R (R (R Z6381 u44 44) u88 88) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7389 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4736 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5354 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2172,(R Z6796 u88 88),Z2172,Z2172⟩,⟨Z3093,(R Z7563 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),Z4845,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5618 u102 102),Z1447,Z1447⟩,⟨Z2390,Z6944,Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z7744,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R (R Z4993 u76 76) u102 102),Z694,Z694⟩,⟨Z1818,(R Z5797 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2624 113),(R Z7094 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5207,Z1005,Z1005⟩,⟨(R u40 Z2043 40),Z6563,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2946 113),(R Z7441 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z270,Z4763,Z270,Z270⟩,⟨Z1273,Z5393,Z1273,Z1273⟩,⟨Z2229,(R Z6830 u94 94),Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R Z7639 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4876,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1519 26),(R Z5663 u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2477 u44 44),(R Z6982 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,Z7768,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z5038 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5816 u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2673,(R (R Z7132 u44 44) u108 108),Z2673,Z2673⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u81 81),(R Z5274 u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2090,Z6695,Z2090,Z2090⟩,⟨(R u26 Z2981 26),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z299 u102 102),Z4784,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1304 26),Z5441,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,(R (R Z6858 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3194,(R (R Z7681 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R Z4901 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5707,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z7015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R (R Z7836 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z763 15),(R Z5070 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5850 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z7169,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3710⟩⟩,⟨⟨⟨Z177,(R (R Z4609 u102 102) u120 120),Z177,Z177⟩,⟨(R Z1101 u18 18),Z5309,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2141,(R Z6737 u94 94),Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R Z7528 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u40 Z363 40),Z4806,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R Z1393 u95 95),(R Z5491 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2361,(R (R Z6896 u44 44) u108 108),Z2361,Z2361⟩,⟨(R Z3226 u94 94),(R Z7710 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4937 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u113 Z2568 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3500⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5153,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u40 Z1938 40),Z6055,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2774,Z7342,Z2774,Z2774⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5187 u120 120),Z976,Z976⟩,⟨(R u40 Z2031 40),Z6463,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z2852 127),Z7395,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4743 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,Z5378,Z1188,Z1188⟩,⟨Z2182,(R Z6805 u88 88),Z2182,Z2182⟩,⟨(R Z3097 u44 44),(R (R Z7573 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z5622 u102 102) u120 120),Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R Z6951 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,(R Z5017 u76 76),Z702,Z702⟩,⟨(R u40 Z1824 40),(R Z5801 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2635 113),Z7103,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1016,Z5218,Z1016,Z1016⟩,⟨(R u40 Z2047 40),Z6595,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2955 113),(R (R Z7474 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,Z4767,Z275,Z275⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5405 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),(R Z6836 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z7644,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4882,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5671,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6989 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3322,(R (R Z7789 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),(R Z5043 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5828,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2689,Z7136,Z2689,Z2689⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4304 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),(R (R Z5282 u102 102) u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2109,Z6716,Z2109,Z2109⟩,⟨Z2992,(R (R Z7513 u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R Z4790 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z5466,Z1356,Z1356⟩,⟨Z2344,(R (R Z6875 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3198,(R Z7689 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z579,(R Z4906 u76 76),Z579,Z579⟩,⟨Z1733,(R Z5756 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2532 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R (R Z7844 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5085 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 Z1926 40),(R Z5857 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2739 113),(R Z7296 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩⟩,⟨⟨⟨Z186,Z4636,Z186,Z186⟩,⟨(R u82 Z1121 82),Z5314,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2145,Z6746,Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R Z7536 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z372 40),Z4811,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1398 26),Z5499,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2365,(R Z6921 u94 94),Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4948 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z5784,Z1788,Z1788⟩,⟨(R u113 Z2572 113),(R Z7071 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3519⟩,⟨⟨Z917,(R Z5158 u102 102),Z917,Z917⟩,⟨Z1942,Z6091,Z1942,Z1942⟩,⟨Z2778,(R Z7349 u94 94),Z2778,Z2778⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z949,(R Z5163 u102 102),Z949,Z949⟩,⟨Z1989,Z6139,Z1989,Z1989⟩,⟨(R Z2801 u120 120),Z7356,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z192 u76 76),Z4696,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1154,Z5323,Z1154,Z1154⟩,⟨Z2156,Z6777,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z7556 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4831,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1410 26),(R Z5507 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2375,(R Z6932 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3247 63),(R Z7728 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R (R Z4957 u76 76) u102 102),Z679,Z679⟩,⟨Z1799,(R Z5789 u102 102),Z1799,Z1799⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7085 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z988,Z5193,Z988,Z988⟩,⟨(R u40 Z2036 40),(R Z6519 u94 94),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2875 40),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z247,Z4751,Z247,Z247⟩,⟨Z1198,(R Z5383 u102 102),Z1198,Z1198⟩,⟨(R Z2188 u108 108),Z6816,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,(R Z7587 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),(R Z4868 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5634,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6958 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5025 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1834,(R (R Z5808 u102 102) u120 120),Z1834,Z1834⟩,⟨Z2665,(R Z7118 u94 94),Z2665,Z2665⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4084 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1048,Z5245,Z1048,Z1048⟩,⟨(R u40 Z2052 40),Z6623,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2966,Z7486,Z2966,Z2966⟩⟩,⟨⟨Z287,Z4776,Z287,Z287⟩,⟨(R u26 Z1291 26),(R Z5415 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,(R (R Z6843 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7663,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4890,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5679 u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2515 49),Z6997,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,(R (R Z7811 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z748 79),(R Z5053 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5836 u120 120),Z1897,Z1897⟩,⟨(R Z2698 u120 120),Z7162,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨Z158,Z4512,Z158,Z158⟩,⟨Z1084,Z5294,Z1084,Z1084⟩,⟨Z2116,Z6727,Z2116,Z2116⟩,⟨Z3005,(R (R Z7519 u88 88) u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),Z4795,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5477 u102 102),Z1375,Z1375⟩,⟨Z2351,Z6883,Z2351,Z2351⟩,⟨Z3208,(R Z7696 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4921 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1752,Z5764,Z1752,Z1752⟩,⟨Z2541,Z7036,Z2541,Z2541⟩,⟨Z3454,Z7850,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5099 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨Z2753,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2753,Z2753⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u81 81),Z5174,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2019,Z6163,Z2019,Z2019⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7383 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4733 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5343 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2169,Z6791,Z2169,Z2169⟩,⟨Z3068,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z406,Z4839,Z406,Z406⟩,⟨Z1429,Z5610,Z1429,Z1429⟩,⟨Z2384,Z6937,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7733,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R (R Z4982 u76 76) u102 102),Z691,Z691⟩,⟨Z1814,(R (R Z5793 u102 102) u120 120),Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R Z7091 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),Z5204,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u40 Z2040 40),(R (R Z6551 u44 44) u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2921 49),(R Z7434 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z263,(R Z4759 u102 102),Z263,Z263⟩,⟨(R Z1208 u32 32),(R (R Z5387 u102 102) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2211 u44 44),(R (R Z6824 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3119,(R (R Z7626 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4873 u102 102) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1510,(R Z5647 u120 120),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6977 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7765,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5032 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,(R Z5813 u102 102),Z1854,Z1854⟩,⟨Z2669,(R Z7127 u94 94),Z2669,Z2669⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,Z5269,Z1057,Z1057⟩,⟨Z2083,(R (R Z6679 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u26 Z2972 26),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4781 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1298 26),(R Z5434 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2328,(R (R Z6851 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4898 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7833 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z5063,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z5847 u120 120),Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3701⟩⟩,⟨⟨⟨Z165,(R Z4580 u120 120),Z165,Z165⟩,⟨Z1091,Z5303,Z1091,Z1091⟩,⟨Z2134,Z6732,Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R Z7523 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z356,Z4800,Z356,Z356⟩,⟨(R Z1389 u95 95),Z5484,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2358,(R Z6890 u94 94),Z2358,Z2358⟩,⟨Z3215,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R Z4933 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u102 102),Z5770,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2546 49),Z7058,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3463⟩,⟨⟨(R u82 Z903 82),Z5134,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u40 Z1935 40),(R (R Z6011 u44 44) u108 108),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2768,Z7335,Z2768,Z2768⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u81 81),Z5179,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2027 u104 104),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7390 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4738 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,(R Z5360 u120 120),Z1183,Z1183⟩,⟨Z2179,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2179,Z2179⟩,⟨(R Z3094 u44 44),(R Z7565 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4846 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5619 u102 102),Z1452,Z1452⟩,⟨Z2393,(R Z6946 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3257 127),Z7745,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4998 u76 76),Z695,Z695⟩,⟨(R u40 Z1819 40),(R Z5798 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2632 113),Z7095,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1010 82),Z5212,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u40 Z2044 40),Z6571,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2947 113),(R Z7442 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z271,Z4764,Z271,Z271⟩,⟨Z1274,(R Z5394 u120 120),Z1274,Z1274⟩,⟨Z2230,(R Z6831 u94 94),Z2230,Z2230⟩,⟨(R Z3123 u108 108),(R Z7640 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u26 Z478 26),Z4879,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1520,Z5665,Z1520,Z1520⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6983 u94 94),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3318,(R (R Z7771 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5039 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1867 u104 104),Z5819,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,Z7133,Z2681,Z2681⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),Z5275,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2104,Z6703,Z2104,Z2104⟩,⟨Z2982,(R Z7510 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z300,Z4786,Z300,Z300⟩,⟨(R u26 Z1307 26),Z5450,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,Z6861,Z2339,Z2339⟩,⟨Z3195,Z7683,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z4902 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5753 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7839,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z765 15),(R Z5079 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),(R Z5851 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z7170,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3715⟩⟩,⟨⟨⟨Z179,(R (R Z4611 u102 102) u120 120),Z179,Z179⟩,⟨(R u82 Z1108 82),(R Z5310 u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2142,Z6738,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z7529 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z365,Z4807,Z365,Z365⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨Z2362,Z6899,Z2362,Z2362⟩,⟨(R Z3227 u94 94),(R Z7711 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4942 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1771,Z5779,Z1771,Z1771⟩,⟨(R u113 Z2569 113),Z7066,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3501⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5154 u120 120),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u40 Z1939 40),Z6063,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2775,(R Z7343 u94 94),Z2775,Z2775⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z5188,Z977,Z977⟩,⟨(R u40 Z2032 40),(R (R Z6473 u44 44) u108 108),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2855 u120 120),Z7396,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4744 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z5379 u120 120),Z1189,Z1189⟩,⟨(R Z2183 u108 108),(R Z6807 u94 94),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3099,Z7577,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R Z5623 u102 102),Z1490,Z1490⟩,⟨(R Z2400 u102 102),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3266 63),Z7755,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R (R Z5018 u76 76) u120 120),Z708,Z708⟩,⟨(R u40 Z1825 40),(R Z5802 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2636 113),(R Z7107 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4020,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1021 u88 88),(R Z5219 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 Z2048 40),Z6607,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2956 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z276,Z4768,Z276,Z276⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5409 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),(R Z6837 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4885,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u96 Z1651 96),(R Z5675 u102 102),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6990 u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3324,(R (R Z7790 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z5047 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R Z5832 u120 120),Z1892,Z1892⟩,⟨Z2693,(R (R Z7147 u44 44) u108 108),Z2693,Z2693⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1076,(R Z5283 u102 102),Z1076,Z1076⟩,⟨Z2110,(R Z6717 u88 88),Z2110,Z2110⟩,⟨Z2994,(R (R Z7514 u88 88) u94 94),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z334 79),Z4791,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1362,Z5469,Z1362,Z1362⟩,⟨Z2345,(R (R Z6876 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3199,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z586,(R (R Z4912 u76 76) u102 102),Z586,Z586⟩,⟨Z1734,(R Z5757 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2534 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R (R Z7845 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),Z5090,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1927 40),Z5858,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2743 113),(R (R Z7302 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4640 u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5317,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2146,Z6747,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z7538 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z373 40),Z4812,(R u40 Z373 40),(R u40 Z373 40)⟩,⟨Z1402,(R Z5503 u120 120),Z1402,Z1402⟩,⟨Z2366,Z6922,Z2366,Z2366⟩,⟨(R u63 Z3235 63),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4949 u76 76) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z5785,Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3525⟩,⟨⟨Z922,(R Z5159 u102 102),Z922,Z922⟩,⟨Z1943,Z6095,Z1943,Z1943⟩,⟨Z2779,(R Z7350 u94 94),Z2779,Z2779⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R Z5164 u102 102),Z950,Z950⟩,⟨Z1990,Z6147,Z1990,Z1990⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7357 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4712 u120 120),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,(R Z5324 u120 120),Z1167,Z1167⟩,⟨(R Z2159 u44 44),Z6778,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4834,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1414,Z5508,Z1414,Z1414⟩,⟨Z2378,Z6934,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z7730 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R Z4962 u76 76),Z688,Z688⟩,⟨Z1800,(R Z5790 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z7086 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨(R u40 Z2037 40),Z6535,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2878 40),(R Z7410 u88 88),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z250,Z4752,Z250,Z250⟩,⟨Z1201,(R Z5384 u102 102),Z1201,Z1201⟩,⟨Z2189,(R Z6818 u94 94),Z2189,Z2189⟩,⟨Z3112,(R (R Z7623 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z452 65),(R Z4869 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1499 u95 95),(R Z5635 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6971 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u40 Z1837 40),(R Z5810 u102 102),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2666,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2666,Z2666⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4096 u76 76),Z88,Z88⟩,⟨Z1051,(R Z5249 u102 102),Z1051,Z1051⟩,⟨(R u40 Z2053 40),(R (R Z6655 u44 44) u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2968,Z7487,Z2968,Z2968⟩⟩,⟨⟨Z290,Z4777,Z290,Z290⟩,⟨(R u26 Z1292 26),(R Z5416 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2305,Z6845,Z2305,Z2305⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4891 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨(R u49 Z2518 49),Z6999,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7813,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5054 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨(R Z2699 u120 120),(R (R Z7163 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3692⟩⟩,⟨⟨⟨Z159,(R Z4556 u102 102),Z159,Z159⟩,⟨Z1085,Z5296,Z1085,Z1085⟩,⟨Z2121,Z6728,Z2121,Z2121⟩,⟨Z3008,(R (R Z7520 u88 88) u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),(R Z4796 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R (R Z5478 u102 102) u120 120),Z1376,Z1376⟩,⟨Z2352,Z6885,Z2352,Z2352⟩,⟨Z3209,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),(R Z4922 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1753,(R Z5765 u120 120),Z1753,Z1753⟩,⟨(R u49 Z2542 49),(R Z7054 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7851,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R Z5869 u120 120),Z1932,Z1932⟩,⟨Z2761,(R Z7319 u88 88),Z2761,Z2761⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z965 u81 81),(R Z5175 u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2022,(R (R Z6275 u44 44) u108 108),Z2022,Z2022⟩,⟨Z2806,Z7387,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),(R Z4734 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5348,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2170,(R Z6793 u88 88),Z2170,Z2170⟩,⟨Z3071,(R Z7561 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z4840 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1438 96),Z5613,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2386,(R (R Z6941 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4987 u76 76),Z692,Z692⟩,⟨Z1815,(R Z5794 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R Z7092 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1000 82),(R Z5205 u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u40 Z2041 40),Z6555,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z267,Z4760,Z267,Z267⟩,⟨Z1235,(R Z5388 u102 102),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z6827,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3120 u108 108),Z7628,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z472,(R Z4874 u102 102),Z472,Z472⟩,⟨(R u26 Z1517 26),Z5648,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6978,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7766,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5033 u76 76) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1860,(R (R Z5814 u102 102) u120 120),Z1860,Z1860⟩,⟨Z2670,Z7129,Z2670,Z2670⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4156 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1058,Z5270,Z1058,Z1058⟩,⟨Z2084,(R (R Z6683 u44 44) u108 108),Z2084,Z2084⟩,⟨Z2977,(R Z7497 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z297 u102 102),Z4782,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1300 26),Z5439,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2329,Z6853,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4899,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5702 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z7012,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R Z7834 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R Z5064 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z5848,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z7167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩⟩,⟨⟨⟨Z173,Z4588,Z173,Z173⟩,⟨Z1092,(R Z5307 u120 120),Z1092,Z1092⟩,⟨Z2135,(R Z6734 u88 88),Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z359,Z4803,Z359,Z359⟩,⟨(R Z1390 u95 95),(R Z5485 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2359,Z6891,Z2359,Z2359⟩,⟨Z3220,(R Z7708 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4934 u76 76) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R u49 Z2547 49),Z7060,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨(R u82 Z906 82),Z5136,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u40 Z1936 40),Z6023,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2769,(R (R Z7338 u44 44) u108 108),Z2769,Z2769⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5183,Z970,Z970⟩,⟨(R Z2028 u104 104),(R (R Z6431 u44 44) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7391 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4741 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1185,(R Z5373 u102 102),Z1185,Z1185⟩,⟨Z2180,(R Z6802 u88 88),Z2180,Z2180⟩,⟨(R Z3095 u44 44),(R Z7566 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4859 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R Z5620 u102 102),Z1468,Z1468⟩,⟨(R Z2395 u102 102),(R (R Z6948 u88 88) u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),Z7746,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R Z5000 u76 76),Z696,Z696⟩,⟨Z1821,(R (R Z5799 u102 102) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2633 113),(R Z7096 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3934,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1011 82),(R Z5213 u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u40 Z2045 40),(R (R Z6583 u44 44) u108 108),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2952 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z272,(R Z4765 u120 120),Z272,Z272⟩,⟨Z1280,Z5399,Z1280,Z1280⟩,⟨Z2235,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2235,Z2235⟩,⟨Z3124,(R Z7641 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z492,(R Z4880 u120 120),Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6984 u94 94),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3319,(R (R Z7782 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),(R Z5040 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1868 u108 108),(R Z5820 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2683,Z7134,Z2683,Z2683⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4301 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),(R Z5277 u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2107,Z6713,Z2107,Z2107⟩,⟨(R u26 Z2984 26),(R Z7511 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4787,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5451 u120 120),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2342,Z6862,Z2342,Z2342⟩,⟨Z3196,Z7685,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4903,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5754 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z7842,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),Z5081,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5852,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z7171,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩⟩,⟨⟨⟨Z180,(R (R Z4612 u102 102) u120 120),Z180,Z180⟩,⟨(R u82 Z1109 82),(R Z5311 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2143,Z6742,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z7530 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4809,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1396 26),Z5493,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2363,Z6917,Z2363,Z2363⟩,⟨(R Z3228 u94 94),(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4943 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R Z5780 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z7067,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3505⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5156,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u40 Z1940 40),Z6071,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2776,(R Z7345 u94 94),Z2776,Z2776⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z5189,Z978,Z978⟩,⟨(R u40 Z2033 40),(R (R Z6475 u44 44) u108 108),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2871 40),Z7397,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4747 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,Z5380,Z1192,Z1192⟩,⟨(R Z2184 u108 108),Z6808,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3101,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),(R Z4865 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5624 u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2401,(R Z6955 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7758,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z5019 u76 76),Z715,Z715⟩,⟨Z1828,(R Z5803 u102 102),Z1828,Z1828⟩,⟨Z2645,(R (R Z7113 u44 44) u108 108),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R u40 Z2049 40),(R (R Z6611 u44 44) u108 108),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z281,Z4769,Z281,Z281⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5412 u120 120),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),Z6839,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z7650,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4886 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5676 u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2509 49),(R Z6991 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R (R Z7808 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z5049 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,⟨(R Z2694 u120 120),Z7150,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4360 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1078,(R Z5284 u102 102),Z1078,Z1078⟩,⟨Z2112,(R Z6720 u94 94),Z2112,Z2112⟩,⟨Z2997,(R (R Z7516 u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),Z4792,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z5470 u120 120),Z1364,Z1364⟩,⟨Z2347,(R (R Z6877 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3200,(R Z7693 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z587 u44 44),(R Z4917 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1735,(R (R Z5758 u102 102) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2535 113),Z7032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3439,(R (R Z7846 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5093 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 Z1928 40),Z5859,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2744 113),Z7305,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3743⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4648,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R Z5318 u102 102),Z1129,Z1129⟩,⟨Z2153,Z6766,Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z380,Z4828,Z380,Z380⟩,⟨Z1404,Z5504,Z1404,Z1404⟩,⟨Z2367,(R (R Z6927 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4950 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R Z5786 u120 120),Z1796,Z1796⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7080,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3531⟩,⟨⟨Z940,(R Z5160 u102 102),Z940,Z940⟩,⟨Z1944,Z6123,Z1944,Z1944⟩,⟨Z2788,(R Z7351 u94 94),Z2788,Z2788⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26450 ok26450)
