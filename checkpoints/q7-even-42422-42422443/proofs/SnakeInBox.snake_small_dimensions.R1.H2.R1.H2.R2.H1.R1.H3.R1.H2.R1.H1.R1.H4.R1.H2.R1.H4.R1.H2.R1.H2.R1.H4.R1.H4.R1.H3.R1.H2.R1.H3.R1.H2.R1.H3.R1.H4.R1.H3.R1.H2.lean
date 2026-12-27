import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s27775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 1098989367538155594) (lf 57349)) (node (lf 1974465) (lf 9298275991627431346204) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 7248535564) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 120953527566348) (lf 16846250171) (lf 16846250171))) (node (node (lf 42333143932939) (lf 981884785264377910) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653868811560468630) (lf 1135039055815114792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1098983324787834936) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 1098959680724205588) (lf 3318163) (lf 3318163))) (node (node (lf 12147990677) (lf 9150287701274697891856) (lf 12147990677) (lf 12147990677)) (node (lf 1581241) (lf 7896071254737473241142) (lf 1581241) (lf 1581241)) (node (lf 16040943819) (lf 7453151213295266594824) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 1044936279760240678) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 9150548910053085855760) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 9298122895628379537484) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528305913909) (lf 1044956068956569608) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342691) (lf 8117450199120411656248) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1204363) (lf 95668450738216) (lf 1098999263142838360) (lf 1204363)) (node (lf 102816619585683) (lf 1080962874132037672) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211594469526) (lf 81371108990996) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249050869) (lf 6567788569145960087572) (lf 17249050869) (lf 17249050869))) (node (node (lf 11745239183) (lf 107215269298240) (lf 11745239183) (lf 11745239183)) (node (lf 136901614297269) (lf 927837186387722286) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990887) (lf 108858027212870) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 828760191729549348) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 7084333429808762830864) (lf 14429905047) (lf 14429905047)) (node (lf 125358017388738) (lf 9150449853951027707962) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449927727) (lf 74774038741000) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 127554489778214) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 8855419053356566134862) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982748852) (lf 107756703219724) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3252619) (lf 101162318233656) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 138546787147816) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 918839882200645672) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 860288695038050342) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 7748434233061047418900) (lf 2105595) (lf 2105595))) (node (node (lf 9731956873) (lf 963883583041880142) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109979) (lf 9297978767246163886132) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 120959097602136) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 909834881834975268) (lf 3227941) (lf 3227941))) (node (node (lf 10537361547) (lf 9297969740255699828752) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 7896134310629814681664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202318730371182) (lf 8117369107938839773192) (lf 202318730371182) (lf 202318730371182)) (node (lf 3539277) (lf 828760195219259442) (lf 3539277) (lf 3539277))) (node (node (lf 127005875364007) (lf 819740899725983772) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 107764958093380) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 101160975794188) (lf 66528305946681) (lf 66528305946681)) (node (lf 3359103) (lf 8117477227315245695044) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208417415) (lf 819754092724666420) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 963883575726948392) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 111057050353706) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 882786896731209748) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 1117010366271782998) (lf 12013756563) (lf 12013756563)) (node (lf 2072733) (lf 7896134304032744914996) (lf 2072733) (lf 2072733)) (node (lf 15503777959) (lf 666607512983797768) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 127558113525796) (lf 3457327) (lf 3457327))) (node (node (lf 10478164982626875768844) (lf 7600977371862391160848) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 1044942874816839688) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 1044946176170344498) (lf 3424599) (lf 3424599))) (node (node (lf 10994736874783047434250) (lf 9150503880653881835548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076883) (lf 12818087948) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284664) (lf 127556636950540) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 819744752043212816) (lf 127556503044164) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 155659) (lf 864780749122306076) (lf 1099005865984163914) (lf 155659)) (node (lf 32439284441139) (lf 95663149137960) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 860278798225293332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926889558125) (lf 747678904554389524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9887580933094851559428) (lf 864793393975787578) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279136309) (lf 7600869301964008489006) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 945863680263340100) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 1099005862360285204) (lf 3293449) (lf 3293449))) (node (node (lf 3691175955) (lf 819734300642836496) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 918834385179476022) (lf 565315) (lf 565315)) (node (lf 62129722712141) (lf 666607518889443336) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375425) (lf 7453367402570055188518) (lf 3375425) (lf 3375425))) (node (node (lf 1564823) (lf 9298275985030361579536) (lf 1564823) (lf 1564823)) (node (lf 59928551661581) (lf 9150666036628746534988) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 1099005861554978824) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3342701) (lf 891813887195267128) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597587) (lf 102265520603176) (lf 127558113656924) (lf 1597587)) (node (lf 8929043885775664726162) (lf 918834384642424872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 107764957872164) (lf 5973401685) (lf 5973401685)) (node (lf 1056891) (lf 747678907909849108) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 981891934036115520) (lf 11745222791) (lf 11745222791)) (node (lf 12953526453) (lf 1116988373153251374) (lf 12953526453) (lf 12953526453)) (node (lf 1925283) (lf 945866978798223434) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 97862440861732) (lf 3391773) (lf 3391773))) (node (node (lf 12416360585) (lf 7895990169053459496976) (lf 12416360585) (lf 12416360585)) (node (lf 1026932878448541828) (lf 981886979388637242) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194319) (lf 1044926382142177288) (lf 16175194319) (lf 16175194319)) (node (lf 3424585) (lf 882803388063301674) (lf 3424585) (lf 3424585))) (node (node (lf 88255274414891845003001860) (lf 7895990175650529263644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165199) (lf 9298276019115222040654) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 801731996492808204) (lf 7986667575) (lf 7986667575)) (node (lf 3449251) (lf 9003002001051137835064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 107762072748165) (lf 864786796906020910) (lf 107762072748165) (lf 107762072748165)) (node (lf 12416622771) (lf 981890277923356712) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 909832139229970470) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1135020366734786638) (lf 1543675923) (lf 1543675923)) (node (lf 16980123835) (lf 7600923348458071916596) (lf 16980123835) (lf 16980123835)) (node (lf 7449927719) (lf 12818677848) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 107759387836452) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 9150404794865009737744) (lf 14698111123) (lf 14698111123)) (node (lf 4765294601) (lf 963875879145603136) (lf 4765294601) (lf 4765294601)) (node (lf 1974511) (lf 7305739390291907379208) (lf 1974511) (lf 1974511)) (node (lf 3490127) (lf 7748515314347014651954) (lf 3490127) (lf 3490127))) (node (node (lf 1035927981061849222) (lf 7527136358968959959068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 860278797419986952) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872496543863466033208) (lf 1098979471933243404) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 3539327) (lf 945863679793578052) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2751602697) (lf 98966985932852) (lf 2751602697) (lf 2751602697)) (node (lf 93696104730989123407855638) (lf 1135020364117164072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 15570034730) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105597) (lf 9002893894868871446548) (lf 2105597) (lf 2105597))) (node (node (lf 29139004465171) (lf 1135026963804553306) (lf 29139004465171) (lf 29139004465171)) (node (lf 516155) (lf 963869282075836468) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 882780298318807048) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 801731996492840998) (lf 3424565) (lf 3424565))) (node (node (lf 14832345237) (lf 9150503874056812068880) (lf 14832345237) (lf 14832345237)) (node (lf 120410416439435) (lf 7896134317226884448332) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 891787500258377736) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 9002956961756329164850) (lf 3359067) (lf 3359067))) (node (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 101161445556236) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 990902974870536204) (lf 2056315) (lf 2056315)) (node (lf 918823943845543952) (lf 909835983628353606) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 1138821) (lf 89620667334684) (lf 115455969394770) (lf 1138821)) (node (lf 63225878454323) (lf 819754091852234792) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587159) (lf 891794096455729172) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227619420) (lf 882786895388770324) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1140973579) (lf 1080966176089964602) (lf 1140973579) (lf 1140973579)) (node (lf 35737953542185) (lf 819750795330633774) (lf 35737953542185) (lf 35737953542185)) (node (lf 942147) (lf 127556503724100) (lf 942147) (lf 942147)) (node (lf 3326221) (lf 91265370996772) (lf 3326221) (lf 3326221))) (node (node (lf 1237139) (lf 927820693310341136) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 1116992771199762486) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 801715503818375176) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 891803991590617126) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 864776894657396764) (lf 4362346525) (lf 4362346525)) (node (lf 13758980293) (lf 981897974504915022) (lf 13758980293) (lf 13758980293)) (node (lf 136905641320629) (lf 801722100888010764) (lf 136905641320629) (lf 136905641320629)) (node (lf 3441009) (lf 1044946176572997688) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 112161125400616) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579237) (lf 1116992771199516712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248486510676) (lf 12818513956) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1116999922857476160) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 127556905590858) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 882806686598234148) (lf 3359007) (lf 3359007))) (node (node (lf 12349259912) (lf 6862999522521609830416) (lf 12349259912) (lf 12349259912)) (node (lf 5302181895) (lf 7600977398250670227520) (lf 5302181895) (lf 5302181895)) (node (lf 16040911055) (lf 127552475971592) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 1098979471933243434) (lf 3162443) (lf 3162443))) (node (node (lf 25841275035655) (lf 7084360458003596869660) (lf 25841275035655) (lf 25841275035655)) (node (lf 16174932173) (lf 1080983764853276756) (lf 16174932173) (lf 16174932173)) (node (lf 16712130743) (lf 828760191729549324) (lf 16712130743) (lf 16712130743)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 95663149309998) (lf 4765048839) (lf 4765048839)) (node (lf 16443154611) (lf 927853678659469352) (lf 16443154611) (lf 16443154611)) (node (lf 1126020867820241050) (lf 990896932522786854) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 3422773267) (lf 131948912214083) (lf 3422773267) (lf 3422773267)) (node (lf 2072763) (lf 8855301945472603127860) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 127558114336860) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 1098987168514752548) (lf 3457321) (lf 3457321))) (node (node (lf 8043618171440365453450) (lf 7527136352371890192400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 180325813108744) (lf 1135012667535818816) (lf 180325813108744) (lf 180325813108744)) (node (lf 2105585) (lf 8117396129536604045320) (lf 2105585) (lf 2105585)) (node (lf 3227987) (lf 882803390747803698) (lf 3227987) (lf 3227987))) (node (node (lf 31338833174537) (lf 8043645193033766928412) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 105012487979016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554745) (lf 107758045659148) (lf 136905775554745) (lf 136905775554745)) (node (lf 105564055560256) (lf 9002956971651933814852) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 1138699) (lf 1080962877555081268) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 138546787287080) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853197) (lf 105015306551346) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 9002920916466635718676) (lf 2105585) (lf 2105585))) (node (node (lf 46732801122309) (lf 702640709391581200) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564859) (lf 1135006070466052148) (lf 1564859) (lf 1564859)) (node (lf 136355549880550) (lf 127552475725832) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506487) (lf 1098969576328478758) (lf 3506487) (lf 3506487))) (node (node (lf 778273) (lf 8043708236831480463376) (lf 778273) (lf 778273)) (node (lf 8634004080183119200394) (lf 963882476215369804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 9002920909869565952008) (lf 16309182643) (lf 16309182643)) (node (lf 3178845) (lf 1044956071775141938) (lf 3178845) (lf 3178845))) (node (node (lf 16040452263) (lf 1080949679992766492) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 111057050353676) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 115454627168268) (lf 8255135803) (lf 8255135803)) (node (lf 963859940119330832) (lf 1098987168514900038) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1138823) (lf 1080953531236483100) (lf 127557442568274) (lf 1138823)) (node (lf 92487031319406406334308386) (lf 927840484519739432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 118211661586583) (lf 81370236518420) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 127553281228820) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154239495) (lf 918841539252813888) (lf 3154239495) (lf 3154239495)) (node (lf 11511056563710617616424) (lf 7600977388355065577518) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 97859890659364) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 1116971880478474256) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 9298276005921082507318) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 909801896485879816) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 9002956955159259398182) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 963856087935942684) (lf 319523) (lf 319523)) (node (lf 120960038027460) (lf 8043744299713359953998) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863588) (lf 127553281097740) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539313) (lf 8117513249515194957880) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483134469) (lf 117660831105064) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 102260219002920) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 15570034724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 1098959680723828756) (lf 974943) (lf 974943))) (node (node (lf 1224988445433233416) (lf 963882483530252364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957843482) (lf 7600878312461798129716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 115455096979538) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 127555697311780) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 810727103401459728) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 8855355995265201438784) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 7305712368694143107080) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 134155988795434) (lf 3342667) (lf 3342667))) (node (node (lf 30239724199943) (lf 9150395794262824747036) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974477) (lf 9150666042126304673878) (lf 1974477) (lf 1974477)) (node (lf 16577781943) (lf 1098976173398310924) (lf 16577781943) (lf 16577781943)) (node (lf 3416479) (lf 891820485607211076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 1080959579020197934) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025301) (lf 1080976068271767592) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398294605) (lf 1098983323579875366) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 828743702544842772) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013707411) (lf 138549404860500) (lf 12013707411) (lf 12013707411)) (node (lf 1581213) (lf 8855355988668131672116) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 15570141279) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 127557442355236) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 8043645186436697161744) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385855918146) (lf 9298122889031309770816) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 7453367386077380771848) (lf 7852679219) (lf 7852679219)) (node (lf 3391829) (lf 891810588660383794) (lf 3391829) (lf 3391829))) (node (node (lf 1333096278779002888) (lf 7600977378459460927516) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 981902380672499858) (lf 1098983321566609416) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641238713) (lf 1098986069003108364) (lf 136905641238713) (lf 136905641238713)) (node (lf 734172510832263184) (lf 1098986069003272260) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 1080983764853276712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 882810542673657912) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 9002956945263654748180) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840616371454885892) (lf 7526974222785304559632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1441187619047669792) (lf 9298239976024551850036) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315742795) (lf 666607514460258312) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 801732000385220646) (lf 3277113) (lf 3277113))) (node (node (lf 188431) (lf 1080943082922999824) (lf 188431) (lf 188431)) (node (lf 51132458688581) (lf 1135019264605585484) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867109) (lf 9002956938666584981512) (lf 68727597867109) (lf 68727597867109)) (node (lf 3318163) (lf 7305793459875714990136) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 9150548916650155622428) (lf 1433745) (lf 1433745)) (node (lf 51133264076821) (lf 6376062988) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980598971) (lf 15569977356) (lf 16980598971) (lf 16980598971)) (node (lf 1116982327450206224) (lf 1044950575827533898) (lf 1116982327450206224) (lf 1116982327450206224)))))) (node (node (node (node (node (lf 90117) (lf 810737553593761820) (lf 1044956073385754698) (lf 90117)) (node (lf 1974417) (lf 837765192095219752) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 134153237331980) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 15570141196) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 1080963977066709046) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515577) (lf 1135043453861691432) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1044956069761875988) (lf 3350935) (lf 3350935))) (node (node (lf 12147925125) (lf 9297861653864642740240) (lf 12147925125) (lf 12147925125)) (node (lf 2105537) (lf 8855301946572114755638) (lf 2105537) (lf 2105537)) (node (lf 16846250187) (lf 666607517547266056) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 828753598149492774) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 9298122862643030704144) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 8855419052257054507084) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329300565) (lf 990866692060708872) (lf 68727329300565) (lf 68727329300565)) (node (lf 3178861) (lf 1044942878038065208) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1335435) (lf 98966985670696) (lf 15570141272) (lf 1335435)) (node (lf 133603213631667) (lf 1116991671687872552) (lf 133603213631667) (lf 133603213631667)) (node (lf 135254360342678) (lf 105014500835364) (lf 135254360342678) (lf 135254360342678)) (node (lf 17249050845) (lf 6789149498030877360148) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892722831) (lf 963875884313002048) (lf 13892722831) (lf 13892722831)) (node (lf 12953526455) (lf 9298086850338686091310) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 127556637941830) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 882803388063301668) (lf 3293461) (lf 3293461))) (node (node (lf 10134659209) (lf 7527055287578597376016) (lf 10134659209) (lf 10134659209)) (node (lf 112163408068740) (lf 918836584202731578) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449731119) (lf 1098953083654012936) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 1099005863568244774) (lf 3342663) (lf 3342663))) (node (node (lf 29139809902597) (lf 7527055294175667142684) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040714443) (lf 9150566958536455831630) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 111055640756236) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 1098979471933505592) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 810743601377476654) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 927847081589604392) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 882810541465698342) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 801722103438393364) (lf 2105591) (lf 2105591))) (node (node (lf 1187983) (lf 981897979403911246) (lf 1187983) (lf 1187983)) (node (lf 1126004372998078618) (lf 7084387492795500675124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 120952655151192) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 945863679390810148) (lf 3260709) (lf 3260709))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 8043708263219759530048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 202318730371180) (lf 1044932979212042248) (lf 202318730371180) (lf 202318730371180)) (node (lf 3359055) (lf 9002839868166017318962) (lf 3359055) (lf 3359055))) (node (node (lf 819750800901554310) (lf 9150404801462079504412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618231379) (lf 12818571352) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515480) (lf 990893079265738764) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 3383707) (lf 1044946177378304068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 837768497676632116) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 981897974504865832) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 12818513962) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 8117450179329202356244) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 1117010368419266646) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671697354908) (lf 8855364995867386429492) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9076870068535266164902) (lf 74769206706184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 15570141220) (lf 3506479) (lf 3506479))) (node (node (lf 10537361557) (lf 918813494458548240) (lf 10537361557) (lf 10537361557)) (node (lf 120410416455883) (lf 9298239982621621616704) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 882780301003620360) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 9002920932959310135346) (lf 3490135) (lf 3490135))) (node (node (lf 10994736881380117200906) (lf 9298077833243826683932) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972369477) (lf 6375637004) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531563521933496) (lf 108858899480588) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 837759150552727568) (lf 1099005865581510724) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 548883) (lf 864776894858919964) (lf 1098989367538319434) (lf 548883)) (node (lf 30240126951443) (lf 963865983540641832) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 81370236141588) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 81366679322644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887797105876965343236) (lf 878307492936286266) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737953558569) (lf 810743596075876398) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 107758515585092) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 1098959680724369428) (lf 3178765) (lf 3178765))) (node (node (lf 3691175943) (lf 837748699420753936) (lf 3691175943) (lf 3691175943)) (node (lf 581699) (lf 9150503894947532996662) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 9002677715489687502856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 882796792335859750) (lf 3408193) (lf 3408193))) (node (node (lf 1564815) (lf 783712100156768284) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 9298239989218691383372) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676543674628493180980) (lf 1098953083654602760) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3285391) (lf 1044943977549709368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 105564055535656) (lf 1099005867192123484) (lf 7158066364012550996100)) (node (lf 8929061900174174208146) (lf 100061195714600) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882133) (lf 107758515421220) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056887) (lf 8117315071340380995604) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 1080969474624847936) (lf 13892706439) (lf 13892706439)) (node (lf 16711622837) (lf 1135002771931168814) (lf 16711622837) (lf 16711622837)) (node (lf 1990851) (lf 111057050468426) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 127555294609444) (lf 3473693) (lf 3473693))) (node (node (lf 101165137297544) (lf 9150368766067990708240) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630279) (lf 1080966172667183162) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 747672312182259720) (lf 16175194287) (lf 16175194287)) (node (lf 3457353) (lf 127555294609450) (lf 3457353) (lf 3457353))) (node (node (lf 10773348927598900822020) (lf 9150368772665060474908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714383) (lf 1080981565829988436) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 828753594659684364) (lf 16712130803) (lf 16712130803)) (node (lf 3473785) (lf 127555697737784) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2617319431) (lf 878307492130979886) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 1080969471201902632) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 909818390569893926) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 117658683621460) (lf 3422724115) (lf 3422724115)) (node (lf 1532085) (lf 864790090139303988) (lf 1532085) (lf 1532085)) (node (lf 7986798663) (lf 7248535640) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 1098986069003108388) (lf 3326247) (lf 3326247))) (node (node (lf 12550627467) (lf 9297978747454954586128) (lf 12550627467) (lf 12550627467)) (node (lf 5973270537) (lf 981890277923520576) (lf 5973270537) (lf 5973270537)) (node (lf 17248952553) (lf 7453313342881852227592) (lf 17248952553) (lf 17248952553)) (node (lf 3539279) (lf 882803389405626418) (lf 3539279) (lf 3539279))) (node (node (lf 8486322024707295297670) (lf 7600923335263932383260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 860285394489851912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259286072) (lf 891820483057057804) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 95668450910254) (lf 8117513256112264724548) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 9740061023700435124228) (lf 107214463991860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407757334) (lf 117653516222504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 860288695843356722) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 1044943975133790228) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190509587) (lf 1117024659922944112) (lf 46731190509587) (lf 46731190509587)) (node (lf 516151) (lf 981883680853753908) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 909801896485683208) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 828753594659717158) (lf 3359031) (lf 3359031))) (node (node (lf 120956816408724) (lf 9298077826646756917264) (lf 120956816408724) (lf 120956816408724)) (node (lf 129206509461643) (lf 8043708269816829296716) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 990889780731117618) (lf 3391835) (lf 3391835))) (node (node (lf 11142328850567594852366) (lf 9150512887853136592924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 107764957872140) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 127556905418764) (lf 8389615723) (lf 8389615723)) (node (lf 927831143100301328) (lf 1044950575559098438) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1204357) (lf 107212853379100) (lf 1098993765584666706) (lf 1204357)) (node (lf 32439284424723) (lf 837768490630152232) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 909808494965243924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227553884) (lf 891794094777729044) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973575) (lf 918839882200645667) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023605) (lf 837765193840148526) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 127556502937668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 127554489204772) (lf 3375377) (lf 3375377))) (node (node (lf 1237127) (lf 79170474672144) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 1135007169977679926) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144652) (lf 828737101985251336) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522881) (lf 1044943976341749798) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 918820090991149084) (lf 4362346513) (lf 4362346513)) (node (lf 14832738507) (lf 1080977167783460942) (lf 14832738507) (lf 14832738507)) (node (lf 139104933028069) (lf 828743699054886924) (lf 139104933028069) (lf 139104933028069)) (node (lf 3457393) (lf 909828287046959160) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 113260637044776) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 1135007169977434152) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 6376063012) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 801722100888190996) (lf 1007727) (lf 1007727))) (node (node (lf 18143082815497) (lf 1135012670153392192) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439015923739) (lf 6863008549512073887796) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 111057922941002) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 891813885987192868) (lf 3408159) (lf 3408159))) (node (node (lf 12349243528) (lf 7084360451406527102992) (lf 12349243528) (lf 12349243528)) (node (lf 56630687948871) (lf 918839882737614912) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 1098953083654062088) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 127556502716458) (lf 3244363) (lf 3244363))) (node (node (lf 56628003282983) (lf 7527082315773431414812) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214353) (lf 1135026961187029076) (lf 13893214353) (lf 13893214353)) (node (lf 16577880279) (lf 882803388063301644) (lf 16577880279) (lf 16577880279)) (node (lf 3219847) (lf 891820484265033796) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79187223900077411688054791) (lf 963865988708352046) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134702322573461) (lf 112155823800360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126020867820175514) (lf 127556167974950) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1958079) (lf 828743701202665492) (lf 1958079) (lf 1958079))) (node (node (lf 5570453523) (lf 131954482479188) (lf 5570453523) (lf 5570453523)) (node (lf 16980074653) (lf 9150449850652492824628) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 127558113550428) (lf 16577798375) (lf 16577798375)) (node (lf 3506473) (lf 127556905418788) (lf 3506473) (lf 3506473))) (node (node (lf 1286173) (lf 7600923328666862616592) (lf 1286173) (lf 1286173)) (node (lf 180325813092360) (lf 8043744292016778559552) (lf 180325813092360) (lf 180325813092360)) (node (lf 1990771) (lf 1044936277746974728) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 9002893911361545863218) (lf 3277139) (lf 3277139))) (node (node (lf 31338833158153) (lf 8855301932278463594524) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361377491) (lf 127556167729160) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 990899676335603724) (lf 136905775456441) (lf 136905775456441)) (node (lf 113260637044803) (lf 990899676335767620) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 2885787659) (lf 1135006073083625524) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 1080981565829988392) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 97862910935090) (lf 16980353243) (lf 16980353243)) (node (lf 2105537) (lf 945837291514511380) (lf 2105537) (lf 2105537))) (node (node (lf 10182836931262867980292) (lf 6420169578360718196752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564855) (lf 9298122882434240004148) (lf 1564855) (lf 1564855)) (node (lf 136355549880548) (lf 74774038544392) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522871) (lf 6789203551122010554406) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 9150512881256066826256) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 981896874993287244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 945830694444744712) (lf 2007157) (lf 2007157)) (node (lf 3244381) (lf 9003001997752602951730) (lf 3244381) (lf 3244381))) (node (node (lf 16040452239) (lf 1116978477548601372) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 115461539381260) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 127557442355212) (lf 16980599027) (lf 16980599027)) (node (lf 963877532305375248) (lf 127556637261894) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1204359) (lf 1116982328255512604) (lf 1098993765584830546) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 98961684070440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 990873288258060308) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599029) (lf 81371108507668) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301985295) (lf 927847087293972544) (lf 5301985295) (lf 5301985295)) (node (lf 94300641436780481776877608) (lf 918829987132964910) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 101158828195876) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 1134986279256391696) (lf 14429642899) (lf 14429642899)) (node (lf 5704884293) (lf 7527136375461634375738) (lf 5704884293) (lf 5704884293)) (node (lf 7584211047) (lf 74772696563720) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 127554489614374) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 1080949679992406044) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 1098959680723648524) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3277173) (lf 9002956965054864048184) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630618117) (lf 131952334995496) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 963872580610506792) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 134148203995172) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 6789203541226405904404) (lf 909407) (lf 909407))) (node (node (lf 1224996691971784716) (lf 1080976071694614604) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550824091) (lf 819754093865517108) (lf 12550824091) (lf 12550824091)) (node (lf 7852564517) (lf 990907373118521426) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 101162317971492) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 7896017190651223769104) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 9150503900445091135552) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723052) (lf 7453286321284087955464) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375437) (lf 7231952437086679138354) (lf 3375437) (lf 3375437))) (node (node (lf 56628540203047) (lf 9297969746852769595420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679505) (lf 9298276023513268551766) (lf 1679505) (lf 1679505)) (node (lf 16577650871) (lf 882806686598234124) (lf 16577650871) (lf 16577650871)) (node (lf 3473789) (lf 9002902928456405270596) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13355786375) (lf 1116988376039227438) (lf 13355786375) (lf 13355786375)) (node (lf 16443154581) (lf 1117004865827602472) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605909) (lf 1098969576328912934) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 138551552344148) (lf 14161191059) (lf 14161191059)) (node (lf 2072769) (lf 9150503893848021368884) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 134155989409908) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 1098993765584617508) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875818004) (lf 8855301925681393827856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99739700883462732043010058) (lf 8855419045659984740416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896979) (lf 7748515291257270468616) (lf 7986896979) (lf 7986896979)) (node (lf 3424597) (lf 1044943977147056178) (lf 3424597) (lf 3424597))) (node (node (lf 32438747488267) (lf 918820091528314908) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 1098953083654496264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185273) (lf 909835981346619404) (lf 141303956185273) (lf 141303956185273)) (node (lf 89619861667856) (lf 1044956072983101508) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 13624369291) (lf 918834390481076278) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 882806688410271800) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 990873288056700948) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 7600761199080276983824) (lf 10537312403) (lf 10537312403)) (node (lf 1441222253865320504) (lf 9298276004821570879540) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742763) (lf 6789068426640514777096) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 9002812839971183280166) (lf 3359035) (lf 3359035))) (node (node (lf 778263) (lf 1116971880478834704) (lf 778263) (lf 778263)) (node (lf 59928551710789) (lf 8043744298613848326220) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 127552476348424) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 7453367412465659838520) (lf 3514795) (lf 3514795))) (node (node (lf 1974447) (lf 9298122869240100470812) (lf 1974447) (lf 1974447)) (node (lf 64327403610181) (lf 120952655151116) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 7248478220) (lf 16846315739) (lf 16846315739)) (node (lf 1134996725959720976) (lf 945866979670638666) (lf 1134996725959720976) (lf 1134996725959720976)))))) (node (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 990902975944425546) (lf 155655)) (node (lf 131954281660560) (lf 864786790262095912) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 134148203995148) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 134155988795404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 42333143965709) (lf 1116992774085738550) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 6715425586424339398702) (lf 35737953558581) (lf 35737953558581)) (node (lf 2105565) (lf 909834883244310596) (lf 2105565) (lf 2105565)) (node (lf 3408135) (lf 9003001981259928535060) (lf 3408135) (lf 3408135))) (node (node (lf 810733704834072708) (lf 783705503087001616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559289) (lf 9150449851752004452406) (lf 17248559289) (lf 17248559289)) (node (lf 137454927306954) (lf 8117233999950018412552) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522875) (lf 9002839861568947552294) (lf 3522875) (lf 3522875))) (node (node (lf 1564827) (lf 9150666003643397701648) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 9150566957436944203852) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727329169461) (lf 9003001974662858768392) (lf 68727329169461) (lf 68727329169461)) (node (lf 3244397) (lf 882806689282687032) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597579) (lf 98960543219752) (lf 134155988795480) (lf 1597579)) (node (lf 6863008549520194945170) (lf 1135006070465789992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254360244374) (lf 6375686180) (lf 135254360244374) (lf 135254360244374)) (node (lf 16980549853) (lf 7231871355800711905300) (lf 16980549853) (lf 16980549853))) (node (node (lf 11745222795) (lf 963877535526600768) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184567) (lf 963865983540953134) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892515) (lf 108858899685446) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 891810587452260388) (lf 3326229) (lf 3326229))) (node (node (lf 12416376981) (lf 7600842263873569800208) (lf 12416376981) (lf 12416376981)) (node (lf 1026932878448541828) (lf 9150503897146556252218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347)) (node (lf 3375433) (lf 1098969576329019430) (lf 3375433) (lf 3375433))) (node (node (lf 10773132748219717271556) (lf 7600842270470639566876) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197967) (lf 9150666037728258162766) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 15569551372) (lf 8121147479) (lf 8121147479)) (node (lf 3408249) (lf 1044956072177795128) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 11363716797751741530132) (lf 105558753935400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139035) (lf 882796792805621798) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 1044932980017348628) (lf 2105583) (lf 2105583))) (node (node (lf 1187977) (lf 1080977171206242382) (lf 1187977) (lf 1187977)) (node (lf 12953542837) (lf 9150422829054728552500) (lf 12953542837) (lf 12953542837)) (node (lf 134155989721284) (lf 15570821208) (lf 134155989721284) (lf 134155989721284)) (node (lf 3309861) (lf 107758045659172) (lf 3309861) (lf 3309861))) (node (node (lf 14698127515) (lf 7600878292670588829712) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 8855365002464456196160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 9002812823478508863496) (lf 16175194345) (lf 16175194345)) (node (lf 3408207) (lf 7305793456577180106802) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981531652258) (lf 7527109337371195686940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026200147) (lf 74773166129160) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710259515448) (lf 127555697311756) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3408255) (lf 909834884116725828) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 864790095440904244) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258023) (lf 1080977167783411752) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556749) (lf 120952655151146) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 1044942875622146068) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 9150512901047276126260) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 747672307484426248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 134155988795428) (lf 3162419) (lf 3162419))) (node (node (lf 121506572230805) (lf 7896125277042280857616) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410282221707) (lf 9298276011418640646208) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 9002893888271801679880) (lf 16443662547) (lf 16443662547)) (node (lf 3211609) (lf 945853784188928050) (lf 3211609) (lf 3211609))) (node (node (lf 1433647) (lf 927827290783072284) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 105014500835340) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315186360) (lf 945866977925742604) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 864780748316999696) (lf 1098986069003436100) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 990907372917162066) (lf 77978150488493595035746308)) (node (lf 63225610018867) (lf 1080959575597105192) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106587207) (lf 882810540257738772) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 801722100888141844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887797112474035109892) (lf 927843788759089210) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524816023607) (lf 9150395804158429397038) (lf 66524816023607) (lf 66524816023607)) (node (lf 843843) (lf 990899682979577924) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 801731996492808228) (lf 3244301) (lf 3244301))) (node (node (lf 5838659591) (lf 864770297587630096) (lf 5838659591) (lf 5838659591)) (node (lf 614467) (lf 963870381587464246) (lf 614467) (lf 614467)) (node (lf 62129722662989) (lf 747672307484622856) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440961) (lf 1044942876830105638) (lf 3440961) (lf 3440961))) (node (node (lf 104463940632718) (lf 810733698323644444) (lf 104463940632718) (lf 104463940632718)) (node (lf 12249052438445024641036) (lf 9298276018015710412876) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 112434676557187076642734132) (lf 81366276538380) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3375473) (lf 909828285704781880) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 105557613084712) (lf 1098999263142969436) (lf 1089541)) (node (lf 8929061901273685835922) (lf 963870381587218472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 111057050353700) (lf 8120901719) (lf 8120901719)) (node (lf 1056879) (lf 1044926382947483668) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 1080971125838446656) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 9298122879135705120814) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 990902975072010314) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 97863783039012) (lf 3490077) (lf 3490077))) (node (node (lf 10067542152) (lf 9297942718657935556624) (lf 10067542152) (lf 10067542152)) (node (lf 5839118407) (lf 1135009369000935482) (lf 5839118407) (lf 5839118407)) (node (lf 16040943823) (lf 9002758780282980319240) (lf 16040943823) (lf 16040943823)) (node (lf 3490121) (lf 1098976173398310954) (lf 3490121) (lf 3490121))) (node (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 1117010363385823316) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130791) (lf 127554489204748) (lf 16712130791) (lf 16712130791)) (node (lf 3506553) (lf 1099005864776204344) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 1116998268757737512) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126020867820241098) (lf 945860936248999974) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 5570207763) (lf 117660831105108) (lf 5570207763) (lf 5570207763)) (node (lf 16980074677) (lf 7896071253637961613364) (lf 16980074677) (lf 16980074677)) (node (lf 7986798631) (lf 134153237332056) (lf 7986798631) (lf 7986798631)) (node (lf 3375401) (lf 108857557303332) (lf 3375401) (lf 3375401))) (node (node (lf 14698111115) (lf 7084387473004291375120) (lf 14698111115) (lf 14698111115)) (node (lf 5973254153) (lf 1080969471202066496) (lf 5973254153) (lf 5973254153)) (node (lf 17248952553) (lf 7748461248061741924360) (lf 17248952553) (lf 17248952553)) (node (lf 3162451) (lf 8117450195821876772914) (lf 3162451) (lf 3162451))) (node (node (lf 31338833174565) (lf 864776895999770652) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710125068344) (lf 909834881834975244) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 100066497421366) (lf 1044950575424880708) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 9731907719) (lf 963869287243235380) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957927) (lf 131948912214056) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788973043788) (lf 882810542271004722) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105593) (lf 9002902902068126203924) (lf 2105593) (lf 2105593))) (node (node (lf 29139004465157) (lf 1135039058432458864) (lf 29139004465157) (lf 29139004465157)) (node (lf 516143) (lf 1080962874132299828) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 74772696367112) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 909818389160345638) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 927820693713305616) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 9150512914241415659596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 1044946173351772168) (lf 16846315731) (lf 16846315731)) (node (lf 3490139) (lf 127555294920754) (lf 3490139) (lf 3490139))) (node (node (lf 11142328850567594819598) (lf 963856087936303132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 107758515421196) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 111057922768908) (lf 8389615707) (lf 8389615707)) (node (lf 89619862028304) (lf 127556637098054) (lf 89619862028304) (lf 89619862028304))))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1044956073922625618) (lf 1335429)) (node (lf 63225878470707) (lf 864790088797028392) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215052822) (lf 945837291984273428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675347548) (lf 945837291111481364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3154255887) (lf 918839888039215168) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 7527136368864564609070) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 107764958199876) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 91266713174052) (lf 3408145) (lf 3408145))) (node (node (lf 1499287) (lf 963849490866176016) (lf 1499287) (lf 1499287)) (node (lf 1663171) (lf 9150548930943806783542) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590604) (lf 882780298319003656) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 945847187119161382) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 927827290380107804) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 1117005965339295822) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028021) (lf 882786895388639244) (lf 139104933028021) (lf 139104933028021)) (node (lf 3482023) (lf 9002920936257845018680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 10939433000) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 864793387331960872) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 120952655151140) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 828743699055067156) (lf 1007711) (lf 1007711))) (node (node (lf 10035172900632860393480) (lf 1135014321366990912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 67623924949035) (lf 7084369478396991160372) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 1098989367538212938) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 909828284765110308) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 7527082309176361648144) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 7896125303430559924288) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040714415) (lf 6789203534629336137736) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 127556636950570) (lf 3260747) (lf 3260747))) (node (node (lf 30239321546759) (lf 810733700471226396) (lf 30239321546759) (lf 30239321546759)) (node (lf 1974479) (lf 1117024657037197396) (lf 1974479) (lf 1974479)) (node (lf 16577880247) (lf 891810587452260364) (lf 16577880247) (lf 16577880247)) (node (lf 3375485) (lf 8117459212916736180292) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 963877534318641198) (lf 9597689991) (lf 9597689991)) (node (lf 12416622741) (lf 963882476215304232) (lf 12416622741) (lf 12416622741)) (node (lf 1126020317460381850) (lf 127554489671718) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058960071049406) (lf 8117396136133673811988) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10134659219) (lf 136350381572180) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 9298023803242437673012) (lf 1581237) (lf 1581237)) (node (lf 15638257863) (lf 120953527591004) (lf 15638257863) (lf 15638257863)) (node (lf 3522857) (lf 111057922768932) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 864770298930003984) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 8855401031261475225664) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 828737105475076104) (lf 7986913395) (lf 7986913395)) (node (lf 3293523) (lf 7453376416366379712562) (lf 3293523) (lf 3293523))) (node (node (lf 1333088032240467976) (lf 9150449837458353291292) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 133605361344659) (lf 127552476405768) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283625) (lf 127556502716428) (lf 141303956283625) (lf 141303956283625)) (node (lf 10939433027) (lf 127556502880324) (lf 10939433027) (lf 10939433027)))) (node (node (node (lf 5033271307) (lf 837769597188259894) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 1117010363385823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 990889780932476978) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 1044950572203655188) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 6641530507245635469328) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 9150566944242804670516) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 1098953083653816328) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 7231925408891845099558) (lf 3178809) (lf 3178809))) (node (node (lf 221199) (lf 9298086833846011674640) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1080976068271833164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 8117513223126915891208) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277149) (lf 1099005864373551154) (lf 3277149) (lf 3277149))) (node (node (lf 1071961176664227982) (lf 1134992876326518812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 115455096930316) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599019) (lf 1098993765584617484) (lf 16980599019) (lf 16980599019)) (node (lf 981874338628845584) (lf 1099005865715728454) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 127558113525848) (lf 1335431)) (node (lf 102816619602099) (lf 963869282075574312) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 127556167827476) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599005) (lf 1098959680723779604) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956875) (lf 927848738507571264) (lf 9731956875) (lf 9731956875)) (node (lf 11511308769138242388008) (lf 9150503890549486485550) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 15569600548) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 6641611572038928285712) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 864793388674187322) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211023) (lf 990866690986508296) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 1098969576328855590) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 1116978477548240924) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 9150548944137946316878) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498612) (lf 91262015537164) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3309941) (lf 990893079266000952) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483200005) (lf 136350381572136) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 1080966172666970152) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 105014500868134) (lf 138003542139091) (lf 138003542139091)) (node (lf 909375) (lf 7231925398996240449556) (lf 909375) (lf 909375))) (node (node (lf 1224996691971784712) (lf 1117004868713644108) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16845856947) (lf 8855256909476329340980) (lf 16845856947) (lf 16845856947)) (node (lf 6778560549) (lf 127557443248210) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1098979471933243428) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 8855247882485865283600) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 9298077853035035983936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 202317723713644) (lf 7748434226463977652232) (lf 202317723713644) (lf 202317723713644)) (node (lf 3391821) (lf 828760193877082162) (lf 3391821) (lf 3391821))) (node (node (lf 56628003266567) (lf 7084369465202851627036) (lf 56628003266567) (lf 56628003266567)) (node (lf 1974417) (lf 9150666044325327929434) (lf 1974417) (lf 1974417)) (node (lf 9150697582724241866934) (lf 909828284765110284) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506557) (lf 7748542345840383574084) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 1135002774548742190) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 1135019264605519912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 107764957872170) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 7453367392674450538516) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013723795) (lf 981902379597906006) (lf 12013723795) (lf 12013723795)) (node (lf 1482909) (lf 9298077846437966217268) (lf 1482909) (lf 1482909)) (node (lf 16577781959) (lf 134155988795487) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 15569977380) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875817996) (lf 9150449830861283524624) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291179273090748661770) (lf 9150566950839874437184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896947) (lf 882780299661443080) (lf 7986896947) (lf 7986896947)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063))) (node (node (lf 58827831894059) (lf 7896125283639350624284) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 105013292728332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284712) (lf 945864778902454284) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 783715955024183312) (lf 990899677409542212) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 111061010333835) (lf 100066497560630) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651925142) (lf 1135026961187029032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763637916) (lf 105015709204536) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3285391) (lf 127553281654804) (lf 3285391) (lf 3285391))) (node (node (lf 12147925139) (lf 7895909104260166680592) (lf 12147925139) (lf 12147925139)) (node (lf 11806492703664705568800) (lf 7527136373262611120182) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 7231790284410349322248) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 7231952430489609371686) (lf 3391803) (lf 3391803))) (node (node (lf 778255) (lf 1134986279256752144) (lf 778255) (lf 778255)) (node (lf 42336231399437) (lf 8855401037858544992332) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 74774039166984) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162467) (lf 7748515317645549535288) (lf 3162467) (lf 3162467))) (node (node (lf 16174817455) (lf 9298140883638609985564) (lf 16174817455) (lf 16174817455)) (node (lf 48933972254741) (lf 15570821132) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 134148203937804) (lf 16846315707) (lf 16846315707)) (node (lf 89620666974236) (lf 127556905533514) (lf 89620666974236) (lf 89620666974236)))))) (node (node (node (node (node (lf 548871) (lf 837759151358033948) (lf 127556905697354) (lf 548871)) (node (lf 1466419) (lf 918829986595848232) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 81370236092436) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 134148204101644) (lf 2072701) (lf 2072701))) (node (node (lf 42333143932933) (lf 1135007172595253302) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772813353) (lf 7527082325669036064814) (lf 31339772813353) (lf 31339772813353)) (node (lf 2097372) (lf 945863686705791044) (lf 2097372) (lf 2097372)) (node (lf 3211529) (lf 127553281818644) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 810727101253877776) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9298023804341949300790) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 1044916486537379848) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 9298239956233342550032) (lf 1237135) (lf 1237135)) (node (lf 51132458639373) (lf 9298140910026889052236) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582258228) (lf 127552476512264) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3260781) (lf 9002893914660080746552) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1335443) (lf 100066497314856) (lf 134148204101720) (lf 1335443)) (node (lf 8929061901273753084066) (lf 864791188308672552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108003719927611542) (lf 105015708942372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975708) (lf 7453232284685629177876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 981890282822516800) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 1080959575597416494) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 1098987168514957382) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 945853783786012708) (lf 3375389) (lf 3375389))) (node (node (lf 12416376969) (lf 783705505637187600) (lf 12416376969) (lf 12416376969)) (node (lf 125357547602052) (lf 963872580610719802) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194343) (lf 747672310840082440) (lf 16175194343) (lf 16175194343)) (node (lf 3408201) (lf 828760191729549354) (lf 3408201) (lf 3408201))) (node (node (lf 10773348921001831055364) (lf 783712102706954268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714439) (lf 9298239990318203011150) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7248052236) (lf 8121147447) (lf 8121147447)) (node (lf 3424633) (lf 990893080339775544) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 837765199141748782) (lf 13221666949) (lf 13221666949)) (node (lf 11363716797751741415444) (lf 963875879145439272) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003407855819) (lf 891817740720455718) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 801722104780570644) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 1117005968225271886) (lf 1204243) (lf 1204243)) (node (lf 1581243) (lf 7527136372163099492404) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 15570034776) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 127556502716452) (lf 3326245) (lf 3326245))) (node (node (lf 12550627475) (lf 819734302656217104) (lf 12550627475) (lf 12550627475)) (node (lf 5973270597) (lf 9150512907644345892928) (lf 5973270597) (lf 5973270597)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345)) (node (lf 3440975) (lf 7453367409167124955186) (lf 3440975) (lf 3440975))) (node (node (lf 1035923583015338118) (lf 837755298235498524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033483997203) (lf 105012487553032) (lf 50033483997203) (lf 50033483997203)) (node (lf 113643749955258445950812216) (lf 101162317971468) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3506559) (lf 9002920942854914785348) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 927840490224205876) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1117005965339246632) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995575837) (lf 15570821162) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 882786898073387028) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220629) (lf 1080983768276009050) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 9298086853637220974644) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 828737101985054728) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 134148204101668) (lf 3326259) (lf 3326259))) (node (node (lf 14832345243) (lf 8043699229632225706000) (lf 14832345243) (lf 14832345243)) (node (lf 129207314800843) (lf 927853679062138956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 1044943974328483848) (lf 16443662515) (lf 16443662515)) (node (lf 3277145) (lf 1044950574216921138) (lf 3277145) (lf 3277145))) (node (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 105015708942348) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180968632) (lf 111056580591628) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 878307490117713936) (lf 1044946177512521798) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 127557442404434) (lf 1106053)) (node (lf 32439150206995) (lf 1116988373152940072) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426915254355) (lf 882786897200971796) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025499227619436) (lf 828743699055018004) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1171471) (lf 102265520816186) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 9297969756748374245422) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 918813493921382416) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 1080963973643927606) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 74769609555976) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 9002893904764476096550) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 819740897712603164) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601153036) (lf 963883575726997582) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104933028083) (lf 747678904554258444) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408241) (lf 8117477220718175928376) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 107215269134376) (lf 134155988795500) (lf 872488965)) (node (lf 1482805) (lf 1080963973643681832) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 115455096930340) (lf 8120901717) (lf 8120901717)) (node (lf 1056863) (lf 747678909252026388) (lf 1056863) (lf 1056863))) (node (node (lf 7600842263877932630150) (lf 1116998271643877440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116998273120780468) (lf 9150666020136072118318) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8929278100447367282850) (lf 127556906377290) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1098976173398310948) (lf 3522845) (lf 3522845))) (node (node (lf 12349259924) (lf 6715425569931664982032) (lf 12349259924) (lf 12349259924)) (node (lf 6912860231) (lf 9150566947541339553850) (lf 6912860231) (lf 6912860231)) (node (lf 16040943791) (lf 828737101985300488) (lf 16040943791) (lf 16040943791)) (node (lf 3539273) (lf 101160975794218) (lf 3539273) (lf 3539273))) (node (node (lf 30239724216359) (lf 6715425576528734748700) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695949) (lf 1135024762163740756) (lf 1695949) (lf 1695949)) (node (lf 16712130775) (lf 1098969576328445964) (lf 16712130775) (lf 16712130775)) (node (lf 3539321) (lf 1098979471933669432) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617434119) (lf 95668451049518) (lf 2617434119) (lf 2617434119)) (node (lf 12148170901) (lf 1135012667535654952) (lf 12148170901) (lf 12148170901)) (node (lf 990912328639266970) (lf 105014501244966) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663))) (node (node (lf 3422740499) (lf 119859854393428) (lf 3422740499) (lf 3422740499)) (node (lf 1532061) (lf 8043645206227906461748) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 134148203995224) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 127556636950564) (lf 3424553) (lf 3424553))) (node (node (lf 14698373275) (lf 837748701165731856) (lf 14698373275) (lf 14698373275)) (node (lf 180324605132808) (lf 1116998268757901376) (lf 180324605132808) (lf 180324605132808)) (node (lf 1974505) (lf 828737104132898824) (lf 1974505) (lf 1974505)) (node (lf 3195219) (lf 1044942877635412018) (lf 3195219) (lf 3195219))) (node (node (lf 22542605918217) (lf 7896071240443822080028) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 909801897895477256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554793) (lf 945863679390810124) (lf 136905775554793) (lf 136905775554793)) (node (lf 107215269134371) (lf 945863681135755332) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 79174032212100) (lf 981883685752750132) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 136347495596072) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839352759550854397980) (lf 882803389875388466) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249018049) (lf 1044946174157078548) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801187861) (lf 1135043456478969976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581247) (lf 1116991671688134708) (lf 1581247) (lf 1581247)) (node (lf 136355080093924) (lf 990866690986311688) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473719) (lf 127554489237542) (lf 3473719) (lf 3473719))) (node (node (lf 270351) (lf 7896134284241535614992) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 9298086866831360507980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 909801898767892488) (lf 16846315699) (lf 16846315699)) (node (lf 3539291) (lf 1098976173398622258) (lf 3539291) (lf 3539291))) (node (node (lf 11745419407) (lf 981870486714220572) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 108858027065356) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 1098989367538040844) (lf 8389615675) (lf 8389615675)) (node (lf 107212048072720) (lf 108858899628102) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1597573) (lf 981874339434151964) (lf 9003002015344788996178) (lf 1597573)) (node (lf 63225878437907) (lf 918833285130780712) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 105013293285396) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824900700) (lf 81369766330388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5301739535) (lf 918839882200670272) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023593) (lf 864786791604420654) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 107759388057668) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 1098969576328445988) (lf 3440913) (lf 3440913))) (node (node (lf 1761431) (lf 1080943082922639376) (lf 1761431) (lf 1761431)) (node (lf 1728707) (lf 9150666024534118629430) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1044950573411614758) (lf 3178821) (lf 3178821))) (node (node (lf 303139) (lf 85767544438812) (lf 303139) (lf 303139)) (node (lf 14832738501) (lf 1135020364117213262) (lf 14832738501) (lf 14832738501)) (node (lf 136905641205941) (lf 81369766199308) (lf 136905641205941) (lf 136905641205941)) (node (lf 3506545) (lf 945857082723811384) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 117658683621416) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 927843783054671912) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 15570821156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 127553281277972) (lf 974959) (lf 974959))) (node (node (lf 10035172900632860393480) (lf 112163272949836) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 7527091336166825705524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 115461539430482) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 101160975794212) (lf 3473695) (lf 3473695))) (node (node (lf 1946378259) (lf 7600869285471334072336) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 8043699256020504772672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 7231925392399170682888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 127557442355242) (lf 3293515) (lf 3293515))) (node (node (lf 56628540153895) (lf 8855247889082935050268) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695889) (lf 1135039055815114836) (lf 1695889) (lf 1695889)) (node (lf 16577781975) (lf 127555294609420) (lf 16577781975) (lf 16577781975)) (node (lf 3391869) (lf 1044943978355015748) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 981880387217866798) (lf 10134560903) (lf 10134560903)) (node (lf 16443187381) (lf 981896874993221672) (lf 16443187381) (lf 16443187381)) (node (lf 1810525) (lf 105014501408806) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 1044936278552281108) (lf 2105473) (lf 2105473))) (node (node (lf 10403094675) (lf 136352529055828) (lf 10403094675) (lf 10403094675)) (node (lf 16980123829) (lf 918833285667848244) (lf 16980123829) (lf 16980123829)) (node (lf 15638257831) (lf 15570821228) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 115454627168292) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 7896071233846752313360) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 9150548936441364922432) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 9002839845076273135624) (lf 7852679251) (lf 7852679251)) (node (lf 3342675) (lf 7748524321546269409330) (lf 3342675) (lf 3342675))) (node (node (lf 1333096278779019272) (lf 9298023790048298139676) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1089990970954113218) (lf 74774039224328) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283577) (lf 107759387836428) (lf 141303956283577) (lf 141303956283577)) (node (lf 131952334995523) (lf 107759388000324) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 1135024762163740712) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 127556168073266) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 945837292856688660) (lf 3187075) (lf 3187075))) (node (node (lf 10182981059645083369476) (lf 7084252365015470014480) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 9150666023434607001652) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 666607514057605128) (lf 7449976939) (lf 7449976939)) (node (lf 3211577) (lf 1044932981225308198) (lf 3211577) (lf 3211577))) (node (node (lf 778267) (lf 963849490866536464) (lf 778267) (lf 778267)) (node (lf 1679437) (lf 1117004865827668044) (lf 1679437) (lf 1679437)) (node (lf 66528306159669) (lf 1044950571398348808) (lf 66528306159669) (lf 66528306159669)) (node (lf 3342685) (lf 1098976173398786098) (lf 3342685) (lf 3342685))) (node (node (lf 1581231) (lf 8043744272225569259548) (lf 1581231) (lf 1581231)) (node (lf 64327672078421) (lf 12818513932) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599003) (lf 120952453791756) (lf 16980599003) (lf 16980599003)) (node (lf 1080953530431176720) (lf 8117513259410799607882) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1597575) (lf 1134992876326379548) (lf 120953527566424) (lf 1597575)) (node (lf 133602945179827) (lf 981883680853491752) (lf 133602945179827) (lf 133602945179827)) (node (lf 135254360342726) (lf 127553281712148) (lf 135254360342726) (lf 135254360342726)) (node (lf 141304224719069) (lf 747678904822841364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956871) (lf 105564055699520) (lf 9731956871) (lf 9731956871)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 134148203560996) (lf 3178773) (lf 3178773))) (node (node (lf 14429642887) (lf 6715398548333900709904) (lf 14429642887) (lf 14429642887)) (node (lf 125907840311429) (lf 7896071256936496496698) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584210991) (lf 127552475922440) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 1044956070969835558) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 1134992876326158364) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 9298122896727891165262) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135041812513980596) (lf 101158828146700) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3342709) (lf 127555697573944) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630683653) (lf 138549404860456) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 1116994970222805032) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 860285396503117862) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 7305712375291212873748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971768328) (lf 113262784577614) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16845856923) (lf 9150404814656219037748) (lf 16845856923) (lf 16845856923)) (node (lf 16443580645) (lf 127557442461778) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 891820483057057828) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 9150395787665754980368) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 927847081992372288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1657395039200723052) (lf 801715506368626696) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440973) (lf 1044936280565547058) (lf 3440973) (lf 3440973))) (node (node (lf 88859811120682653817520134) (lf 7527091322972686172188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955221430416) (lf 9298276037806919712880) (lf 131955221430416) (lf 131955221430416)) (node (lf 2039929) (lf 945857082320945164) (lf 2039929) (lf 2039929)) (node (lf 3539325) (lf 909834882774548548) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355835527) (lf 819754099167117364) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 113255335444520) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 107758515421226) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161207443) (lf 1080981571400237142) (lf 14161207443) (lf 14161207443)) (node (lf 2072757) (lf 927840484922605620) (lf 2072757) (lf 2072757)) (node (lf 16577781927) (lf 134148204101727) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 134148203937828) (lf 3440943) (lf 3440943))) (node (node (lf 10478164980977407000588) (lf 9298023783451228373008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291233316286277107722) (lf 9298140903429819285568) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347)) (node (lf 3408215) (lf 909824987169898546) (lf 3408215) (lf 3408215))) (node (node (lf 10994736881380318601250) (lf 8855355975473992138780) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 81370235961356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 108857557303308) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 810737552788455440) (lf 9003002007648207601732) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 15944059559947) (lf 107214598209590) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651826838) (lf 1117024657037197352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 127556168122424) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 81371108933652) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 8855139796094808195088) (lf 10537312389) (lf 10537312389)) (node (lf 1441222253865320480) (lf 864791189650931766) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 7305577260705321746440) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 828753596807315494) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572614215221262) (lf 8043744265628499492880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 9150548943038434689100) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528306044981) (lf 1098953083654438920) (lf 66528306044981) (lf 66528306044981)) (node (lf 3309923) (lf 882806687940509752) (lf 3309923) (lf 3309923))) (node (node (lf 1581201) (lf 9150666010240467468316) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 15570034700) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 127558113525772) (lf 16846250203) (lf 16846250203)) (node (lf 85766403588124) (lf 111057922883658) (lf 85766403588124) (lf 85766403588124)))))))
set_option maxRecDepth 524288 in
private def p27775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fc87050b58ae242d283bc30920ed06ae25b81aaa247016c847509985d24262192c311064944862609046a23f011c19141f585ea07d2190c31106410dd618a837486df0c541b7436d862a0db22d0c1a10b4109ee179827a84ff0bcc13f428185e60a021ebc31707ad0b0e17882c28393067c0e441c5833e07120e5c19f039508960d082248453068411443df862e0f7a1ecc31707b1070e0cf81c286870c4c1a1427985e609e213ec2f304f908b60d0822c844f0684113422b834208aa1a2c31306890d061898340867b0c4c19e433f86260cfa1b8c31506e10dce18a837287bb0c5c1ee4f93862a3e4a887c2a7221d422e0d0908aa10f0bcc8435063833e418a0e3c4e1038d1ace359817ea23b4434718911b9e3a0ff4787511982c60632367c7a90d9d445e08b90ff02591d8e3bd87628ddb1ea437651158b121c743ce51138152029401551118946007c854510f85e616c408a827c9cbf443c1f283ff07f6397a887d10f07e60fbc730510f9ce6101c7e443db862e0f6a886d10d1e16101c714510d87fe0fec712510b8322442609c815a8d5f1c543574527827a17c41e18436864f011419345258a4e1494257510785e6045413c47a78f521e9a882cb4d16aa0f0c5ad4def86f60e246f751039cd23f641f38fd0a203190c324862687b715c41ed50ffa07643e42db842487b703941ed46db8e0e1b6a87ec0db07b943ee87b90f980b2072287bc4df09b6195210dc19d0435425e18b80db07b5199e3339096a1eb0c5c1ed46898ef21a22879c11504fd43c618984d50681416e0cf84d703891b7682d86dca1df02540f64683899a15741328493037e1a0c3c050ed8cb215f43084feda1da37b2700c5330a5e12ba6f6c19b00e6078a6f4cfd506923fb26ebcde91bae374c1bd8e009baf37a46f683791bad37b61bf8de99bda37a41c28dcca1db415c34550eb8c9219042f250e98cb61842873c11708453f761c0837d1fb9439601d90dea1c7060409650e1833601dc0f150df896a0c72340c389096a13ec184819b00e600ec0f1868106391c763bc871ca1bb060409850db819a00f412183f320e6436683680f68d471de435150d78a9a151c32a50d58342044c06e81c9094208a2869c71f0d4b1c1c35250d1870a0e1c6794d759aea10141f68d789aeb35d41f98d84a19f127c2508604a077138481d50cd81de056a865c51f05da02540f550c98c26431e29f87b70f721e3a862c65d05f9430e25b84fb033601cc0d581e120ae1af234fc55907fe032c07b821b0dca1a7a860c5f30cca195285fc5d30bb6195285ec3ff01ed42ee0fa8079015a0dc285cc07703c11b963d886e4a16f42dc25d84b71fc942de76484b31d9542d607283de84d30bac13441c7833e01940f881c6a1671c24858c7c30db91aa63dc86a8a15f045c098509d8b4e4272856c5412157416c3a145f38bea17cc25750a9833e071a81dc19f207517ee281837106da008c2fd84aea14f12fc2ec84eaa14b05d405d50a3827610e2850c51f0a81427e28f81af03d9427617581af0a3e07b40bc826aa13704541518130a13317c409e82b6a12f149432a509585e2180c32a4325808e0c92845c57101ca08a2343c4932116145233bc6bf0f661a1a2f3cf9f09823dfc25f8fa10cee37022f1c5e70c86178a849c6d70d814246305838b0a29423e24d849506814236249908b8f061ec43be50898c1610142c541ab832e00e40d5507f89f2144a3c2c4fb0a251cc638c86d78f421e12340d07f0dad19f633e879b0b1519de75b80391f46065c258849d09320c2418c8389098a1a04844907303563cf4729822f01b208ac1588f2f00e613ec0f186d70cee1c5c3c1831d0b0a1452340c389061212c424d84990d7a1b1433b86810e621c7418e907708020fbc7298f9d1f2e036c1ee843308763e3403a84f906bd42260ce84b1097e3adc7d182390355421e2dd812104f94216062806ea107065c0d550818e6241fe3d88716a0fb0064008806ea0f71cc43d886bca0f3048c0c65077897200fc203831ca0eb0fcc06680f8a0e712ec12181aaa0e316ec0908422a0df03e4836c6c30d431e2c350506b8e621ec434550698b9e175432a50678b961bac3e187a2a0cb17dc228506389ae09cc03081c8a0c313e41bf851481ab035c06a818ca0bf14d41d650378342094c81b46cb822a0a7c09546838d061b2a82ec63f0a821f0482dc7c30f1941663d8873086530c4419447218cee1c8282bc7b10dad0c8e1888322a0ab045c0c647538cfa1d4a824c7330f421d4239bc7370db1411601a8033005e00b48229048a0a71454828c7310f621e0a827c65b0a8141362a784eca097036408247378d021cda824cda1208f0c4419350459b4213046d246c98f621b22821c0db02091a663ca8698823b047408c802aa083044c088802aa07f0514228503d812a02f281dc06503910bfe17382fe8b43092c06c82288b37168424c859a946340ec1498285052228c281dd03b160a0a1c526503b85120a545135039a0720f841fa8f7ca0733dfc1f48f96a06f03642b38228a06b04540984f93828205141b94f7ba06a3e4c1c48f7aa06b0e0c1be8f84834f065c0d3503381b200ac255822aa0630174030818ca03f407c818802f00663632818d01f19ee00e4670501f806200dc01e8ce29bef37dc6fd8387203d37de1c483851bed) (q (ReplayFast.packedGroup 6 0x46a606c8224a34f048421251a5822e1092379c6f30c7d113e18b8315089d468e2d48268a3430d940a68452a2bf457c3a34b2f8bde17b459750ef817a43bc0ad519f8d5a1c0a89cc1390bde44e40ae519d811604de348871e81d303a409b519b8086015c0155199808a0c8a8cbc4dd0685465608a812ea32712fc2ce51918f2614f28c7c0d32189463617f918b82ba46263568710a30f025c05d51858a7208128b6c50f22d9460e09f814100551cbe34e872ea17301a429e90b9017d460634c86b48e8b1dac3a2517f80d243ca8bec4c30b3945ee195839ea2f314543488788a2ef0d5c3a1839ca2eb16cc32a517386ae45c6291839c8ad715ac32a41eb8a4607aa8b7c6750d7a420a8b6c0950a3e42ea8b5c72906a145a604a80ba857304e42f782b8a2cf19748b2c2ff0c26458e3c5870aa2c303fc07d802aa2bf1d8420a51498cc645228aec1752295456e363871ea2b342c43495157830e04aa2f8c5f106ae10e28aac11d04fd454e04d839ea2a3180c22a4137826e056a8a7c11504f9453604a914b85fe2bd405d5149a282432429f513d8a1e196c235813b0bda0d5c309913d087144e63098afb8d5e1efa57bc06921392b960c3812c95b7135c546c05921510306060867115192b4e26b90a8958b2bd417f4abf8cba0bfa511c51d073924fe03480bc818303045468657144619cc49f8ad2937313841a1493f87760ebc49f8ae5032601a489c47998276118c2f6843881832b6c546865715ee19a43398afb15a6143c060893f03260bfc385870f0f161e4c29f8633158a184a060ca2315ee2a3432b864715b619a433989b915a62bec287853d0f321c4c17d828305162afc08a9035025e030488c513d8e5a1ef24dccad315f6143c4dc846b22821c2c89e870ea28f12dc8a2c1ab2287424c28a4543829e180c229453d8a8618b429e5141832244fa89ec78b0f2644f289fc66305fd44f630986330a7d44ee0c986632273025c17f9137817a2bd634d8710951b2a341708af4a26b045415751338f261502881c13902b92bd64dc8aef151a288c881893f15ea121a898c32d073d2bd60c7847708e62b6c57a9129810a04ec0ae86ab0d3201a405f5103951a0ef457b82db15a60644331910305fe43263898798951b2a34577c457090d2b162328aee951b2a348948a2315a60b3c5628afb0bde1974864893f00d2064c17f87110e161a6c396878b0c2644c424350c9a1922bea898c47508f22bd456d813d08720e0c05f512f865a0d42864c3bb21922b6a895c05700dd44a616c8a8d93722bec5118a8d15a619740c882ff0e221c3c34d87932252440c895893ea25b04ec2f683c3086d44ae05e80bf012e021457283af15b544a60349103127d449e28e8540951b288c57d89b903fe24fc0c7806903ee08045468af7012a196c8509125a17202f288bc0970a3a0cb405e839f0e861a4a881c20303f22bdc8508a8ca1ff148c0f650fb89ae43e236ac6d50f3143ce05e90b90a8143be34c86aaa1cb1d4c38d50df8bda10da864c3bd076e2bdc572865b0a1e147486450db830e04c286ac6db0d71015e02a80570319431600686b6a14b42940ae50bd82fe1df285dc0bb0a7e42e634e8798a14717b43bc509d812e02f2848c0e50ae208aa844c00f00360412839c6110966184a81ec19f222d40ce17990f28d070664341469f833e43ea0cec19d0d3d3f7618a90ba8f930a3c84e47c7833e43fa3e2ce5f22051f0e01890bc8f8312cc84447b9896642423dbc1a12065149e23f85268f670e0c7ee4667871243922fac5f50ccd1ec617690ee8f53045486a47a185ce43123cdc19721b51e5618490de8ef713fc85c477988fe428a3b6c03d20e517ee18a85fa834b065c0d241eb85da07aa0efc19b03bd078e0cd81e283c3066c0f04361861a0d8238ac193207909ae175826a837f06640df41ed85da07b21aec30d06b906a60cb81a88433067410c42fd85ce0bf217dc2e705f50be617382f8863b0c2418e43cd861e0f3219bc30b066d0f2618783c887a30c3c1e843cb861e0f2a21cc47f08710e76241839c8d631c5435847138e2a1c4a382c7150e091bce38a86f28dab1c5436a469d8e2a1a720bfc77b02fd1ab63bd86ac8e931dec3a4472d8ef61db234dc77b0d351c1e3bd872c8d8f1c1c36346918e0e1a42373c7070dcd00363bc800c8d1f1de434747558ef21d523c9c7950f251cae3ca872a8dc31e5437046d18f2a1b423adc7a90eb51ba63d486e88ec31ea43b047298f521ca23c5c7b90f6d1dae3dc876a8eb31ee43ac473d8f721cf237ec7b90df91aee3e186ba8cff1f0c33f47698f861da23aec7c30eb91d0e3e187428df71f0c37d46eb8f861baa3c0c78b0f351dd63c587748ecf1e2c3b346f98f161be23b9c7a10ee51cce3d087328d1b1e8434647658f661d9237bc7b30ded124e3d884928ceb1ec433a474d8f621d3231fc7c90c7d1dfe3e2863e8efb1f1c31f46bb8f8218fa249c77d09251ae63c084928d6f1dfc249417f8d7205fa35ac6b702fd1ac635d817e8d0b1ad40bf467f8d6205fa029c68500a5003633f800c8cf719ec00646798cf2003233ac67500190ade17482b685730ba415c443788fe10da209c481082510562408414873f120c1cf435b861a0d6a1afc30d06bd0d661868358879f0c3c1e7432786220c9a87cc19f21f143f618b90fca1c3) (ReplayFast.packedGroup 6 0xb842cf4c5380e6022a61ec19d05e60bd461e8495038931465f2819c989b003c1944c49893e0dc261ecc3d033919de33b81a69887120c04d817e98830e6c0588539077d30fe25d8cda8eab1d543624c3d85e60bd4194800f0385308e00686c483970bcc17a84e100ca072a604cc7f198a170466d4be585e60bd482d4bc9896e420c8499060833b30246218c5318a2308c5f28039033a1af436286c120b21a3c36b8bc906ee0e4462b8c49096e48248308075237602320cecc2317ca067411781ab18ad30266298c51189a314c62890771812067461e840123dd30f66118041097a41dc6048c3d033a08bc18e871f0e361b1c3c081a904aa096c6208c59052e30fc2c44c5388ae41dc61e8c23033a08bc5e48377072e0e4c6218c5717ca312425e8041241206ac03a86bd0d8a1b0482c868f0dae0d7c046851502760644627cabf188f46240ad4bc9a0ee3024629922118862f246238347189d2f2683b8c0918a64884621922500b62f241a68c4ea44b314c26a9077181248846218c4f244a0fec62c84bf2099489662984d506820e8462490771812308c0ce822f2442310c02084bd21061b1438e831d06f6315a910c4c10649487e03a86c50d1e02328f7c25b18b141de8f7907718b20ffc6275077a3de487c611803d033a08bc9108c510806310c261832720ee1b1435180f302ae2f92911c05b068501de03b84ff06bd48868f78c4f07fa310c90ec4c323fd486603a808ca3df487c611803d033a08bc86c91eea42b1a8c07b51ef984600f40ce822f23de420a83bcbc9184600f48f78c23033a08bc0d481d304ae3102626c38518ad30f66298c2323de308c61e803d033a08bc84186c520ee0b7c62650778d464862626cc3d20ee3164611819d045e00f484186c30df231328ffc3970641313625f8c3d1846067411782571882313c1f383fd189a310c2b285990b7e0a740e991fb179141de611819d045e30f401e90830d861e0461f907718a21f0462b5077984606741178c3d007a420c362871d0d46485483b8c43243a488261fc55923fe30fa90ec3972439488661e9219a432487e06680cb189a484c61f5217807a03da90acc23033a08bc61e803d21061b143518377242a485c61f80cb243248762038c43243713041905219984600f40ce822f01ed485e124819ca42b15cc611819d187a039c12e92130f363132909c2f105e6484607285710459483e260920b808a0ca28ffc2f105e6154c2ab822d01ca313261ecbe51812067462b92091846096c62c84bb049e30fc11781ab23fe482c360860b0dae144c61e81ab0d8a1a3c35e90570072430c6f6807323e60acc28f808b031e1ec40ad86ad0dc548360239120a4174824611819d045e06ac8ff9142a41313ec61e5207a3da022a8ffc389188613048ff46b58dc21ad2901c567044d47fe1bb8389064a310a8f9c073011947b634686c0956713541a1419d85e20bcc611819d187e089c84591a90ace3134604879b18b1067661191ed0c8e0bcc32882ef1566316411c8ab51422067462082970bc203020cec2f323da0bbc6118ab318b208e42ac91f3055e47c462791ff0252302401e819ca3ff313c2df8189179204b401991fea3d71e043614ab3984647ac55984bf18a52ace17991ed05ea2a141788ab3184647cc5f28c57187a00e40d581dd03b61b14360868f0dae480c1bb83890642310a901c2f105de1454046860702a60b8a8fad1f1055d47ce61191ef896e315a8f6d1f3184647d462792030252302490391ef097647b2903c3fd07fe310c62c920589860c9a8f7d1f5240604a46049205184600f48f780f70d421b0c841520585e20bcc06380cb044a30fa901cc4f05e647d461191f30b7e47bc0c482f1179204b401991a9187e314c2ec8c59097615648ffd1ff0f3f16243cf92018d8e420a8ffc3fb07ee310c62884c1072e0c928c2c0b1230947d68f986470ca247d42f051fd94360a2c56551fb89820c9a8facc41184647d40e98c5317920bd417780c523f3153c10251f5a3ea47bc8f981890c8e194462785e5026212fc24383271436310c18d83e3142e313423891f78aca43f28fac189025d47ce8f782f305de03041578c41051a0a3c50a51f18c8e19442ee51ef984647ae8f58c3f05e60bbc11882391882316415785d918a547ae17882f323d547b662985d918b147ae11391a90ace302462c8243184547a617982f523cf01640e151e585d217bc35d51e38dd61c228f0c6632297064c8a551dfa2b6069a7fbc3171132227445288a911420f0c1ab84591fed15ae2b7856aa3bb17bc30951db810a063c0ae51d9822e121c3218424a3af169421685c2a2e3026c8b851d5822e04b28e9c14f0c0611428e8c66d0bc1473e04e809f005547363368486a3972bd417e51c9827217bc15b51c78b720a028e2c5a9021e09aa8e1c6ed0dfd44e623591388a7f147429f51c18f261aaa8dfc5a704d540167d585c1205d109e09084269f83375c3d98fc1071240128dec0e301be06327ffcfff1bf60df47eb4df79bee3f4a8ddc46306bd46e617881430319468e08791a2a2db1bf438550cd8276117486644f3831e196c042916c89e313c424a84f2a14b063c34d86ad214946068c080baa36f012c0df51b5815a0efa8d9c5ed0c25467e8cf815aa363116c7b951af84f216d411551ad841242628d5c209056d))) (q (q (ReplayFast.packedGroup 6 0x16045db52558602081209bc31d026e0232877c18f21dd494e82c835ca4a30e5c8cc524f82d20412925c0432109491611f80c0a407167c12b85e4a3bf1d241ce518d81b208aa8b2c56701b2094c115515d897a49128add1f3026e1e52899c4c321ab011c82350b586fa0c7284cc31d22b64912837c567045503d601b80cd061e0fc407a8666a09301048ef831c83d7026c0f540f5a1a603d26c2c6630a3a064c6bacd2d05f935c633182fa9a5b44cc3874d1da2c6184268cc0db07b1344618b90b49a1f090c0d44d0580b60cfa628c66908f6121a5f3c46b010a063c32d915d231926e617e870d0f4e172a3dcc65d0bda45923cec4b517cd1a8603289b8879b19ac2f24335a37a43d2086c07507023142029c49300e6066c82b8ded03c20c3c3a68675079e0f340868099037a0cd484c86fd00a519ee24783ce866701141e08345066619ec1cb8d748cf7011433d8d23066603341a28377005a004c3dc85530abe35146878d71072a362c6c281570f3a1a84345822f20ae08ac1588d049a1f19ec0228333068a34440ab8d0e9a2301d433d8045005a1ee4247834506ee0234345905906be10d46874d059d0e34ca3dcc0450cf634cc022867b0f7235c4199834506ee00b46828d0f872e3612682c0cd02ae10d48f983cf0e9a1a2a3dcc0450cf6348c0cb8333068a0ddc016800f061e0e546c58d85096e1e74345868f20ae1b140d38d3309f601cc0f0849303ca06cc2638d2c8f3b055c8f98d328d4341bc0d5467b8666155c1a2804500260c3c3dc84a1098e19ec69086a10aae01140168d0f0f3a1a8c83a81571a09343e02287c11a091a86259822f0476344411582b11a1e066c86a467b87e60334016824321b2090c0cb80cd008a00b418786a11b0e135c26a8d2b1ad2014433d8075072235ba3dcc31f008a1ee48268d868d430fcc06686a101ed34161cb8d1c8f73341419983450f720e5c19983f30aae03341a28377008a34741c88d1900ea4122682c333008a0d143dc84f9072234623dcc3f3019a00b412190d886670d141cb8047008a342c1a28d0507d63424022804719ee155c25d819706ee003c1878391072e3404682807509f2182c3dc84350d0e1e0c2638332868b0c7c1904333861e41643a6849306c20f241cd833308160d1467f476d8bee1132258c1970ed90c7e022804709860c7c26084b10d4934b68548d2c8963492c1f984b09e73059c0c64c4189f20e0c1ae8c41249912c6066849909621254187902f1dca38146c492031e71493603a838301153ce60d586bd032e0334016830f249a3c8c025867500e63ce2926c00f215207948618f38a497492c73e4c419882144a1aec07509f20d7286ac4fb21aa3a1a3aac1970ea93a1e27d8dec86bb0e0c1ae46a5893212c424a802d0026003c743924d0d4a4092901c197005a004c11b823d24a23dd47d6826d1e46073c0258f392406069a352c0cd096200b42ab90231dba065c12186a50eda0f3c36286c308661a8c3c090750b161f040a9860708fa4072352c2430eae1a9407b4e879d0e3a2470c8d071b32493c20583431cd6103473e524f9cfa493c1a1834b1cd5493e2ab83c11cfa41c492781ab0d7a1b0c3a68781079a162406985c11c8a395c1248228a49f08bc11c82291c8949361e0924d0686102c838925524a6493c8175255a49e3812929c0cd249e3b9492890d9a1b206aa928c22f046e08a47ba524f819a155c1e687570d4a03dc117823b048608a4755524da49a3b3c3cd8ff4a49b0334206834b1b12347c2ab8197079a1d563aa876ca4970f9c1f28e88884f16ec2135249892e12541d08341248f00641b852458082420a829c07509f20e0c829835ca48700e40198ce8a483067417982ef039e0abc09485d917a548d612d82f105de05a491a523f8aca48f621d90fca477086c37286bca473095c2cd41b5833206d40db90c4a46f06448c651898bb20aba0aec15d23121e8291ac62505c548ce621877ca4631c4c3d7522d8f021e1a914c6610b8e1ebc38982fca31f198417e50778c4a2f8612d859a97bb2f745f05049886a0f3c824835e98070bc4179907697bb081c5ee84bd097646ec1288c9897e7128424c84ee97cf0c74398851297bb32445ee8be717d6067402081cd047a06a436286a324262fcc06683f101ed2f9e5f58c9117ba0674020921303322fcc5f391ef1806090c8c7876ca3df0bc41798567049a089a8c7c3f3019a4362648c2f105e6324285dc20309d9424e28790ba9923093c8d44c5989f61ee2628c43506bd2f96849851283971254823419d833a47a46288cd718a22ff49168bd300662f941bb84b7245e3164657807503961af436286c120b21a3c36b835f011a14542318cd1072e48a464841cb98a248bc91684b7033a072c651804d00660c2c0cb818905e6194417a81ab038a47bc25084c718ee08dc60e8425212e32f42af918e98b32f941c88c5118b148be27d8c66a45b314461b522b8db21a3c8f9522998a206740e58349194530f62b290f497cb06745f28c3ca44f010401a8bc6a44b01cc62e50e18b7e13a227fc4ff21aa4382910cc91097a30da61ecc3d18b331640ce520985162c42901c073184547d617982ef23e947be17882f305ea070c00d822d094207128ddc2f105e632649018c6ca0ef159c128822698b3072c6488ca323d20d245e94c57820a) (ReplayFast.packedGroup 6 0x7440e98e929e033ae40e78f00a6d312d47715367896e12f47f0536589b642a29b1d363080e0fc47cd53639f0e0fcc7be458b8ab2162a9b0c5570b154d7e216842f11994d7612c812c8cef012c33b535b9a9e3adc0e78efea55f4abc53f4eef9d3a073c777501ba08204c26bcc3e307f635e27f2d01b1fae3f941f28fcea0374d6c1f183fb20354d6e81383ef202103962b880e4a6b312dc0d4535789f601cc8bc808aa6ab12d485b4d2d8cc634b48a05353827248da329c65326a346f41ec534f869237829a6c6630a754d2e864913ea69317b409d8463086d4cd63279334848b1ba4122534788e64a4a9a2c3491ba14d0e0c0818700fa4102949c50107460db2800d2931f8305cc15b4dd79bfa0e0c80047b39bae3f043d9838b070e3f1209ed07b0279477e8ef8710a6834244213533f80a206fa99ec50f23b94c5698a8b3c976711ac230846717654cee56a8289160d039607283dca67311cc31353378b4e0a3499552c580a24b12999c65909024cca7f8c3491fe14cd61d391a4a2bf00e48af437986f20e1c6f553338b4a15f48f287a323ad4cc67d58dc507123e0a997c66305f94b7625284a90a6d3ab624092dc9c37386c11d8eaca65b159c1144e478472391a995c66113713c46026804b1e214ca62878b3aa5674acc76e532789b20cf2987c495261d4c767ad8f4f0692350a5abcb57085a4c72987c4970a6d462e0c8918b261d4c960078011015d4c8e07082bb04494c8602f8340a597169419692cb08294c7e10491a2a2d74a748b552898c8a193c8d29289090d4c762148b4e96af2d5c2178b48a5131364944531b916a227445288a1111619642bd84830b4a4c1298cc1a1114e4aac44453179d82172298ac463166d4c4e0d791c4a623134427652d1803a0d02944d2d125114c3e0c882fc843f0a7c10f530d83221e8491885c6a61712842538536a61347943844afb88d22bea983c19f034209ea982d1e50bde4c0e3da8610a603120489685ed0ed61dfa8cfd1c90272467a93bc7110d5a442a298c53124ed171e32c857b0b8d39de73b83e31ccd4bfe8d2929d215d4bf6211841f023e0d0297dc3170626107a97cc6450c9e045c2ee856508454bde08a82a70261087e10f914ea5eb08ec75452f39d9e0d24763515f896e069a2e6c09722bd17262e6862b0b914a2694e833d0682475400d928925e3059408252ef8bde4bb62bd8610a5d702bc0c652e98b0215f453852e787163742969c42525a6107a5c6cb8d0b022b722f8c13d0e8a17c2972c09b22bf043c8af4afb8c222bec0ad52e38b0a0302970c57d0af6286a8afc32d0b52457a96fc6ed04d14b762f786f2a5b7008400d80aea5af04841405285821e104a941d283250a4b5c77252d9858a08b412e52d78476090c75546f385d616a437991c4a5ab347c11c8d42a2bf457c1cf52d382360f726e9c31b08ce374a968c00f06814b3e3c587a4a50b4a0c70c4e13a50a384a966c6ed04d54b2e0bc839e9bd337a46bd52c980820c72963c0e1031936f67bd8dc71b760dec6de52c5899e0cda961c37b0f294b060a7814707b94afe090827ea57b01040d452bb885e15ec2e652b99b0e3f841a48ff2a0cf419c8e252b78e920e7a803d0071c060df47f052b59c4208e471852b39cfa08dc7b652a781c24a9a8f6c1910f4141ee3b5870a9fdf46f41ee4d7d8072314c8f681a69ad305b46be8d69068e358a0b6c16d1f720d2c7eb416d86920d347f74161a0f60d7a0afc15f02da0582958c243080e4262957ca4b051a28ba956c06103913b56517828514413b4611d8e0a9c273b44709823b1d493b2684882809b4f3b246d3837d1da94aae0a782c2a55301948544ecd80c23b3292bc57d24ad4a9e15d822aa54b39947418e88a54708ec7464ecd84e6072275fcecd1d7e34541a38d169d7f0d2c1a68ebea2d7049c2124747a2d61d1a691cd2306923b42766cd1b1d8a0d2476647258eba1c92950c32d08294a7e06c8228a017016c8784ec18f4e1e426d1cda31d820e0c6d04da387120dec6d14e079fca402c1be8e06a53b016c1a040f981f20024046525b8196499233bc0330ced436601c90d889ff0c3427f50b3832642ca8f4c03f24b545360c9914c8d3f47a434f4fdd85ea3f7284cc4bd2131490601c81a6a16b00ec85a517384b24902621c2ed188517c604d9172827b04f42f85169832645a2896c45d2259427e176909ea48701049214abf83222afa333c3090ccd1dee0cd877aa53701cc27d81e0a53310ec1b9529781aa04128d3c5bb234d4a5626884d30ca94a4e2d38268a52308f41208d22a51f018c19f528d830205aa945c4d906814a26329864f023e1094943c05f031942ce17c90b30f613a0e20084071d054a169428239046e39b2942ce3f04863d72941d2831eea090c7225283847208dc7444fbb9f7608e47a25281833a073463f4677839e19dc035527fa1ee40c40e4527d8ad608aa93dc7730ea109161048244a4f3147469652778a5a12ba93ac0970a3a0e7a939c673090d49c61c9926f80f6110c1b9509980824262936c6450c96189a935c6650bb949a6155812ea4cf064488152658ab2086a126c24d0451498e151812ea3fb47f455d467b886a19ec086526186020aba92fc26d055d497606683e701ed496e1f890b4a3d747ac0d4525984520b0a398c309080231643988666a4af)) (q (ReplayFast.packedGroup 6 0xfcc2ab83cea003010401f8e0c8f470a2410485a70bde19642be90010f461712800c6eb0df64002122c2450dfd1d7e2d7841e8c5718ac31483c3082610dc3b5875ea847096c12b812ea0cb135419e414d88e641920a4c14d0291508603c8370a83f18448b1918ea83b12041d789dca83713549115419a4621712967c49d095a16622e1d2cf0b85505e2618320a82b12fc2cc5413855a081260fccc707fe307a0a4c1490055501ea029406a82350441fd83f707ca323c21d8c88a823322c1f78401197210ec661540f855604ca97ec665055617821e9c3d30b664bf2294c529262145ae8b584aea81b4e8c32a540b830611528a8c14f22a150262008cc2a80f306c1ff8cc2a80b0fdc2028c18a80705a412781048ee30d643b890e4a80319ac9ffc5af0bb94ff6829858503554fee27d9142a4f7120c23f93fa83bf13ec0ef42198ab208e410c50e588fe4ff21e4c47f0902155c1e4446d88fe12042ab83eb08da49ec1e4446d88fe182c1f5846c8f2b11fc24083ef0aae43943ca53fd8c1611b2872d0e507910d66241847f09f20d629fdc07506b54fe60ab846e879711fc24080cd07954fde1ad8771a0b21dc29fac0db00554fce21f83dd07b216cc8d2406d80da04c29f8c4f906bd4fbe2df857b27db166c81246e381361b8a298c58f0b2614c29f5c2f30b6219529f4c66317514f9e03293e689cf139c27284aea7cb4f9412182391c794bce9798d1ea7cf13841a053e59c2208ec75153e3893e125c277479f89761e7a69fcd3f1a720d1c69b52e38af64b8a8edc13b23b54f862b685690ca94f7e5bc8ad70afa2dda9eecb67065a2dc29edc4d703914f6696790eca7af158c2b08654a7ab13048ff493f832624fa87fc09b21fd31f663e818ca7a7148c0d787b0a7a3056c9e7c6a90e160be29e6c5ad0b5612ba8e5c19323953b0676093b8a79718dc9dc53c99f2e3e8c1f78f7ea78b04542d8910f054e04bc8b291d0a1e714748794ec98b76469476492a9053e4afa9e1c2ab09e14f061539032a7774934835835ca397472c05e420b841609a298bc36907591b7632f809521421b7484f52e98b5e0ab408b91a5215e04bc8d8c043274d3b4631b85409d333b4474c51a1896e4d5a8b5c02306e5456e20c806306853fc62d78424977b0e248ad4ba98a3e02548bf4ba3892a126497e92d307ba006c1a04b27867a4c9c586c4dd0ca9072e97481ca960b438c0b54ae99fb23fc46bf47b7885a2b120e5c0c114de161454140a5877602920e0c19f03e902969e281f70149050600a801d00dd03d60c990c881534c5c9dc40a5a78a0bd423c83b9090e314432186450cda0ebc07a80fb01fe029497d91a525a2444c82a814122c201940fa40a5877211e49e28c51090e195c32186450cda0ebc07a80ff020203ec32081c102c60b3c0528131206a061c0fa819f255a072c1cc83152036468457440a585ea0494157818d014a07bc05487b705012ba6278859b026240d494782251bd22d5c5748ba317512ba6574842f273603041488b0495d34f04216931d15d22c9c1048b0c83830ee423c93c518a2121c32186450cda0ebc07a80ff05ea058c89540f582a605ac9468183028a04fc871812f09e20a0c16e82af0b3607d492f8059038201bc8b5804507b22ef407a8e7925064e8207ac0f51cbe4eec9e040f59d0237f4813901301ea3f625dec59b09e22ea45de928327852ef673c842d175d2e8e216842f175d2d7602f833e965f147c9dc4b058b0a2cbc58282fb0e161e2c308845b177a49e45d14b058b0a2c845828b5d041246c29e2c3bb27894f1e0c982fea78b0ee416c8204a757147c9d591d6a7872b9c5798ac515f12ea64c48b6517522efc9dfc1930cc64efa9e0cbb5169e25ec5ca865b03264efe93c82fea77b147c0f686dd27714eee2bd857d15da2b7c5628ae8a773197c2a053af821e4eba371c52322e21b8c0f64ac58a3a197c2a087910f2e1d8456252cb822a04aa836c03d035241b40794ac58e924b2a05ac193158a02d29dbc56507ad4ed628f86baa5a3129496853b38852235a9d8c51d21914ebe2d2842d25414eb6947812ca7334e642a053ab9d8215029d4c51d0b994e9e02d806ea74b140c1b64fc18e1a1c2437686fb1f8209a2764c121234e41c49548ec8a747139c27285f28dc71d2437153a195da2b2c49c8d8515bd4e7e26a84ec9847065c0e7804b184606929cec0cd01963d229cbc313272d4e6e537842914e94e6676085c2a6d312f49b451538a46454a10fc5b5043d4afe2dd92bea55313849545215819a485262bc25b18ad3fde18a8ff6a7074e0c9cd939916754e6e145829716154e661478afca5170e9c9454f1b9dba073478d539789b212ba9cac1d727271b3c38653918a020db229bc05b2515134626885369cf31f1472f83fd07c639e29c7c05926c94e363b98718a71727040d789a6a7130a345155387885e10b45d55385885e10b44f644db89b607129c1ca5b14820a345145381a7063aec9c08d20a7074e0c9c081cd1a554e0e6aa81cf1e054e060e981d11d294dfe8618d30a6fb032c86c537b9e423b8c0e78d86a193432489f534d86923fd2864d0c926994de61ff8cfca6ef36940e78daca6eb074c0e78f04a6e70144862537187c63b6a9b7c79b1aed4db625c8ee4a6d7392c72d83ef1ca134a67808d1f1aa607346944f019e02) (ReplayFast.packedGroup 6 0x1594246c43b07b90b9619091990646125c6a08d3b00220c7c94c8d3c856712fc2608f52839708bc0e542618b624f0210cc42b0b95084657a80b8837b4f1410e910e8317169421685ca81a34d0484340cf8cca1514a064089892e129c2cf400797ee318c0398c31000e00e406786c50d1e022405882f505de47e466240cf98623324067819d0312062c0c282f305de03448af8ccd039a33148c48c7c800f33245fb8c31096e193400380cf05de0bc40a982e30c8e189c0de8cc10c0e06240c5818505e60e2c0ab91450a2a305c3c491a90d8e31c48af823122e631f2068c0d1035506f627d8c62800f06f40038053072e06248cc812c837b001c02981bb872e447a068c0cf05e20bcc5e040cf819e31c40c4824f049204ba067c189019e09540038053198a47ec09840cf97ee305c0658c31007a08bc00380531786067417282f305de0b7c16e80d1008a2f440e781a50d7a415c3648cc918c601cc8618e87184607a424680cf04c246da068cbf71862305c01e822f05ea0bbc66481ab096e1b14360868f0dae318c03980d106ee1e148c2808a81a33314003805309820ca2003ccc906320bc417980d1199a001c638921317ba45942b38c31196e0e2460b822707e208bc84c400798c613ec25a8309033a2fdc1c4803b00e630c4003815323e61a2c34790570d8a3a1c94d81bd2105001e6318bf7186201cc01d838909f6034466684b506122f0c0ce818905e2062c172818505de06ec82b8e8725360acc15a81e703d206f40d591450d8a1b04303868f0dae0b8c046808b0a26095c0c7865b22fe31f41308006837b0664108820f092606f433a41bb85e20bbc35e8783210650a411781b38c0e0b8a068cc63186201045f583ef196e484c6388c290ab212d4184819d03322f0c17284fb21061af436286c120ae1b94249868f0dae13240dd92650432002406882b503c206cc5fb838923e6001c28a41bb833a06ec94d8bf6985308e46184beb97d60e245fb4c0d894e0f725f5cc3105e20bcc84c822f1783090c11c8c17235231c25c6c56b04592c1e32d9092950b07bc8544861857608b205fc04327e902e605c816f017d210632f870d0e1e1e9c3c98ed10b9520b60c4812c904b197409d8463246d207e04b91e09017196c99e47ff892a12842cf46a7815a1a0e9f08fee8c1306bc04a851f0f62456405e455d8b621792275c43d07ad12469b1936a861f4b84512429ba7be4b8c5c642999132225401542658c9e4e3c13f4263a7ca3d4c11b8e6884370f8c1fd8df483c73dfc7cb83f11ca506fe252849d09d506e624f849709d106c68d392a9257d05562d8827c819f00e40d286c50d7a415c0cc929b05660ad40f38155019e084c1328263037200343ff84b70072069436086d70d8a1a3c42081b1010a063c3c2817f0cb61df20d8c08b07164c1432e882c819f263c51980070716289c0c887a10cba3472003c039034a1af482b929b03ce13ec25b86c10dae1b9436486c7033235f43c2818f0cb6033c0df8007009e42f435c40cf8916133410d877d019e05fa0aac039034a1af482b929b09f612dc36086d70d8a066462c855902aa124c0de81bb099a0034065898f0072069436086d7036218248f286a72216289a0d8c4b7160e34b428841558072069436086d718b21af4362868f0dca002c932826502aa06c4420860923ca1a9c885882c8363207c044880b0c1247940c987090f41014e17782f305ca06745e08199185206c411782dd05be31745f58c95244a00e427d81ab21861af436281e920ae1b940f184911932014c14c8c7904aa3034065926504ca06e40d7800d02ab1ffc416884102aa0be43049308853313ec0d586bd20ae078c36086d70d861be4362868f0dca430c0f381e9096e00e40e6829880a7124464c8c2917d606c41178c9503561af425b8c5d09f600e4912819d03320bc41798c6d2422093ca168c87181a0c3c2ab83f31846014a14cc4fb05660ad42ac82610436002c00280cf0d060a6c2ae81910531157604481931379124662e8c9509f62fac9128c29036208bc0d586bd20ae078c36086d70d861be4372819d2186079c0f484b700720b7c0cc8bc105ca0bcc177825104b6095c6368c0d18f20acc15a80cb039a098410d84910aba19d4027829b02aa41b214dc17f0e221df414d8b07227e144214dc65d0cb20a6a0d8c1b1237630a462e8beb192a3a1c82b86bd0356457c11b82390462303464c917318f106c68dd8c2905e20bbc5f58039036208dc11c8231181a326463c917318ba325425b915f0d8a1b0434786d710c20b8c3038625104a50a2430cc9518ba30a401c815302d247cc412c38b191906c6542819d1852066462e8beb192a48940d590c30d7a06c40dc81af104a19d20d8cc2917d632540d586bd18ba430c912819d03320bcc430867503622842542c2f505e6067461491bb0332002c1098217150a31745f58c9503ba12dc0d586bd092606cc50851bb98520bc41798c6d237648448d48c870f363032a16c0c705e20bcc9088225049e321c0668c0ca17b157485e542b8742402a97ec4b717ca457a808c2f105e6092c1124e7f80864a5c0b290789cef39dc73f8fd707e2404273bce7707fa0f9c7e752e58a464b922cac59525f950a627d8514a84f066c0398674a6e706649b953618722483a8f5c4bb23d64d82a12c0cd079f)))) (q (q (ReplayFast.packedGroup 6 0x212c169888b0be21164450401f886a081400f80170052009419783b905310cbe8c48377016e22d41da847b11390c1e2078436816f02dc406830708f24622183c0b7101a113c45483c7086a212c18883171132117c4508307115a196c28f850f1fca15cc3064307816e20344508899089e22a41da889d06ae0c1a05bc0b7065e063c284432f8a7e0cbc4588659078e02dc1e2843510960bb47fb86af0efe1bf48e482070c7e04e41d98315062e1ac4083850d114a043c43c876f115211c4226864922220a023b7c43510960bb419788b11fee19641e380b7078a1abc31f853f02720ecc358876f0a1a0ac4303846326351dbe1d780b68d5f120c1d7889c8a7f14fc45286ab822e1ed229fc32f1162196405b83c5086a212c1768ff7062e0c54445915111524c04450450d820e1ed21e3c315062e17bc82f43c5886a212c28f8523115a0ec444e43b3886a212c04a809b0fce0ecc44e432f816e0cbc456853f114a22841e388a9078a14261dd87e6878f11c48e643c588c617b409d818f0d5e44b2197c3b9016f226419788ad086a212c1da889d01362264235831106260c5418b83bd0fce063c042914506ae22a48a8888b1142424c18d86ab1b96374434c834b016d0cbe21a884b09e61f9c19783b711390cbe21a884b0a1e147c32d846b062a0c5c89e88a922a2222c863880a860f226444e831106260c5418b831b1f620cb485e88a4810f11cc3b740818f9e0c1c1888313062a0c5c8c48473114222a418d83571f623f147de8dcd06620cbc284850d078a0f1c0438081218910d60fc8434a3130c4418a83990f6622628c2c4f926e543ce32f809721e545ce13a81c88f6b0c4c18b8420886b07dc21a47798d3602f23b7c315062e1db2357c311062e1dbc3b486af0f6a056c87480e71cbd1d1651187450ef145161888313062a376c6e683471bcd10d60fd8434a17b045c210447b8fce2264188831508f611cc40688a9114202141ab831b1b99424e04291029fef0c4c18b85a70b4a21e421388a4905f03bc2c28afa886b10d4417444f88ea113a29fc5af25f510d6806889d115a14743f38097210e10d445a865b1fee14fc8bf818f014a203229fc8ad116a196c18883151132143c6b18d6f0a7e0df43cb869b01713fde03487e6886b0c5418b8435115217dc239844c886b421c3f38069086622b4806889d012e0c4c21a8a230e961a7405e818f101a11ec05291d91fed10d6014801f093600942518017062e0d5c14c847709da360421a8d76a10f007c00b806ea01b14d4806505f911617b48a888a8a01b0c4c18a80ad07593fbe8068fd307de4082227c145089d3dc6056905e9ed708740aa4f678bda44b432c857b0ed24c0a6d3c2a72329368e6d18da69ebf045c9344f4d802600440b381509e8f0ed494e4f2984fe3b4626e85bb24451d1e3a391529cc70a8c8834dfd85464afa6faccd707122ff26f8c4dd0b5e488a57ac39115e9098e9f282629a833a0470b82391c8534ee33285e4999b165c2624cc99d8a3b5c1f88e16998b15941ee4cc180f2141265bc64f0c8a17922c9d36726d23b1a2c7c58f0b2612ba64ccf7d07ca3e1a64ace6907ee398a646c21b1be20fbc6fe4c878cce00ec8ce4c7d9cca0ffc7f14c7980ea022a638c90d051a2422636c3e724290d161a2832298c7045c62ec5af08452ad61478ab48c1b431c3064c318b764b5a131c2631d95308e21d80e497ef48ac74346f5841246b48e191a2879f110c0a842e5845e06aa159c3a1251d047e1c482e507163d341c18f4706ee3d3c08f8e3d0dea3bd426b854f09da125c1598ea309621af482b874d17ee0dcc94c8433273a0f3c7a44bf787120b9400c90a91e52079494d4beb8a0611041b946f585ca0e241c18f4706ee1bd41d28c2301860efa37ac2e507123ca41c482e51e9e153c1c482e507163d347a7811f1c7a00dc5fb8f4517d601cc1c18f47074606b40fa8c3100a20c2c0cc86750dea317469b834b1e95317606284f1040a16fc17b83011e763a8c11e81cd053930c61d1939d08764e740638053090a30a69f083dc97d70b941c48bf71e8a0ddc7a58c23077e03145f54c2385ca0e242a78f4e97ef0b941c48f4f00a60e2c7a683831e8e0ddc1d090f10032018c1b784430319047e1c482e51e9e0e0c7a38377023e305c5fb8f45074243c400c836e982f01e41d2836e97ef0b941c4838b1e9a0e0c7a38377023e2fdc03d927106de127c24b83b509d92fde1c482e517ee3d2a5e1c1cf22bd047e172838907163d347a5848507063d1c2208443023e0e841d28bf71e89047e1c482e500a63d2c08f8f4517862faa5fbc05320f22fae1a58d36823f4a5459390f12642047c0c644e9894212642744bdd88824e925e8c54f09e12f0e1bb80c50a9e0efa5e0c34b1e890b961bb911f06ee0b9490d8e4495eb49241d08329001e004462483408dcb0e841a042e586ee0b940098322891b0ffc18fc24321b10b9618f848d05c91a96261859e85cb0b94033837701ce486c190941706461a947b3448d95ea1b941bb8383091a486c7b04af586ee0e2c5e1431f8dca0e0c1c58af517820ddc90d832106ee0c8c18f8f669787486c7b84bc19ebe12347b54af58dca0ddc1c1838b07fe0f9c57a8bc1091a505c7b14bc186ee505c7b94af586ee505c7b446e586ee126419042e586ee0e0c1c582e48993) (q (ReplayFast.packedGroup 6 0x8ec1e0826118c621148d188528007217444588490c1e20040c888ad0f421c3c3c987090df61c44356870d0f4e08bc20688590cc61f2c0ca819f0596211c09c91c9057221fc14f82ab104206fc422885b042608542d385c50af615e427e80030a3606dc62a91e480071adc35c86a30db60784001807301ee056227ec4fd0a0e14ea43fc88b109206443d087110d5a068412e80e710fe442a456c60f1002217420681a10506097416588470272039c44588490322213c2348c4e8c1f183c45482dd108522a64458849033e0a4c142885b04c22112307c8a90e161e2c42e82dd059e211c42c88430bde222c4248663109e1614307850f014a2132454c88b109235c442c489d8b0a213a206c89d114a103416e8800881b227442e857311162124206885711521bf2206c88b1092216444e885d0ae6198c3f788470bde21fc20648a98f7e1c4c55f48a5895a12742cf46fd88c61bf2450c88b109206840cf87a105060a148838844913b189431084869117222c163884705b6080416c81ff10ba216440087dd0bde196c09c818f105e213a44cc1a11c7608e4707488b85aa210a3f7c14f0fdd21fe234884e90f3119c427486ba282201242ac49d095a4b3c425c2ab0b3d20e629781f48c2f19848e546158c2e18a430a40cf802e033a3aec32d0e861d741cf86372541088611082c2902b14741974813906220ec287883e8f8b193c32285dc89c716b427140259cbe1f1473c8024901b0114037480b8cba347417d4601830e0ea47f845fd80de01143d944e7802e17f430084e68f3f08e43cf47f387f60f947e543e187ee0fd41f08fd08fdf068430182c28fcf06440c787e48f9f005c0c380a7015604c405f812e865f198c6ba4017802e0cba3dac32d19fd1dfe2c284aa8efb0c04694476f818a34a23b5c3491f15128e2d484a28def11dc8e646bf8e2a45643d846b38dee1afa358c51d27711aae1e185f1882605cc86f45099fb637541c08fc28957381c6f78fc707063762189c4830625128e1e19284893702146e8444f8cbe4eaa207ce0b1c6608e471c440d9a3a2afa189c5232465005e3558017239a0c4a18bc28726250c5608785a9235a082414392df0dfd0c4e189935f11c50c4e21693b2862332641fd83e31f350c1e0c0812e853319748e54029865a454a00fc6630a81005e00b801f005210a414c8477116d0a661038429085a115c45b88d711b611e4238910f05321dbc43f83bb07720ebc09d85ed05d6043c3f788d3117e063c32d80970a3a0c1a014c01706220c4c2278029062a0e0c207840d1b950c561888313062a0c5c2f8402987120dec014444f86261dac227837d068e378a227c31106260c5c7e7840d1f71103e1888313062e37741a38dce853310a4409402986260c5418b8ddb081a379200bc6ab06220c5418b88cd002e2054227847918a2237445c8029076a23041ab831b1f7a0f941f38fc7081e3972014cc5111ca11e445c8311062e237c2878e77081e3f9200bc8cd002e0ef41dc87f31172021418d8508802f237c00b88b908ee0eec1d788e50fe6230432d818f012e14748bf8838802f233435988cd085e238c1888317002e39e414c82550946178a00bc8df119a12ac014849b0622005c18b8c570c4a23942878e768a130c4418b86b11b9e14241f38d948d670ddc3f983bf010a1acc358862511c91dbe21488ce881f0404207476b86260c5418b8ffb081a3fa2359d00d076e0ed442a87f309e6237a251c49b094642ea358c311062e086e10d8dcf07ca37622f8cfbd081a3ec22abcc47278d0c1e23f817f0d661df43b583068a7f0d5c851401f8d56007c117853f095600a424d8299119a4d7c46b876f0b3e155c6d382288aaf155c2f882430d611dbe31186250a7e4d7c46b88cd003e08bc25580290ede1ac411482a70b6217823b7c53f26be235c466801f045e0a64255802906220c5423b8da7116e08a46d182430aad1bf62f6865d0c211ac618983171ed210347ae46af831e467a2f8c313062e3a9c2068ea48aaf0c4c18b8e41081a38fa00fc53f0be2007c435824f0d5623343578313062a0c5c21683471eaa3a947ab8db51eba12f42ab911521691abe1888313062e3d242068f44803f17c429f886b0d5e007c12e42a9a2da472200fc53f05060c4c18b82a905560a7c00f88d710fe19842d382fb0e1a1bb413491a3020e108446646af849212ac0149195059608b22f8c53f0a1221ac1288311062e17c47518db31c7a4e7486c8f508be317c41a3831106260c547aa8f451d4a38fc6da9001097a47a4869925c8be30c4418983171e920d1c7ab453f8956126c18b853f07c60ff42f886250b3e096c1288e408be314fc1fd83e300520c4400b83171cf2500c7b4453f80520c4400b83170a7e39e4a018311062e3d241f28f528a7f12ac24d8311062e18942cf825b04a238f41f38f488a1b32346e8450984b60a6223dc4bd257909ee2d8827a87a3120423f83d0886b12f4824432f865e0314843832e878b3ffc1e28fbf07063742207c4ab0936167a1e3cf3d04723e8a1e2c37b0712379a1d9c4f906f6144a197c49b0622128c189904d1bd10a660148017249d02de25e81a6810f192432085e08103133c99f40259d020fc4809401f816e22d400f83bb11320ef41db88ad113a0094040880c804b02dc45a80871152007c1dd8899086a) (ReplayFast.packedGroup 6 0x3bac6d58f03096e0264058868d10be06ac16e82d50d82201410286d70f9b02143bfc5390f091a360f3819f03423bcc74784ad004e127400a82370472388c62b8f048133067c6d58eeb00e63a3c01c8f0303423bcc3e68003032a1f8410181ff1172220c43b868b0d1e1a3428f8d7120ae1b143848e87035642c410781ed013219e23b7c1e7034212740cf80150efe1dbc7478ef31dd636ac7818039108e1df6345868f20ae1b143be48b9833e3a3c01c8eeb093a0054423cc5306ee0e241948efc8edf1dfc143828b1102067c423876e91031f7c16a87e490bb01bc672477f81620a6600e801500de0a623bece87041206aa14cc19f119e34a20f4c5af1ebe096c2f041e783ce233c14c8003035e079416e82d5040a03140f488c110ed07a600188b903d206bc46088051a5a220a0f3c8cf0532000c0d7819f09de34a43be88b90506079c10188c1055621dc42e87e08bfb01a438a44ef803a0054101806e85331dfc14c83010506220400181e5040a0504001849d004612a40cf84a5002a0984277937b117217f41dc83b503ce0ca41b8860f112b0e241c18fc28c1f1fa444a860f117922063bf819f03420454140864305e6005424380c5018604b40b492968e8f0cb43a3477f85320c041418003035e21dc465877e90f71c3c3c9801f00051dfe00b82990602000c0d7887710be0abc14181e5095a127425484a5002a1f84102819305f21c44356869b11020b8444383b910f6473423a88a510fa0ca48b5877e910321dc3f0819310be2014464887b10fa433444087ef0dee0b8a464c003010a45a214cc003035e232442f88cd0fc20a64148887705b2080416382db100a220c43a8887031e196c09c85ef105e21f214cc8c9000606bc466819f119e3c0414c8003035e201442f8027002a041443e80ef1cad0a6600187e1012a0b6417088770532221a467c54f117f127445f48cd9192000c0d781ff10ee217c14881ff10ee232e10188830cc60bec38787932142000a0dfc203037e1dba464c1a1033e441a460c1a1033e0a7c88348bf894a13b245cc19f116f3bbc69848b5833a06320c2c1850ca91fce1fb87f28a7f117c29f48b18cba477200fc51f003d062e32f818a87a712841e9420b83264fa2084c1090415088604b893e828f051c11040b7808202da456c2a11ed513ae2b684ea90c3038443048a9897a4db2451c2a3259501b6089806c91430364808489d802e0794001911291374cd494446f389021bca446c65d25dd222e32c92ba89ff066c27f487f8322433243cc1930d261a64858870f0f6218b417e485d8c1e221242dc027002a041242cc1e50409215e38882f890a720bc44f45e98bd217b42f79318909f1c24858871105da02540c987b1109b099c0bf47d98cba4f1c55f87d890930a044134847893a129485d48378cb620da422c3bb07720812421c03b23e50a960d0819f054920de86391b2904b04e441742a5854a09ea410c1a1033e398a40fc06f26f5205e78d8f9e901f07447484801a20e209a3bec19f0ef91fc608b8ff08f9719749e341e1812e472a001c1e10776078405280028383145c1974003800607dc0f08003077207043e5866d000607040f083b90f96127425284ed002a007403781a1033e121c23b87f10c92193c0fa8183030e0b0c17182ab02611fc6256849d240617723e5c015003a01bc96884ad0f96476408b91d508e243f421047cb8f961fc4465842f11c11fc6216842911a91f2e3e5883b106620f456288368f97127425284ed002a0074037819f1a520a0c3e588c70ff223ac6c288ae8f971f2c3fb88c5115601a404b86168f9721043e587eb11361f760c9932e8f972b143f88d8511451e868c887aa8dfb0a5c197452788ba149a35cc06f0bf9183e03486168bfb067c29dd37719e113f60c381f4827b12a40118371027a1fdc46288ab1032025c0c980850176452c349862d0cba1d0c476839d09fa0d5c473413d8952008c1b8813d09fa14ec3f587fb0fb21f9428e850f229114ee29d880f103a20242878193276114ee042818f0a76147404b881f160e22ca29dc8c917ce226a09ec13d05a2183c29d8085031e17f446488c3104a226a307c7eb0ff61fd489e87d8827b183c3f587f50fb21f943f184610fce04f489f460f8a7602140c785fd1186226c44684610cc64d4a2fec51d012e207c05d88a722ee1a4a29dc80f102e202428e809706ae064c8ef913e89fb127400a847306521eca0f0c00303f2000c0fd83bf038302b429a81c08007000c0f083b91099078600182030a76222c42484fd10021f7404285fd10ba19740f082cb26a6211a0f0c85d1002222c0f045fd9116212427e880103220b4416f88471086499c45493ce8a7713f443c880089fb127400a8003077213f422b83290952008c1da8371109a14ec3ee801d033e153c2fe882126f601a41bf83851ab114ee101800289fb0b3c423800305c20b7442e884309fa080c3ee44fd8bde222c424865d03262284385878b113a1842001c00309fa0b8440044fd80060b7c42184fd01de213a27ec00305a2211c44588491086064442c866311520bf438886ad0006442c206c457042719a424340039116217430788010006078642181e110ae1fbc17141e1911621240c888a10e161e2c388872d0d5a1c3437688a9033e04ec23185ed0dfa43b40ad843710b6))) (q (q (ReplayFast.packedGroup 6 0x6840cf8099103a206c41487fd1066064c32e87d9027217bc24185230e221c2462186bb020e168c427884890230b543f4c7e90132208a401c0030a46120c401818f10e60bb4171886505621fbc32e8abf10de1c44384870b0bda118c3dc872d0e9242c435d878b0c2212cc3cc915303d6132c2aa84fe8fd312b424e859f0fd11fb61a38de08fd3068442d854f25050ca624e80230952005417082dd114a02941b888110fd21f7c19487ed02d21eca3f6c1a104c60c6c3f6481185b2204440ec0991055204617088111037026441f4811800619748a693c70e221c2c3a4878b102202644194811859e000c8b88099105220c41c1838111612026085812c900f12fc2cf480580c64a1a3fcc0852149091612291ac815702ac01547d5853e46523e8c5ef1049107e09d90df20f647b207bc41f234e16cc11440018002001407b479f80aa42ba3bec2bf05c5185632786450bbd180689293b88be7135c276458f89b22c3200bc0170b1d02fe00b80be8293005c0a44579802e460a2bac017274514c600b93cc8a4b005c8aa4521802e14c2288c017203512be00b9342856b005c8e74299802e458212fc0171c01080e00b919a83cf005c29241dd802e43020dfc0170be5047600b811c8217005c820402b802e00aa079c017095d03c68f691630c2902660f3809905060c040df825f01e6095c15785d10bae03c442a819d000612b40d08027093a067c00a860705a2186c3128c570caa38ac7178e091c42363c70f8517071613ec3be8039228e314c10490b3111103c612b80f102162154168886301de223a085c85505a20b8440340f1833e175c2e882570506067400181a10216077442a860705c2186c40188110caa082407885171b523be4746811f1dd242cc8d041dd90120b8442a410b8562054c35c82e281e706fc12f809906020a0c0f381a1033e0a64157822f05be09540858e971df636bc7928c5b1de238c401e81ab019612dc27d86bd0d8a1b0482b86a30dae3a1c0798215056a055c0ee88af101623ba0eec003032a169c0ee87d11166124c32c85212609077600182ed0cc20bec4058709276a1442085c1bf04be02641808299055e0b2c16e82df045e0a0c0f38003032a067c3cf8203113e235446c888f0faa204433082fb0b4e15e42ba85ef0e1a1c247e086ed21621bec065826b057205e408581db03ba07b429086b70d46003490b80371b39080e3cf8099060206fc12f8299055e095416e82df0506079c1ff82030b4e15ec40e88b303224caa101c003093a067c00a88af04061c2485890ff0c02231a3cfc099060206fc12f8299055e095416e822f0506079c0cf8e2f1c12363c70f84fb03561af436090570dae3a1c62c879f0ff222bc40d927704051fe611781ab0d821b5c25982dd05be026418080030af6144440e88b30f9b147c696479f913e235440886610d1b49dc17d44ef807a183a14cc09903ce12740cf80150532039c27782ab10d2411c886911a8c030ebc194910c8533180404c83010506079c1558299004e067c00a810510ca200c7178e311c12363c70f819103560be435e86c10e22415c36b86ad1d0e31648854299804e00541178105053118060df809903ce0b8416e860109de1a32300c3010506067400184ad004e2194439865d05f61c3438486ed2162471487f886d10ce318c1ee81450c024152346c1e70ede0a620dfc09903ce009c00a81bf054e0aac42f868d09de0a64082876f82d24732346c1bf01320aac153885f03ce067c346876f1c1221f442a80ef05c220123b7c1bf0132176415582a710be079c0d0819f0ede08dc77b476f8d1a06fc04c85d903ce067c71646b98c4a4732346c4ad004e127400a8c568c1f15643cf44ef8342067c2778e97046e3bea277c1a1033e090c95142998342067c95a8e08837f06fc44284ef0532079c0cf81a11b523674256849d1182030411c859d1b5d13be0df81e7033e068444284ad093a3a5477c88c1018208e42ce8f24853306fc00181e701320a0c18088af04061c2485890ff118e0edc3078298840735c417c88eb0326080c3fc41bf81320c040f3819f037e0abc11782df04aa095c443876f0d721a3474b857b10f906fe0df84ee8d7306840cf8d9d1b52363c35c8dae8edf06840cf8e951df238bc79286b9819612c42ac923a89df13bc307c0990602000c0f291f889df00740cf801509de0a6440f44ef803a005435c429989de0264180800303ca21140f3849d004612a40cf801506e20ca414c838307123c22277c0990602000c0f2820503ce12740cf801507620ca414c83891e190a6604c83010506000c3f480950c1d06fe0cf81a103ce230408a82810c86031406188b5004e005424392f1025902660cf8099037e0a6204cc1e7034200740cf801504f61dbc04c884709de074c43587cd10b921ae00e819f002a01bc6954847840607fc44188770522217c16e887b10d513be0f3800303ca067c3f08847040a13bc0348d0c908f067c0d081e71d1a12b4013849d002a0b5442f8233046a382462b8e968f9b079c25681a1004e12740cf80150d1a08fc11e82311df6315c710468d896e00e442f81ab05be0b7416a82cb0d8a1b04443880510ee21d434786d7157e1c2437d82b90d1a02c41018c530a1e220a346c00303ca1f843e6820481331dbc0cf81a104f6079c00181e51d1e) (ReplayFast.packedGroup 6 0x19949f5484d853e453a424d0f703910076845801c82f711840bd48479ea208dc73347d39a821f4c97a8ede8fdb1fb46ea483f9d8e0d1c76745bd893e16f241ed005204520d69f083348c47188c32a48339066100c2028f8690673e042038fa89063100472a482b880e10147e9482987fa0ffc1fc8fde904f163c1a048259cca341c1a48e6a904316e42da80f2903f140c32a481d846e3d022dec4a70b79206e2e885d70ca920662b585a0883b061c2ff812a80c7018c20e481189be45ca401c96912c615ec4b54801824e06322bcc57903191ff67f68c52837f19940df86268ff7147469647f7821604ba3fac28d018103e601b86a30d1e03e23f7c4bb007a343a3f5c22f04511fa625b84bb1d151f9e01c8c788fcb194432385e082c313e40b047e380f601e483c473b8b4e1cea3f0cc53284e1a2a3edc56b0451112e22587da8fbf151c98847db8a060dd23ecd39505f91cce399822089cf0bc427386548faf0ab433785e08fa7350412182371edd1ee611b823d1e791d162f085ab0451107620e91968e7706bc14790668e670a2c0d788788e0b0bcc08a818c8bff03f4081889c86cf0d9c2ff940b07591c063348473090d1bfe9ae81308d93105c21e843f0d911b868cc911f02591b2632a880525151a9e3348477090d162e234858a8cf7045c0974679897a4b2231fc89d03e9184e11d925a8bd3025c28e917e8b2328c450880c1051a28522c5c65925d915fe0c893cf10fd156e946812e8a8748441c885428aab14c42f04507900a0d0227fc66d27fd13362a793c2899706bc37144a9835600e4903443989421264276441f894216721cec39706890ca606c924e864b010c0824313a0b21d3433d42b785860b8a152c4bb0472162a13dc1f50409099e14b920884c306b4130420f8b4a197c82e41ed852a264a0edc31722a61d24378419f854e16c413085e509ae2a3481a419586460c84007908e82f704ec1ab838d0e761d0c3b4839d0c6610e20acc53505ea1a9a0a0c58508d2184209ed281186d046e70d82431c8d03de2cb859101e5020e95491a6803b03dc08d8420801b02643ed801d10460b2c41482dd0ffa0b7c41f82d510562afc38886ad009e20c41d7800c81030454140407f8b4a10b4995401d803a0ed4006401d8006079404c8811003a0204413820500fe20ec16382d9107e147c41487fd0cb617bc1048139031e020a07ac2431c75020e001809505da0adc37f87030e021c1437686e10f62020c0bd863904d1020e426863e8103020404c800303ca20f41528204803b020404c81a1033e0a0c00e827b10790076041800303ca0814408809905b60b6441d883f003a196c0c787d11069020e04c8083050a20ac163882881db16bc2f040838132209a040c09901020a0c14481a1033e2002040c00303ca495404c8083034203b407a857d0afe04f46cf80f50afe15f475d81a11d4208ec44c819f1d1e020c0768099001a0e6c8298eb502821e0c82b86c91d0e082404083a11d65050627d849d0a2a0ddc1c483251d6104f611c8f411b62047c9fd915e81eb020c00181e503423d0c10280990342067c88382c7104e082441440ed83423c9c74d82391e61020e00683b5010503a603381328177118c20f4083810601fe00181e500fd020e11788a4809f063c2359092804750a48288076801b008c00682d9003b02643fe400d8006007428f800d009e1fac3f1809b01061fec32d80bb00060bdc44088210fc208248e487010dc2427c3ed40bb8272000c04d84830342067c3f387e505fe1c443848c432162479408381ed0b46099c14087e08107000c28f82db1a5a1f92027c003003a14e40f2804f00ff0b6c102404f803a003401182d5031e02644148823107e04e42f7865b105e20d2011c01d000614e442c400d82a60074006807f058e0b4402780231166198c9e387110d5a21fc46c407f85a21fea006c00d00fe0b2c3ef407f801a181c0a9804f858e0b2c4018866801b007432d87ef0562000c28f82ed058e1f9c00687eb0fea1f94241809b027617b423187b905fe1d1428587110e121cb43a490b10d76437c8a981eb0996013a006c7ef001a118c45393bf1185003632d87ef0562003445385e90276214a027c55b09fd003600180950cb6147c0ca80f523c24f1c283807f01061c4438486ad0d361d2485880e90e2a432c0f6804b1bda1b64006830b24ea1f4a011c7ef05a223a200ec0230006079400e80af0652050496e88c5027a013c00181e505aa0812027c8ed0fee20640c78483000602543eb82ed095a009c01184a910e213341778673058e22442f78139009e021445d80bb11ce0544302818d0caa041c2d1817f06261c0c32c91ad11d64fac44140bb88e249ca027c139031e120c001809505da065405d91810d261a5485886fb0e861aa40f590ff239245c4881815903b6013c107846308d603b433c873300ed133643888ed0fee20640c780030a46120c3eb82ed05c622ac3f7865d0fb2239c8a687110e121c2c2f6846300fe020c356872d0e9242c43c586bb0c22184c07490730f32454c87f84cd0aaa461209ec66902820ca416d848708ee04f445d414186521fa404c82df10b60b4440881410ffa20cc414818f090604e440d8085077220c240dc003012a0bb48c0810702591fa63f4881181321f6a3f4c32910221fa4165800305da)) (q (ReplayFast.packedGroup 6 0x3f2243fc495093e12848c6887e9cf343446b1838b19d12c466c4934d1fc50c3e19f876a8397072c18780c091ab235473c8293050a2c4246bd33b16c9235673c8aff05122d3a44fc8d5113d099e13388d69d1b2644042890c91ab235414b828b13853a0e2e08e049cf30304565828d1575399e402818d0a0e029c0154821904240ca20ec41d03e9398e06c927c9cc316bc2f24e5f867a0cfc72dc49f248d39566fc8cf1069a37523b5cf830ed6354a71fc8db11b1373e2d68dce9abf0e940c648798b5a21e2681c3891abd1e761c4879c9067340c2038d7e906320cc72588311cb5234e4698ce68f3b00ec3ce4dbb9b7638fc1c383891f4d38fe6e383851b85191e32381fb035a067486e90db1c7d39462a78cfe9c7f1c1442e46478a9e0804728866b0c8e43ac2f285af1c7e34a41dc83b5239a2c9c6f4813302d219ac2a785e50b5e32dc87593eb077a39546f688590852245452a8e5d810a266272ac54f0b0d3946100854f1c7642bc86e90db076a1c14098928f1bd22d5c58a88d71c8f10bc9cd4b1584ce0a2c14b8429162938fe2a78e3b9f3e3e0c1a68d529b773e147c0838b1b7538ce18893c897cb12dc5f2908299f7355c1218cfa9c5f4f841eb4e2ba7ae50526a4cf3b1d6208e47c348db9a92236c6a34e2380ca14922c6d1a70b1938861dd911e9c3f447c0994db5803636d270dc39724e5384e23f85ed0cb61474175905c9c1717049224e09898647fc93946b3853a1acc0d44e0784b6158c834441b88360cd26ebd3e71bad380606e82289bdf011c94b4ded945629141428a1a9bcb018c1d64de3831204c26efc25b100d21e632485ab10f1377627d92fc98e331c448c4ddb89aa218a6ecc1cd1a49203e407935a9baf4afc19e928f09ba09fa6e6c5351b99373e2d783429b9b02b40fa4db58032054481841d183a20d2c1a68f069b670fec1fe8e5a8b1b4ab4212458784b6178a244c58d0912161a459d0ab24e9203e459880e9b5f4dd475e41dd8baa173c0ee4dab82c640c22b1c5630c32201a6a4c34d068e35220eec1dd27ae201a6d4cd510c16355268dc4c1273d203e4078d1a8457037411548c9819603347b2440f881e232411b82431e5935be2eb93d71add31568e98c5490eb21d44144d279a4e0d0a6cec50f0a7936560eb86d10f56172a6c7ced71c2e0fcc76f4d8d897640ba6bac49f21f220e26b7c6051035350613782bb031934ae7658ec507ca3b0a693d0cf0b1d11560a4845490db193c4364d1d84564c2c93e40dd81ba4b1a323c6510c8e1792687c83f1db9343633686690b351576336855c91933a6474f47d391921f4a67fcc571f3d33ce72b8eb9046e3cfa452c50106d9089e996856701c3038406e88a5044d33b6280837298ab40fc1714a31a54a3154518481fa6164f5a280c501103d33ae6628c5c993310ec1ec4c958c362ad2646c619156931e69f5884898af3e0c1a38f8a958b01045624c55a54a3a0c201902a989f18cc8b34c498742312494e4c4d8cda17725ded0f5004916e62dc8a8c961b127c24b84ec960f3f5473e8407204922ae01d88aa958b00e401e8d94956b192432085dc94670fa48094a319fc610147ed4a118cba07823bdcf2b046e38da39bced31ec208dc73740778ef61cdc03b41e9855607a2415c3ff105521ae0c4886a92d712dca14493f8cbe475a477c663224d231e01d8bbc8a5b15bc46343678a5a0d9a126c56704990e5621d8395092e0dcc010849907b9151e0d685468aaf063c2ab460d8cb61832476c45d1ecd038e07193f291d72cec59e857b166521d61fa8874905323ac4148c9491d73f4c7ec84051cc1239e4738e4b07ce3df243cc3bd001a21e2133c26715fe0a3c5a748e9853e40ca43ac3fb10e9239e1f183fd1ca12186430825c91cb219c17148e391c6239414988bd14b5239652082951675238e50b88bd158d23861b6836f093e006485445718ae24b0484848df9bae409a46ec659283d1496983852491b70d2c7bc48d99efe353c1a48f8891af29bc9c48a44829700840a5925891ab275414789bc91a7351c1c48d5481fb03f409748cd8cb215f42e2453f958e2b5429f8ace90f3079c43c48cb919633ac1bd8cf291970e241be8d6e8433169410c486985ba0aba013c4ad0342009c42a90f5004a4a0c43448c99c260d1c13148c7857a089a462c07b06dd230e15e824924f923069eb9192917b0a4414b80c09177198417d48b9820603f401546e78dce1e2245ad2a91e5122ce0e981cd1a4d22be8e983db10cd151e0ce90f689cf19ac2a385d309cd020e0418c30909b087442648ab807e3632453c1cd1e452296178818c8b2328c42c8489f933a263c14689909133125425085989123042c01580d5025d223e1bb921a911319ac2ee86510cd61774a008649164d221e61893e7234d22160e281c3092a31322c8c59101820a5c55a48839466293c1468a8291030d341a58fba90ff20848a7487da0c604b243dc4170ca921e628280f28b97197c2e54877897212f49aa8ee690eb20a4742487399da4d146ef48718c9e19142f0486d8c9221b2437c5310bb90afe15f84451e9921b6282882090d703743ed48678c064aaa432d3e121e9218e402834290bf0084057485da062070a311c61d0c450b0e10e82c290b73af4750823b1c1d21666ea934f19e1214e25090f4903b3aec40e8e58909f) (ReplayFast.packedGroup 6 0xdc4794858f09de203c46d8ebf1e7e07440e68ea71a4913be2c384ee8b1f201c30c90688b0f236c3448ded08522872277c3c51e4d0c3e000830f07760edc8578131251e01b408a83bd03f2070c694813302060c8c2c38a5f1c8e37a2187c3bb000207e40ff83bd076e42bc098813321b637bc08a8111061e178c33684ef239906ce69d87fe800300040d984c107760c820d9c0c503fe163c0d9825521c506ce000858f01860634092905504ae0eec1db8321032a126419a81b28b1f00042c781831bde438a2c7c00103f2030c6f79055031a1c14157844b82220ef41dd83b70cda505c9478eab03673c8c78f40e39e3234aa06ed1d901c642f204cc58f068500561a68d1e8003031400a8255002a0a7c0fc90e310ba012409691d5077a030c9e182ab045e0b7c12b82491c160eec1db8099110200049a8843b1ad63cea000d1d5077a02c401280011dc221649bd83891d8e39949ce90d8813302644098d68802b0ef40fc80dd024a00542788ef30ba60edc8e68f2901861ff200ac1ff076e0eec06e9089024a07e41de86b725ee030c06a9297031a004400a802d1a2e0cfc22581b3215220449b284a1083e425c3fe87b307c23b823fec6231ded06ce1db83bb0b260ef405887fd036621ea225c44b1ab223145e5870118a91ff63d9848520ee131443682811db6347235bc3b70776037409281f9077a0abc8e6866d0186035494b818d09de00545e582bf098a1f142828eea836722dc29d937b09f61ff49ab82b1036503761de8ae503f247541db812d022207fc08a82af0cda3aac06e8113067e47341dd85bf09de1adc0ed88811e522f7469c44ef8c4a207c6de847c83b700940ed88251d7e35a472a8b1109de047a0edcb6714a62b5c54d8b0916e24f740ed4d5b87ca356a68bd0710ae2020a674c4e9232522060928e008d133afc44086889197232c6744509896e345a1bcce9f06f21422187d0890b220c3a79fd1fd05220a1c57f4f3b89e228c47704f2b87b60972773ce2d1e2e0fc47864a5f94d629bc53687b714bd046e08d8f771dce08dc745487790ee42da794d30f26213c9e5038a5114524b9452a4ee196ce2dd45b887b716ed01ee03d83709d570cd49858864883f125420f4e01809212ba6b5cd6b10b1037606e8e009c17044c1598343094a12ba69bc28505262c5a3fac7f515792f1e0298007244e0d345e346899a7e3afc69b868904720d1c5744e019c024c2c3ed4dbd85c608a4433460f9d7e0744921860f039a0e2467244ab878a36f42558e0b1b453a760e68f0c9797110c462487b9e0a37a2307c87b0c1e3a6a5e3cbcb17b2183c5e34e938d4207d46e693269b1b35ac6ea8e03070a37fa6b5cd6b1fc20e1c8144d6b87160e247ed4d439f4a395c0ab8dc4919f3b847d246b78342026441188cf03531adc0d44d179dc612cc77246898d12345a35bcd0706961ada0d4d02503523b7269cd0bf09e1341e96a8d888d6f3b3c7fa82391eb51a2669c82391ad506a611c8f6c80d7210445d4001a03e01ac7718e9d1d9e3b947558e931a3e13ec0cd830b099e12cc2ac80010d6d01ae0d486c50002361c6838d4326fa33c2000c6a30d1201ac02680011cd506a60d493591b193c966c48d070486347a791cf2306963624683936f1a3d3c8e7fa8feb1cd61e6c7674f1fa01e409473e879b1db93c1652d842d14a93b8677081cd1e3d358e08a812c9ab311241b74ce99ac635641c18ce8803b469c00e47db9e0a1f6a713c30906163ec270ac3e31c29340671381cf1a013c760c385ff025d192e320864a9cc319b4730444b80f6112a41dc00d077a20ea107c481041d230e30393ee8c97192c4614f1b8b6643f278cc3fb26e13c5607283d707ba30c40f791bc9e13463494f811523713a9614b828f128538a606e8224866701141998d7699eb4c544e4446188c238a44eb4ce18ff21c425afcce319c2090c67a480d80b2203226dd03b1ee2136a230c46108d62d7a714c45f13a12e1e7148f1d0f363c5222ec45d170d0aee15d82e291533a944548ec69e0f09c415e86549e0b0bc41124f0380b64a2a3bec2e305e21df277ec0950c2d3be669f8f4b06923d6277bc4851e721df60c6877d0ca93bd6484890b0f46246a69bcd65047234da779c2ad09e135fe2ff8ae49ae735fc1f78d729de30f5c01248e591ca11f2777c99d010a246242fd089252e217c0824837a7c220da775c66d10dd3ba6818827325d53b6e0c082bb050136ae0d681c3033a36ac8444bc1869a2f020c2c26f04e208ac0c2818c89b74aa40e184db00ba0eb276bc051284d02ae05380aa9d7712bc096408181020aba75ac053000e0d345e94d5fa4de357a759c9fd02593a9e6bc83e307f63a9a758ced707de3b7a753cf19039e3b6a751c0850a7527f60b2818c90f734dc77a81cf1d4520de87e843d10f627f2160cb4d106e2d2a115c18d058208aa08ec11d05013a9645484bb1fc528ce52f93bf122527f69f090968fe71fcc234846714b91fce4cf846513250f861f087f288b31194233845913f90fae747820487c30f84519840107d528ce1f08a331fb11e863d085ca9d43318c83882ae8fe73fbc3f98fdf07c6405a74fcfdb1bfe0df48014e9b9d9635940e78f0e8b43168474cc229022204b274bd29f10d604b274ac08501713a46042821081c303841144e8f9b9a40ec7b843eb87d6))))) (q (q (q (ReplayFast.packedGroup 6 0x160c971866d101e318c50e83c31f92447c90d83212332363c6d38e730bc612642d085b8901f0f5c253849927c21f7c43743d780020f741eb90fd00de4752341cfd920260c841ca88de89cb0b848e6859b25c6408222fc45f18aa030222fca1705c231ac3358a1b063610a424383b508be2874407885518c61fc444d84e500a64c843414c6b942e286c18d84290cda121c22f8a1d10aa000463187f11136014c1df83a90d0531562178a1a83a31924321854703a1314632182710fb526e63308297137131068758cb718f1309e0c3812e978f107c1a04adb80b21dfe022908482ab176427840b18c8e13c2045c0c5274d01860308efb1d5e022c0e78d451ede2f1c75780611df6022c7ba81cf1a8a153c0e68f43018a0554779942b07d6402a045cadb1ea6022c6a2834d1edd022e062808b0d8a1c747578adb1ea602c41bb86791ede0ff45e391b11c9102c67578f77096e1dfc0588db9023e35f4796477f95b63d4c3bf8f5d068e3dba3bfc08b0d7a41646dc8eaf15b63d4c02086c50d1e1b0436b8f77096e31047b1811f07423cb43bf83be97b30e6c1df4adb9b722b6c7bb811f1d5e12dc04586c10dae1af482c8391072e3d8c7b9807520c221ec23193f095b7486c7ba408b9d5e36e48af8f7680c33ddc0458d4500c236e2045c08b1eea07ec87d8155a21e13c2030cf75023e0182045cf751b722b6c6a28061023e3dda030c4d7011607145698c2700c205545e8408b9d5e3ddc0198bd91e5a1b6482b80730d1e1af4045806922bd309e613830123f1309e0fc92a91eba0d2c7b74bd983ca2f62604c4d520992f6694d8f2c978f3d741a38f7523f63d4a5d1cd8916f73f8c1a69024962333b40108c28842308443ee40d1a57e4aa40684a0b8ace094c78449ef9e7e37b2473c6610b89232e9698ef091933ba442e48c1898217ca45fc48108fe2dea45bd38d063921ee01c921f248114360c38de48437086c2864525815621ec292441b88360632455ceb90b823b92452d0f507c121ee3278ed1075906160c280e090e721cc1fe8e1490e73b0c1f38e1090ab48749ea84fe909735a4465834b069a3ec41c18dca903f121c33883be9027482c582480f89fe16bc6318e611746159442545f18f5a1d8c39685f08ffb0c6c21783528fcb0a8c0d847cd90821f723b7c31b0ebb0f0c7e446d5a39a18942f146b78e261f2a33bc6d503ad194604b909d0eba1a4a307d0691c55167656288aa85530aa455f4587a696007a24ec49d1bed152e81c8f811f320f8c7ce449d893a4b9c7eb44c98a8a41a446044ad8786318c50e449d870e0e146fd44898bb6152c2784461a37a132222fc475090d112e87a909701be04ba19cc24f209501be009801b00dd0c3e19c842485330d3414c42f188c233d215ad0e3100a0ed48ea833e85330d1c6b341d184ea071204fc09f1a3d06ce3058489245a4182054c51f015106261a58fe68187117c5d989ee814718c42e340a18a1e1e8204fc34b1d9d009e2d7926a8003031401383bd031200040e8809f22663ad2000c02705e20bcc000809f020246a417783bd014204a43f284f10b2230246358c81018208e461340a1804e378c013819d035a0bbc000809f0202194417882f3235202042df80a1000e483418780528143000404f8101004e0bcc17791f523e2164463f409f804e0624062812c80db0a640974027818a0ef401384f1000201b43b7813280db00041de8027117e01b40ed82e1004e0ef421c93c309e24bdc2d085d9117e01b40008b05025a475487193d51bb60cd4012888107261f4c6b4809d95da2bc42878ad680db000404e809f05322b92013c0c5004e01b486a849d0142000401380ff00da435424e911f072212bc09840a1800203fc07d82b503b501b600080270202161c05080c3089601b409890af0686018c0d9841e8143161c000802701f603fc08080a1089607fc3b790350c1d02861de80a10146436c15a849d095a4b7442a859d192a206a2c3c001004e03fc33b8587026242bc70545878002161c01346778002009c08080c3089640d42f181ff0c1f16443b5444b8002076e0929118804f0004052860f025a2b948ea802703f2112a013d1d5076e2b940008b0508ea4d44307866d18a204cca07802703b6174445280491d75076e0968111281e4bdc2df87c50fb64754096928f03f2076a307c00105ba04b40998301226916e6464906c8b0f0494061911881c7038c7588d2a81fb044407e44ef8c6217120f1c8e703c509e613c85b9229d12a6262886e80e312dc8a1915e800303140388001000e06241de8131105a2284906805303a213c42df830f978e0fec1a68bd883a304c437f85d9083e429a038c0c5000220b47108eb5000303140008131022a42bc86e813321b601b41de830f087248346ed93db09e20cd42778103117e14441dd83b70262044408a81330b0e096c9c0880f00e208bc2df80b1059608b418888db1d7e074430784a88623203c18880e31d4e074c6ec45878266096c0fc822f0b7e04c408a90af077a02c443b8ebf1ad2490c2c388db21061b0c37c829d0cee10a44cb8a090f9a29b233bc99914161f3453945879e4e21cc1c48d5d0cee3c2a254c1cd09523392277c001215e436c036813102220ef41878439066a13c408a93db21ba376c099920d161a4a5c114801103f207fc1dd83b7239a) (q (ReplayFast.packedGroup 6 0x13220edc00703b533b60038dee99b7001c759458f800e163a66bc0071c5133460038f06906f001c41b49fd800e27f242fc00710bd21fe003887e997b001c7314caf800e38ba651c0071ccd32460038d2683bb001c0ee4865800e219263fc0071bb531e60038db498ef001c6764c6d800e3ce219ac00706691406003850098cf001c63c4891800e2242311c0070c45218e0038862904f001c4134849800e212240dc00710351b2600386c898a7001c8184507800e141a402c0071009033e00380ce9853001c6144b8d800e2e32624c00722e930fe0038e7e986f001c9a84c1d800e49f2606c00727c1300e00393d6964f001c5934bfd800e44aa5e9c007252d2c46003905495a7001c93f49bd800e4a52474c00721ad15ae003856a9143001c8de4203800e080a02bc00700ad17d600385f4912b001c85f485d800e41a206ac00701a919560038654831b001c0c64835800e20d2422cbf32829210e129904a81d7100c075482d94362bb44da893915be197c0c785e8905708c411e8e44903308fc3eb45798086412a111d10f054e16c433681bd278a17842ae8223100d15662798be7140914564749382899f063c0c8847b8002254221ac0070af10bd61d08e5e85df011404541a587f60ff43eb419d800e35bc2cd413da4a61af2075c4010fad02ce0f88ad280a72ccc5a8850f1699012e4be89790a1e258a019c8ab1db9001e0198de3000e466417a82ef108900ce05980330096001c40c920517a500ce02591ef000e505c1bb8033033a073c00391331032307463b8bfd046e0694362868f00a633440ab91f318cd014e90e80068097012c40c8cda809702cc075804b103204f40298bd30066335c4de81a701d6001c19186c10dae206400383770a2a182c1cb8cd0827b20640ce819902523074045879b0962328c65e86bd0616133c4de92130926156463b40eb903230fa059c819186d014e40c819d039e2f4a025c007008e0114416400790322ff440c804b17a6488461b80530076001c60e8c91025231dc09e8c7f046211ec35e86c50d82415c34786d71bea335c84c8c671afa210c8f9400780a6206461b8df52562336c6018c77046e001c84c404b90322ff40298819244206740258035061230dc0e7885d016649046338df519ae1af436286c100e610d482b94270d1e1b5c04680eb105521760ce81cf1bea35f46334843831e20ae1c4878525363a1c421942908d2196c88491c12141206617782f50a9e1f2600082048f874a542f2453783ea373429b47c1849e4a9a0d9c4b303651c8627580248dd706448c746df905220ac43a84032041112609f8449181a3e4a003c05307fa001a35ac43b07264a4c58846af8726031483e8c488a9b15342ed84e88c9b0bb435a909e84e709cc42e44efa59a1b7a245c78d081742c437587c8872b18a427743618d02231c3578c52866f006c0099084863f0e548ff400980123692026c4b724021d5a004c3770012447c6cc4009800a2bd46f08377233233c40269417068a0c8c1908e051be60044009849709320e54121837121ea37fc1cd840b09621af436187210f020cdc24587c0800b00141bd83831baa206418f84f9001206ec6cc400986ee37e4004921d1c09002612184b10c9a1af43628df320b21a8c8cc8cf10f8600240658db701ca10cc1b0839b069606546f04819800a0dfc1c18dfe863f00141c18da48017466470f40059bd622541bb91991bd60e2c8018895037637ac44a838b200635b47378ed3096e00bc6578ffd15ca438c90e900907fe1e6c18f8ff90012002c002881920aa0f6a40cced3032e39bc7b08737019645ba3aac75528491936362803d048631b225ac8a1103101c625b8070876712d41d9422b8c9a08aa67ad23519e9314600092e88bef19a42fb4a858c9e314202ec05d15091436327850c861f16dc187459d8632167268bc0a7262d192e326864a9a170c347134b1585ee2c520eec4bf03b90bce1798f1490ff0e4c6af456f9af235ca115c56f04551296252887e99eb381c83b4ce59bae469a2fbc5f7267133260239042992b0f747cb44238846108426e8340990302144fc4c6b9d3a3b1a5c5cc6b0cc619745c54c6b9672196c59e4c5584863f8a43dd0eb196e14123ebce810fae39a41a68c548fd30e8494e47d79c3a21ec1c88e71072e3a147458d9b0fae1fa4038487ba4363a223ebce890fae342c2608c6b039e17cc718416187224662038c38300ea457c0b084f9070621ec231807098d7153c7444c559a163a243ebc7d723f639a23ebce8118aa3a2c3eb8d9a98ab0d1c73647d7818a3a242a78bd1201650ac1cd8e7106ba37c439c87d70db608140f2929b1c712d76118806096470e4490d4a1f8d4237345ae8e92943b19ac2f049cb8ce2121a4ded22f19ad26860608ac1051a2b5209bc03b026d237e21980e4803b00741ed4873800202941df486f96e62c8c58486f516e121560009412904721cc664480f8ffe43e227ec53509f91d160e68ee68d0721cc11e82311c7a0f8c72045b98002003410185108b4340dc3a245839aae08e469a41858ad60612272c14907b9132e27d908d0f0912b64de89cb0996268222fc45f142e286c18d8a1705c2289450d846502a6139423a8a1f0b06505c2cd84ad1f9215941eb44ad878212b22c1ca170b063f641a286828b07287c0038a1b1046) (ReplayFast.packedGroup 6 0x272c8e6881f0c861914040806d001e006402d80590fee47640b29033020216442a58dbb012101b602f80a50002207c040806d0ab6029e000800d01fe048c21a406d800200340c38055014e01b2040c05f025202040c1816a8103017c0948283014a000440f91cd139649cc07d82e1100204fc04083a11f26476424b84a7037216645de8d8d01232dc45998b7716ea258c21687cc8103017c0948283090e191432b80a50002207c8e689cb24e603ec0338153075a0cac278808111521ecc2788a3116662ddc5ba8963117608448e5870d01221ca409b834e8103017c09380a50002121c400813f23720a0c3218657239a272c93980fb00ce0b84a11906f01021ecc0d681db03ba075c52d8a41121e297452c88bb03260cbc38686370f4e23320eec6d10d9e1c3c3d5879105f62cec59e8b39279623320edc2e1014a000422f8ac7126a2b740eb93930f9503ee02f80a52331017e052805f01f6076c88f91d521c6204c24a886283b70294000805f103e03ec1d091cd05c20b742cd81db17460de414d41db80be06768e689cb09e103ee02f80fb1609042e0ce8de881f7017c8ec80a50002207c24386450c8247344e5927305c2003408080fb01fe447c2cd80ab02ca0f8408581db0261042e05291d902ca40fc88f80ff02024734000800d022a049408588d503ba052c6dd886e83bb13a43b5416581fe000400680fb01560eb468c84491a2e042c0c6405f88ea0594167805e833b0a647db834b1ac1017e0b4847505c20294000813300be0efc0ee92390266503c044854903390776052800100be0efc2a780a508ea077412290e3056a08244128025025a2b9409982dd10b22e8c08a828303ba335c4378d690712047c9ce823b21b220fa15ac32124360d1424a88631fd60d2c6bb405f856a017c17b812d022a21a409942b5876a04b408a90e3026611d4170866d10aa13f476690cf15a509160b4847503ba017c17b80a5000204cc0968245041237a4831854f077e13f41024209825a044c242847505c20b3c648405f88ea029402f816923aa07741048245a4360d14807420985c211d402f820902d247540998283025a045408981dd014a121412282ab059e32446f485d9004a13245654245a1c6091401282c1056a31fc0299022858337a46b4854f00a5091644c884510c637a202fc05f04130c04104420d900a0cfa104c1690265077668c8ae5186d05960b282c080bf11d402f81dd022e109485e8f1b23a907760ee828305ba11d4170800116ae0b3c1118421030e30dc66b820d099210a45ac895716a62c045238b1f0b0a01a4104824507ce34f2264cb4916962c7437a8afe884305a4096405f88ea0b842108b570cda0b3c648805b0226017c66d442185ba0774750847502ca0b7444d800100de12146144165822e0004006812d19b603ec07f816500be02ac6518423094243f2160c117084210942d983d683bb0b740ee42259a4a31aa0eec475036a2d5c16782e10cda05a409781131922061c61b8111014a04cc8cc8223044a083427b87d30ac60774264887283bb000400687ff03ba145c099919908ae0ed416081e300a62072160c68316a2014c16044f798ae09a64158d0e841b2b342148aca83b32ccc2148b34836b11d4000800d022e42bc33d810101f603fc61f879f0156108c87e84a10b664bfa0d1ce950d3604263cb853c80072aa4000892700060a0c1568a9703260be400089271552000c50482ab15160a9c54882ad152e0a0c42887110d3608845508d6b0e1e1e4c38686ed0d9e01a4331853d239615040ec81d7096e05e4048863709ee068c1348109041a06d2001ca091552000449380030cde0b6410082db05aa0b1c4d38aa715562a2c0cf8a93031e196c2f48a9104122a848e491cd075e1c0c22b87f91535000e00091f900050f3621c85ab1439000e54b80031556197400089270326282455483cd0b622a4414582fd040a1c4434d8221076a2a821e6c00115520f34102400395521b5455486650002249c54b81931412000c16f8a8b033e0a4454882f90e1a1c44376869b04422a8455285e10a4221742ba8204954b2aa42d78aa5263e35624dcc19313712aa66af8aa91ace28241008aa70cbe2a840008927154e0efc2f480a5031e269a6afcd6715522a5c3308001124e2a8404b8d5f239601a45044d67876a00046b382048f9f045c21087cf0759359e5548d67076a10b455283af1ade2a6c5538001124e28242788069000a14f43cb869b1d2a0b644d34d6f822e0e841d280dd0319359e6b38d6b876a2a9a6b3cd67152e0b546b38a97141214e42788aa915160a541808f9e9acf00044938aa90f9a357e14b8a0890df21bc56b4d5985a22a4a6a2c65b227135065769257176905562a781548c37186c32a4d3b896e450c0d3485b867e0cf400d906f238d03d642d80f50fae34e611b806081eb08e407a4d35896e12cc75e4a3394da28cc5224a19a77e2862693cd271b8931ae6358f829a573b8c0e68f209a4f36940e68dac9a4b349c6928da507123b8a693cfab07123712692c1cd1b5a0e2479046b585361f5a003c0070d6909ce00382728f87001c3e14801800e20022dcc0070b711f8e00387e28837001c20d48c9800e2322620c0071881183e003860e856b001c15a4099800e02620c2c007030934760038d4088c3001c23044c9800e))) (q (q (ReplayFast.packedGroup 6 0x2f8c5fc80b7009a076e1a68bc4809b02dc0b283fb009a2fd460084b302522fa42e0823f03ba1c5c38d90590f02061c2c481db17e1077605b816500820fec5ff8c0125862fc40dcc34728562fba026c041016e30040b283ef0792013411f8be917f20d340948bc4827b0d345fc40b782ca09f425980b7027a00ec1c48795063a077438d8775047606e46548cbb07260ad2104c48308fe2dac1a383a1193d06e605b813d02ca09f4259838903ba06e41158209182632ac25981dd069a0d1c5e78c9d0533010c045422b807612cc1c4831d0e361dd411d871f0d8e1c5c82b8c35035608bc11c8c7521220ac47438c648373059413e80b7027a00ec2598389063a1c7c36384b10e361dd411d847f037230d41c9843b16e506e601d84b307120c7438f86c709620774616413d816e09f40b2813d053208ac1c883970582039c0dc42c1827a0a64115839118264834658422b86f20a6409e80b704fa059418f911f0456306c11d87750f0e3164605422b82ca09f409e829906f20c7c1e083990456090c1604399816e09f40b2823b0eee1dd436387870962316461241b9985a32b4609823b037212c218fc31f243632c21bcc299027a02dc13e816506f232a41e487570ea21b1c3b9823b195a0e5c88f8c13096230b21bcc2990722486c1a28cbe856b120c2408b711ade2d9a14cc13d190a02dc13e816518560a641c58c8f056a322421d837901ca31ba1bcc165185609f405b813d190a0a6415a8c890716323c1bc86c30f0210ec23f82a50a1e2ec42a78c9286f306ac11c8c2318dd0ad601c847f07921d543a7804d181e1d941178239047e31bc63d80d90c962a1464582b50b7e324c24484f10a8a195215ac48108610a6601c84b3053232241e4846d0eae1d4464786db0d221b1c36b8393035608e411f8c7b0602048c62f94291d0e0aa48f942998412323c87287750f0e316462f42098c7611fc0b8817d0c5e0e4c21d8211076e0ed44b38b8322fe295a09ec0b702ca09f4259863b090605c40be862f09f20e0c1ae873920b21a443638783027a08246154167875e2e4209ec48306ba41643c187390d8e1a441c184f9096618ec0b8817d0c5e04f40b382098fce457c8bf851282cf4f5461c413d8706120c1ae87350eea43943a983c9197630d4241835d0e721b1c3488383007212c40d59219183608bc0a98cc8816f09f40b28483053202dc1049407191e447c1c88c3502ce32b205bc29904fa059415a80b7027a06ec06d8379190a10ec1c9923d19324a4c2b6848518910de62418c2b02cf0d7439c86c709664ff209ec0b7027a0ffc60793d5183d04f62418c8b072e447c18f8c33183232ac09e84b0816f18ec241817102fa18bc01d83fb06f20e4c655835d2776059c39c917f0d8e02dc619437987f6101c60c80db063212cc241848506f2414c655843b252630a21bcc4830c0e16140b4847d186650440d5813d19550ad615a837900760fec65c83890f290ad61cb911f068a0ad41ff8cb886f3322c1f28c8886b7120c24092c48583120c61a81ab0d7a41641ae8cad1646334a15acc1b073a305214cc16504fa0fdc200860b0966120ca028c8b223e0e448298caa84fb09f466541e380ea120c23f838127ee078a13ec27d192e0b0414c8bd719b24d8426082b519650a6613e8c9705820a641a58ca4858305941ff83f7184206ec66a429984fa325c57a829919650ad603a827d192e120c23f920b06ee0e5c1ad8cd50e6a1dd40f190d518410a6603a827d192e120c23f8cd909820a641ad87350eea435461081e323fe335214cc88f19b109f60b284b919960fec0ee8cd9196609161a38ca528560d345eb423b87164392115cc2d186a0c7c617421189062d9a104c3fb281107a61a38bf883c711fc1c093f883bb0df493d90812169076e2a9923c83731b1c3bb41b58cda03b20b2c16519bd059e1ae90510765059661d816502ce326c1a68cce830f0dec1ac4167980a33742608167164632d20b3c16509060d7439c854f0be61b1c5e18c5a82cb2f6c0628bdb180a00e425b8635090605dc0b8862f02ce0ddc66e91fb193605941c98cb506ba414c39c90590d221b1c38b921922ba20bc85a4165a3f6326c1cc942b02c9059e5ed8167193633742a78bd1077e19b402f91cd02ca3c0c1d4941b1be2045c628862303d21df20b2c165194d059e9078cdc82cb0d1c66741438c9208ac13e413f8e861da41cf8633086d04de87391a50cda1b248e641238c7618bc09b8123167104de24183b51661048e0918483076e2cc2091c17102fa25448bf8a40820313bc3d840ffa4be07c444a40af9a463b2a053cc37195e0eac1df852b0ca64b6c1ec40a5841a0cf45938143219d02061da820480db07d4a09405f85b2017c040812700da31b4053800f000241f405280af236a0812057c001076a07ec05740fb912a4f8a053c05f000201b40b38bfc8103017c040818700aa04bc07f90848103017c0368081014e04bc0da8101022a11d461b80fb014a000416c82cf05ba335c43981fb0a9e479c83e836f0246078c04888230e8a117a091c9ef10de3dec6e2410180be01b404080a7025e04540528001076a0404008847505b208147478d7506e504060368081210a017a048c1e310461a0c11887b91c850206000800d001e006408989fd0fed01b607d805f014a0004006848724e6) (ReplayFast.packedGroup 6 0x76c01f81b90d5e30441fe82b507123292091d273027a02dc31d848302460ebc1dc8149028a279459f8d2d1725052609183b9075e0524939863b090611fc5a18ba11a5a04f40ed803f0cce1c6c3ba838908fe11bc4638c64824700fc0ed8149071205941da83b70245059609e82108247012c1df83a123b200fc0ed8149071249cc09180b7090222fc5be814502ca27720a4ccd90096076c1228cca827b076c09e81490806330a0a4c13d016e306209ec0b702ce076a025c0b703b6012c09e814902cf0ff41fa8c1a829300fc02581a1029249ec82c8717016e076c33c81e3180d052602581a1016e076c01f847f195a304c0ab840308de1dd438d86671965012e025813d995600fc0ed837d199605ac619404b827a11cc238845703b6012c0a483fd007e076c1be80b704f9052601f81db06fa00ec02685730c7618d4241818716ce2de430683b516e9012e09e847308e2115c0ed803f009a15cc31a848302e205f4317814919660e245b38b79076a0edc308804b0f7a0d343bc413d83b600fc09e823b02ce11fc5b94167890611fc0b3413d807e076c01d817702920df409e4149816e076c0a48c1282ef013431d848308fe05c40be862f02a6189423e83af07760ee44b88ba122fe298a0b2c63b1a5905261fe8caa816f00fc026848308fe1204000805f029202dc8fb8b9912e227a46318117010a42f48738b6b0b6e1a9c94e86ff0b3502de02680b70aca425c09b870117c102de02680b70292039c0b2847108e607a41e98117026e42f42cc859b22461bfa0b2c05f0eda1134104864921cd05260b283af016e079c02f804d0e0205dc99a825301b605242cd81378b5e04da0a4c117061e0004006825902061f3c651833b0291094e000800d18c642f4873859b06761924081845482ef039c02685730c6a05dc0b8862f09022dc4a0e8afb1701079e05b81db047600fa0b2c3af00be000405b81db007e01348fb816518c6079c11dc37d071232ca0f3c47f16e62e14217823a8343076c01f837d070e32b205bc0b703ce06841d083b5075e01342b9863b0c7218bc24091d9239a2dc45be8b7f085e4e620d0c04d04b60682104c04d0ae618d4241817702e218bc2408b8f13ce2bec5cf41a1816e079c0268483090207740d0800123b247344b78b8f16d22b845ce859b07720b6c2178b9b16820a4c3e641dd80be42220d0d1cd178d02de0d0804d247e094c1d1825f009a1214601803f041232e46198c73016e1d5c66386c705ca0772104c03f03b60e242428393009a0ad41f18209088211cc3078cbe84bf013412983a319ea3362129c04d247e094c1c981e90ebe41da129c39317962f74242822b900a209a0f4c1db090612045c7831b16d1079e0ed803f07120e1c66a41a183d201340ed831922ca094c2b39037034208ac0078043058216c4169859f0bf2199442785010746079c9cb825f09a24ae2169c04d097e3362160c2530ace464c20f86e5257108ae8b282cf108507a602681db063207a401f83890456459481b82c123a60ebc241847f090241c45cc42c1809a076c18c81e9007e0e2411591650562094c2b380d9034200ec8fb8571088e0d8c1b282030582054c5fb82d3100e31a2160c04d206e159c84b812104a6422400e81310682209c2eb841e845701348b2903704560b0400880791416210a160c2530ace40dc84b85bb02420b041d0842485830dc468685008457120c23f91d3117e2dac1d0842683d3094c2b39037072648fc194804303ba042c83882f483bb0e4c4039193268e163a00bc5d5100e158c4de801683b700fc0ed81dd03d20ddc1c8822a84fb30840b58c0683c730d40f18c2c847730cc655816b199508ae6588cd902d630e20f4c04d282e076a0eec04d03b6130c0ee8391064107760ed91fb009a130c899803f203e077490e854f0be607a46098bcf195a30b4625838b02ae073c8af86c50d1e47cc63041e9870605ac6038c3503c60fe461941dd809a44cc0ee921d19a907766108cb303c60fe466541db807e324c64b854f009a12fc276854f009a12fc2f98c4509e21354641835b0e461b1c02685d918f630ac0e6915e82d7120c1ae90590f061ce436386910c7605c40be862f096e457c3f3917f20fd059623f848113ee22fc042897e828b11d40a2816a827b49ec835921881a712fc604403f809a00fc5ef80d322662fb2069c00117f200fc5ef81e917de0d348d88bc4816f157c06983d0807f2ffc5fc813d17da00fc05b8bfb07f2076c0b281dc83b72fe409e81db17d90596a15822a827b02dc5fd83f9009a120490284c3178a0d2c5f78af50642411c5f88377001e30041ac8bff0e6a135487887670762438421840b7809a02dc90e8bec816f02dc1fe8bf8816f02dc5f6803f027a2f1411d816503d22fba11dc393045730040c38bf082cb2fb47818c01030e2fc43f483a109ba2f742428654827b02dc09e8bec816f4874026c0b7009a05945fd93d517fd059605b823b17be30040268165080a08ac5f88b2317fd08ee05b804d241a2ffa026c0b7009a2fb2115c37f0ee101360b2804d016e2fec200822b00822f8a115c165097202dc6008bfb070a22dc87241b9869a0d1c5ea8bcd074213545e58506809b02dc0b28c0117da01345ef803f080e061c5f88bf917fe0d340dc8bc483bb0d1c5f74187830e4204961404d816e)) (q (ReplayFast.packedGroup 6 0x30fc183806f087208a40068b0d002e21c422b805f20fa47ec1d783ad06e605343e9809d12722bb44da8ad70a7a1fe43cb430d9b9a504a10bcbbd004a01343f886c907b900d6092818c805f00d49218d15005e3682055d01f018a02ac186859d042e0efc0b0c397239902ae2ce8217203e47ec0168341001a01bc05582ef069205841d64349a40a1f121a0c0c5203d0c3680f859d042e0ee48cc422d83260be4388869b213a1c545444217958a368401b8e1083b704e48d54199996e138a0cbc117017e10920b2c0970ec20592046c2c1184e089a028ceb71b8200e40cb808d1a9e179c79780c5001a3e7c2a791fb00de06642f984ed08722c34410939f1efe0ddc77f84c71f12076c25e80511f42085c35e87170f0606ac33c9429045e161430388071f45085e27d807320ae124c33a8e87042e0ac41168f3c8333179c0468d4f077e3e7c294939f09da13c483e91cd09a619b42f0865517d60eb467a8c26821b19b462040c7a112492a046c0671f3e353c1a08dc1005e179c90d8377072e0e447ce8f8d1f4213e42a788c11a3613c421c84ed1dfe3c442d6819923a201d418691330046055c046868b20b219d41af810d018e10cc64a43419a9e3dfc32385e706923e249cf8f9e8677236455988da863f160c689416382c60632189c5fb118a0dbc9c88cc103190bd6330865d177d00c612181870061012e1d4804a85af16944dc42bd8caa0af460e42a5849e4a7a0e4c23f16b903e66388ea501f1056663c81c88107469c83886c901ca020c0ac888681f324644ae828b129100f607c8d9f24a20a9401180f9018a20348fd8d271b8636fc1f6803d240a00c2152c02301f2031440692050062371c25886c30f02370c202860b054a36c407283db23324afc2a140f9a3f64814018925105ae46641bb83910046090c01b84b10d8a1a3c6a180f9243210147c742d7a3f63ae20dcc03702ae06e2018c0311aae47ec7d640319d7a008c01882f51f523eb42608dc902ae2c8c7ca838124321a443c48faf1a6a01c483f82d71b5d0bd69ea8fac8047395c17a802327aa392a011ce591b26395c2a7831307120c649cf8e0f097e394c6d980228627394c1a38e4c85eb067472b42d78a7217ca011d0991c6a383c3eb84bb01ea0b5c24888310046308c72742d78fae383c725804101ea081c33c871f0e321a4436b896b0c160d846c940238b0a124446f802284c30c6c24d403b835e1ec431b826a806b00ec01a804119c507f60fe818719f507f6689929119ed07b630c861f0ca9048616b81ed077a23e44c98261024227742d28069137227240fe89a305ea1d1c4ec42f5876a07b216bc12105ea27720f6c12113ba0984189826113be0b5c09089dd0b4a172c3d78713063e07b44e4431f85ae1f7400088f8862710ac4ed42d7863e277c18989c904c2264c14a89b305ae0d044f1431f86b20c4e19d826082430984189831f137e16ec0908261054646940f690af03fa22d218fc261000223e41ad831f1392264c0fe8069051e268c0d783b503ae276436690b127a50c7e18f826086b709840f68313863e2722187c2870de509864f0826113be0c3c4e4834105b6278a187c26113260c4c1ae89d906b60c3a1aec26105cb00045ec42619326000447c83b513b201a413089a303fa272411086930d321d0c38782e506b70a2c14889bf037a26ca172c00111f2064c04b82fd05ca18b489889dc84c30ed44ec899304c20d6610089c884c3148c00088f900d21ccc35f8261137d0d0616a82c71366271493985ef08ae0d641a090e886b3196c3dd8793214207dc4d143418b0a276a0f6c1ed13be00040fb88f91346025459793bd0f2206b43d3818b13ba37f44df86dd132507b616a81ed13650c7e00088f9063e0ed44ec834105ca01a44c9434185060a3467289be863f0c7c19dc29713250c7e4ef800111f21f3421789da86270c4c00083bf0cda318c09b81588627277c000831311f10c3e4ef800111f20c3c189c9a30416264a187c00111f2277c3ee870d0dda19b44ee853506264fac18789be862702b418989bf054e04549e288ad02850c4e00088f90fba1c3437689dd061f4714184c1ad1b990bd621489da85cb064c04b81e1213a185c316869313c21d0c8bd87f082330f646888caf003604649b2828085a7016492542c1822a498a15ac2490fb509f62a38ecc817f00040068117215e439c097805b20fa02fa13bc3350049097e42583c484a70edc1de81f91e51091600c8e2284770aac43d80f68457152432a42119fc20d346c34015802a3b1a04cc6490b5e0262104d2050bc507a66f0834b19e1079e70b84071dbd078e69f8bc11df1076e184830b1f650686361848f0cf900f601e81a083730c4c345921883431fbc36286a30d7a1d3412191eb284a118c83a4187847a20620bfc4bf137a13b20bec27709be072400d8b8c82ef0e9c19e403f807e19320b8c03f20b905ae01f930482cf00fc8f24165807e1a120a2c03f02fd04f601f867e824700fc35d40eb8c42186a05bd0fb10f9013643a88290dbe03ac73d404b88460cfa01fc03f03b602dc025804d18320fc41e587530e36199c665404d82ca04f41a381da8097059409e804d0096048c0a281db068e32e20b2c04b02460e4c0a4c48507422f2c5ee822a827b04f46504145872610ec60b8460827b012c0918393016e) (ReplayFast.packedGroup 6 0xd820a1c66d022a06f4153814327d50516529806901e22ccc1da854f03f62d9c00181e10e660a0c2ae8b08820b19b4000896301e22ccc529866316ea0ed40fd8b670006067c3998b0881e3294c0ff820103ee258c5ba800300d2025428f82d90242063c5d486090c02196c5848b7716f20b249e2404ba1122f4c08280db0095039691190dd10c502ee02f8324800f001c02f899a800f02ec0a280291496039451e8001122e29b40038a8108d2223435b87be800f051452580bb0052001c149841a800f02ec0148145149619840728a3d000e29cc2d28a6d0856000448b818f05fa4c349148711150215cc39685f70a4e29e2072c00714e602ec01485a514da10ac0008917031e03945108581028a292c149922881cb0b34540800714e602ec01485a514da10ac0a28a4b261a4abc476884d14f219240a782c28177001c0a2866d149602ec14180e501e2088c76a40f1800e29cc5368429028a292c17391cd0002245c0c781bd145e043c0788471075e29e40b28a6481e3001c53980bb050629b42148001122e2964005826081cb29cc536842900021a9c3808a59001629e4053876e8177001c5398a6d017610a402840bba39a115c0a28a4b000e29cc5368001122e0aac1538a21145e043c21480bb15021a9c3808a5914f2021409d862b231502ee077865d23da161438687110e1603c4374875b0d5a1e2c123840902be050418d85eb25f9001e0a28a4b000e2a040728c630b5e0f040cb8283017604dc53c40e5828a292c08b883b005203941418293255e19ec51091a7043e16ec0d89071048a040c2ff83ec81cb000448b818f028a292c0038a8114da11a42bd838111b9001e536800701ca10bc01440e58e0229e40a28a4b14da318c2d780e50b2a443c5108a2f050a15fa003c001122e1a9c52c80850e0229e4109866914da076c63185af0fe2001c2ca8de714420d5c0778a651b2e4cd441b41db8e0229e409d8001122e1a9c52c80850426115c0a28a4b0052076c20dc2df1441076e3308293231505160008917031e0b6c16a82c71502288451e8145005219643e88a6c828b0b6c54082c7147a17bc09c82e905aa28840008917031e31449e281f714e628bc506810f03b602540a287028833294c14b8b768807099c1418001080625ec1d78dd712da469c3db897688070ebc14182671bae469c20180670a72297c14b913b1729100e00089550806025c20644038002255402f89cd031e019c201840d875e2cfa203c0430cf5100e5a7851d0c01100661e8f2a87fb43ec62043ef80be031a1f6c18d114213921f3d02f07cb153c1d940c39766030a1eecda503a633c2004c0091c050f6e2f7880a82cb128c09d816487ab11ac3fc43d3913620da1c0c631085e48a207ac26d0a5a03fa030c0f500c208fc1c04359831e02141ac43d1852e1bf417e863728310f2e02f8377081a1fcc4cb846b14e10f26a0b85f6878f0f04631415d88d605721e2ce7907890476436811c861b15bc18643c599de340c6c143bb921a06bc49043b7811e07d21d9c01709e109fe8d7903284f709ec13f43b19342235c142829316310eae0e483c682fb190c0be4273830209ca1b2c5ad0f85037e06f836485eb198c17a417789b205da122c00f0489066e0cd84ca874f049c440439d8ad63a5a1cccd2b1f5509e608a8278802b005476e43878ad2106a1c0c235048238320fcc1f91f590dfe0118e19039a38b2119c0231d72090c7d640618fae018411980f486fb000450a890708be289450b81930cba263417f846b19c10de60fd91e686cb1064429915a83f3229c77241538cf600049db8c3d07aa10fc19a801317fa455a014c153150600a4000805f040224644ce8a7f031e196c16a80c114de1f441638a3e82a70b6c014c02914de054c02f81f886c7143c2328c4f2191054e526802914fe0b844ce91410e22054c52d84670ff2000448c4153949a00a453f82e1133a4504526802914fe198c1d7927914cd00a6014805f133900a60fd802915060ee452d83bd02a63bbc526865d12324534507402986c6054c1de89191dde0ed45338097005211cc5378a7b063605ea014ca4d076a299c1de891902a63bbc0fd8a0f22d21a4c3a1802922a629d419591d886c70ee452d41f9950629344ce8a7f06c606442c381f9141d0d8e53f8a4d12324efc5f38a67075e296a061c459018627d20a6c14d0241094e12983be829b053422e8b7886c30c243ec435f835a07d21aec51511c50d6e6b182ae813302642ee43598a1e35121a4c05107fa008a1a0c7ed1bf10c366ae8d5b1ac909ee88385b52319085e10b8b0315a20a245b042179a6e1fd20a6c46908c62dca062c191032623d205bc68903c608e457440178cda031400b82ab0a9e02dc2cb93110be6053461382d504f5053600b825b016f031400b82ab0a9e41f4037800d010e21c49f590fb016e080c16a818304f502de0628017055621c404393eb21f6153c21c806f184e4b640fa91f8802f153c21c8b0d018a01bc8fd800d239a005c0a6828302520a9c15680b7042e08a418680c523f6402c3e993a0829b0314006854f08722c348e6801720fa01bc04388710bc203b49f585a31be205340c18203184d0536062806f0a9e10e4114844b001a2c348e6801723f630fc13b814d077e11dc23887d315be2bb455d8aeb1c262bc20a6c0c5239a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f5490e87c480430084008863e809b01342f1913309860c9c099404d8982435409991fb0411006e15c81b7223a0694032804d20b64f6c0f8801b00ba174c5e8405d89ae00942c682810a9a43d2026c0b309ae01740268275234e0a8439088e909d209da059c025009a071c15d8275234e0a040f880b3023210fc62942bb838e009482d93db03e2006c8ea886480cb06942a784e11d9a40ec95481a5004a013402e80650bb613a40c6843f05e5071e2ed830506b501960e3806510220094026865523aa13aa0f3c1e71aca33f41ff8d5c85730f940d24281804a01346068655087a232a0d2cb07034a31f20dbc1ad036e073c14082b905760f947f142bb835a073c15c82bb07ca399215dc3ff07ca2c1a15ccd5d26f23a6a140c1b7039e0694583854f0766079e0d28832836f06dc0f38ec482c706340b182bb05010aa66a4834d063d05260a4810a84b34d2c29e4253a6522d92125c48b165d091e33b854080eb35546a3807519cd088e08590eb164d087e2ae85b10162474210ac0b10bc9081690d921d09fd07fe0029006814b02940858321068a0c8c24b901900220dc400240a5964e08346468445014a11f20a6c2590b35030e061814c83c3093c023832883b7011c02f904a837b190415b40cf8ba60c0427380cf05c506e644e8d1c836f069470883ff1d9506c61c48c868147028c2c5419b99fe0ecc71f417f8a8a0e8c129417387ba37120b5c0010d4e0efa038c0711f21059e0218129000200343f183a51121057e16f83ee81d73aa411a8ede81630f94058854f087205546ef8132816312fc05885cf0fbe03aa058c15507ca04cc89980b082af1fe442b412391ce48c48c740db8326064447f40d3812e14748568a2280eb231c6974037806e486c06980db0baa173c03a808081b700dc90d80b081a700dc6aa921b1a8e0e141bd8d510246352a03acd4700a20fd41a483e31aa235348fb843d11d205fa01bc0d3072e0e446a88d4b00a244cc90d802306ee339c6aa83f9006e055c03a921901b61a2c6a6905927e2448421980131989034e0698e3e82472c8c1c981491c7d036e06681b8816b22941f080db009900fe027803f05aa0b1c16d81f705b2271c00189f5136a17bc28f865b132e088c628938b13820c3c4f6403f809e02d416382db03ee2cb44be80030272063c04a8a71044631445d78b13021e00fa05ac04f03ee000c28f82c705aa196c303822318a202d44a389131272253c4bb81af050e3ab205ad1cd08ae013c0fb80030a3e0b1c32d82ad0cde063c279808108e20ebc05a85e30bca15cc2d1816b175228e205ac04f0006147c176865b0c0e10e458684d1209e181432a878d0b46048c0b385ed1651013e000897900be27c4003804f15da02d40af819b02e62edc8e6822318a211c45878bab01020a1c1ea86f1263e06f20cdcbb5009e05cc5db8d410b36017c4f8804f15da02d4003829502be10cc000897903360a8c7d78f311b9234d403984fb010a144c3ce80810f063e1c82c93f107223e520cdc04f15da02d458787a30379057e0af817385b602d20afcbb1176e17b402f89f108c6013c57680b5000e00044bc818f00d2057c5c98097017a1a4c34a87690f164d2487683c1176a318c11182c717562c3c18a8b2a82bf017c0af8107820e47320afcbb100be27c45db8463009e35042cd84f12056041e1d7847c816b013c5768007000225e402f89f1031e2d3414882f90e221a6c05a8221172608140c78e9105f102d600081ff12f1013e10f80b51756041c5da8007051e0b7c5db82d500be27c45a68abf0e1a1bb400089790e1247140db91a30e161e2c37d87110d5a076c32c88d105962cac2f7804f057222c410a9073033502d60838bb5000e087c14782df176e196402f89f1000225e416a8b4d03b62afc38687110e121bb435690b1016a0214040815f0aae039c8ea806703c206c20afc28f02ea05cc09a861700762c440338d7f000502d691b815f02ea039c05a806723a9087e16a821e848b44bc397909c843f2c3c14f8107176a0b7c5db865900be27c40008979169a2afc38886ad03b6087c91b815f02ea039c05a80672595087e16f8bb703b6017c4f88b4d000e041c5da82970cb200044bc818f010a087c1658b2a843f2afc385878b0e121bec38886ad0bde0aa41ed82b92212477483986130dce1e120edc05f13e22d3455f87110d36001c000897908d6076c0404205875e02020dec2c71655041e003800112f201a402f89f1031e473415581bd08ae2c3c17582df176e081404083af08e22e4c5d88097213a04ec349813d020e043c0988bab002e3982102c05f13e200044bc80851d2a1a5434c86a90e1e00044bc805f13e2063c8818abf16560b145a641ff80d2001a0edc22103630ebc5c9415d810a05720b2c165033f00044aa416582ca153c5a683af167e067c3538b50833f017c4e6818f012e147432d917f148905962a78b4d0102059402f89cd1d2a068c34a80530d5213c48e6845708e6476c5a5416580d229120a2c6290c6615020a1ccd1096904161258cbc81e3017c19c408181e22ccc00089630326294c0828b770832463c388869b04422d9c040800112c603c45998a53020a10640c98b77231e1c4434d822116ce01a43308360820b03c4599800112c6064c5298069020a051410283bf0a6a02b40a18b090516) (ReplayFast.packedGroup 6 0x6a13fca4100be0484267847b1672098600e8ba921e6365454a8309166105ee034847a803b2ce423d8b8b0cbe05ac59d4009803a2b44004844b00be26c40c782610d4e05ea130cad50cb617a450a417b803a0b94004cac90012112c02f89b1031e05ac56a801d15a20ebc563850f010a09fa06dc72506a100265648009075e2b1a004c0c106ee017c00489b0803b00741da8ac8803b112c02f89b1031e19c406d8ad507360ee42a48ac7010a11ac05986930d2a1da4354873d0a7e440c5618acb212a0c6c1c6835503f6219c8a884b3082e007206dc44b0772017c56389b11596021406d831b01820ed42178ac904c2025ca0b817b0bee2b3a004cac708960214565842f04c2486c004427fa17228520b5c2df01b503b67f28d3b01c5036e076828305c21ae433282a70dee47342fb84570c3a013426b80a701b6064c17c870d0dda0264012808102ae26d44f682d104fd026635c91cd0c3a013417086650132153c44a88550a6a05aa06dc0a709a61364012821b0252021406d830c89b3063c5a58a452252020204cc1292112026408544d789fe226c44a44d38242273418d89d1139e029c214875c89a318dc19740ed81da019c35c86650bc2178c2a780870c4e21c4170813321b642246e78285075a0e4c2fb8bd30022132e586837281db1ae433280870c4e01342f085ab0b62178c2a780ed05c20ecc0999089212e373c18689ef06750a1623b8224830306040c1812f187e437201fc201007d09fe4e389c1050a4c7a0a1c11504fd02ce0c780b2820b050c082403782aa00da0bec64f02f90f9e1f38d8a89930a9c10f433b8676042a25bd3e710b50f3606c85a083570f345f941a1896e06ac0d09146896720d42598864898f02b43e4422b8aa208aa261ce330392038a22fc6b1065622ca15ec30305790eae22f813081d701441d580ea880f101c04544c1885e230a154c1c905520eaa25fc19901ed12ee6e28e831bf10e567d2902b0b82407210ac66f042909ee1ca90ec81e703cc13d41c7876604ca06dc069148100160029022800300040e340cf8002036a006c00d019d12d60009254807f000401f411d801a04721ddc0010775031600080c48953003425444b380024b6a258c00d0aa9029e00080a6895f000451944a5800220b2251c001103d126e00688b8892700342924491800223221d3c00d074d06fe00681be891f000477a448b8002217a244c00d1d750fae00083ea89070034775448180023a3207cc00101f111fe000880288df000483e40f7801a03da236c00d1011119e006853088c700045fe4461801a144222fc00d095d11760009324840700341014459800224e222ac001126111360008940889700044994449800224ba223c001127500ae006802a888b000448a443d8002241221bc001120d10d6000890888630004478442780022432210c0011299107e000890a8837000447944198002247a1ffc00112390fe6000892c87eb000449143ed800224821f1c00112210f76000897487b700044a243c1800225ba1dfc00112e50ef60008924874700044a94385800226021c0c00112d90df6000891286f700044be4379800225ea1bac00112ed0d86000895a86af00044b04339800225a2199c001126d0ca6000893c863f00044b24315800224a2187c00112550c2e0008934860b000447a42f38002246a173c00112950b360008988858b00044a142c3800223da15dc00112010ae60008948854300044c242938002261a140c00112ad09d6000895c8477000447e422d800223ea113c0011205089600083be841300044c141ed8002257a0edc00112b10036000800c838f001c50b8a25120e26341ac8a12817f02fc0da41b7a26600f20d3ce7d1cca0d1c73541198a020dd41d78c7681e7422425290a881c30a441498028819b01a477e40bf81623982037d24d070613e48bc406d8326096202ec3b923320ef4037907d0232017408a9107206616d409780430f8216e202ec0cd0a9e0ee41de83b5017e04644e5805f0a920804338800d00da178c875836500ba060c5e5830703ea08ec021885e80bb03342a783bd017e0464037907d0a9200345fe8203005a309c0fa89cb04020ee402f806d0bc6054c33d8d0f00ba03cc1dc83b514aa3c9c214808080bb343c1a08593044a069c35e805d07120384811406d877a01b407c411980b242140218307184e1c141bc40f398d607347898347102d01767db8f0d1f9a3ccc732830b00b9038629c83471fe63cd41c48ddc819b02fc1dc91991ca102fe1da8f471a0a137405f40b3810a461a052c5ef0b1501b69c18065913e02141a0405d819a3b5a018c04d2399008e0188022809b0134155805d03b601b402682ab00ba4f541538001001a038411384a709323baa02ec397223e013402e8001001a0aac05993d52506013402e8001001a0aac059806527aa494405283b5111102963f88001001a0134155805d016601949ea80f3072e0ab414186230b562b941da83350cd607ec0528a17126a01a449a822d158d03ce1cb911f0002003402682ab00ba02cc03293d5156a5004928866b072e0ab41918345001e004c633886525060df429d83331e2e073c76c40b38ba2175c26181ed180602243ff80f280db00040c18ae5008a2ff2032c04d27aa2ad415381bb00ba0004336925121c62b94569806c80bb)) (q (ReplayFast.packedGroup 6 0x12140928837015e31745e840af89aa07741a14099800204940088065223e018c0578099094612741e283a1069a0d2c0b68fb50716372a057d1cd029205fc44a409982924f8c02540638c82140c243804ba4de21fca10818c8023000412a809900220a6c0088099015e019488f859b09e22e8a008c099015e017c0908001024a01940738213050a1c0488f845700c60ea402580d5006a004409a815105060b2400e84cf27a102660578001024a0ab41128099026a131c0c6409980be048400082ad099e00748e68457055602bc14180e701322e2c62382fc816b473433680c2815f00040928671139602bc15580b501873fc41e98c5c816b00044e5911f08ae017c0908301099e00741da828300ca039c17c87110d5a056c09a820d01ad02be00082550002272c88f83b50ce204940328063015e226c41b81dd084502be032911f00c60ed40ee833e80c72f44085400180ca000488f8646805f08c498e400180c60194857805f0262437481a8113000202d406d921b156613c433683cd005e021e19d81e30162072411a80ae805f19b41e685bf156604841858ad915ba2adc0c7833b1ad202c42858087005e3afc84186c30df20adc18582f703ee0a740618a8681b702d4000806500c642bc88f80db0cda020c08540db8b360a6c5d140b58002019409890db00c642bc02f87010426447c5e98d19016a1b5483b80811c66038c18681d316f608fc50b40b58cd2181c05a86b919d102d601680110102089471980e3061a074c07684f506e614342f084f08003019486d8063044a42bc02f80b50cda020c00087010d722f4c2f188710022132c1d6400180ca42bc05a866d01064734026810b016a19b400084a7093202c4258400180c6019402f80b5239a11f4857866d010640d41e6804d0262044c403909710e2021c633886701b60004188809d2701036e34480ea8187074c30440b5a23e019486d8063206a42bc02f80b50cd21c041098bd30022030c83b84aa818704642de8372816b01940988113206a018c85780b524e6030c0328131215e0acc3d940b580ca018c05a40c3867635a410b850f076102d683b84ab09e20522031c103223e0194857805f21b604c486e903508c2018c8e689cb0426121c25192730c82191405a805101b611440618d51069a3e0206dcc3701be345a05ac267016a042c43180df11320f8205ac4e9108a02d2031c065223e191c03140d78a9e042a031c0650262447c85780d701b6042c0bb80630c45036e11280650206118402f90af08fa036c0bb86a100ca040c23082d500421f2206dc3691ee20b543e440d780ca040c230825b09e242bc02f866d0106178c438854f044a345c16f847c80cb010c231812900ba010c02f80d700ca121c11280e502be036a07ccdcd0f91036e842805908de036a072c12900ca121c16a818081b711f4221849307d501960c1812900ba0ecc02f86430c8a19cc33680db090a0a641d6816700b240cc88f806506ba066a032cdbb00ca03e206dc05d0449020e07284d509ba179200ec47b01062cd4520805f0242133c034813d16360ba400e813f0cda05ac2648b3d15fa17bc08785a9027602040ec865116620ed459c8b8b175205c43e88a950a2e0024056883502b20cac06d841482b30aac056804d1ee2345c1b3844110fe19541b281130b5603dc24d8276827704fc264847b02d619b400e8457027a017c09084cf14822cdc09d8b31076a2ce45c58ba9152a373463c8159219e212209fc083166a2cec216817b0cd21c040408b37014e0f0c09f401d81062cd48e68b3b085a290423d806900be04842678247003a0ed41228b30848f473459d808102f6091c3d68083166a086416f88e2848f020c59a842d0b4a04f423d8a4100d2017c09084cf0d5a1d8c383869b06a602f40bc841307d20fc4147417b8102020c59a8b3b085a169409e8b1b00be048459e88eb0cb2170c0524141a39a272c278901c827f2f44807413d859600240bd8b3908f62904034805f0242133c0418b3513960ed422b8b31012e0cb484e86930d2a1d0c3c5839f0c5a18cc09d8b370e0202040a08b3c8277020c59a832d08f6025c520806900be0484267909d0d261d0c1cf863d0d2e1ca409d813f027a1044897417b84c205ec1238b3684c3002452088e3050e132457e4247948214e423d806900be04842678083166a091c0b584c9167a2e2c57e82251752043c54a8dcd035a09fc36681d6848f290429c847b00d2017c09084cf01062cd459d85a5085a09820bdc08302f611cc457417b829e290429c805f0242133c23d8b8b0bd22ea45988a95015a37340c687a910cd020e0bd82470ce2020c4e5424782f616ec0cb829f001229042648b3b0506469c195847b00d2017c09084cf1126225c59c865f21e62ea45988a951b9a06b40eb82470da61b4436786370a32146c38387ab0f221714466834f0a7a12e42bb8686851f04842679109163500ee34b86930dda42c401d427f82762bf4175847b0ed204f43cc809706aa3a3c598417b88f6017c13f808102f610bc59d400b8016191a0bdca4115fa11ec02f817b00120a1c02882af04ff473409b816b08f905ee0bd8b3b0b5e0aac0cb417b948205ec02f8121099e045c040847b0b4e0a3c02886e104fe0ed4598909d0d2e1ca43d383510b8e17241958b3d0ae6469485e87011e36) (ReplayFast.packedGroup 6 0xb2c0a841838266040c230407da39a11bc86d90dd00ba0e4c03e40878062042c099849b079a021c2268af315e203245608ae7030310a49d4417b826e045c0bd417f8b363eb20bdcceb036903e60fa803c800b001407c4177800a0a120b8c005038d033e00280ce809f00140274007800a001a0b6c00505e905ae002885482cf00142574053800a014a0afc00509490276002809c82b700141f54159800a10e20a5c005270d04fe0029256827b0014882413b800a26da09cc005157904d60028ae2825700145a24125800a2e9208ec00506c10466002832881f700144e940ed800a2d82075c005167103960028b5a81b7001455740cd800a0a82065c005052503260028af8816700145dc40a3800a2c5a04fc00516a9026e00289fe812700141124079800a2e2203ac00515b101ce0028b62808b00145d3403d800a1f22009c393268d004600284b4801b0aac2f1400b834e343c11b8f4e800b0ee4005801104ae153c022807300f24dec284807504aa407c1178005001a14e41da803d013e420c5f286c109f21b5c0c4801280f3002c008804504aa438c572829f001a136c03e81fb092101d603a800b002209541248257008a01cc002854f001a14ec9bd8383023e3b4c68090090196123203ac00d0a9e002c00881ff053e07ec4424073801600441558029000a0114216807314aa02648ea4073876a00442a78005008a00340ff911f00160aac014842d00be00f48ea81e91cba1112009c54f001a14e46c3907f1ad90046008804500160c042a7800d0ce2121c04c835b009a07fa008c04500160c042a78671076a0044243803d06b6013408540058026153c00680048027153c00983b5239a0114026807480270ed4005830100be048426780450026039c00e828323aa0204077807305fa1c343d380790672086418f407980160c0400e805f0242133c141801301ce011403982fd0e221a6c8ea80790126294416b8b688127002c180801d00be0484267828305fa1c4434d804523aa088450b86cb03f63c9a03cc02904422db2039d1d50c5a198419c8b6d16fe03042e686cb1615004e0058301003a004c330802906720ed404c8b6d008a475403c806916fe06543da40138a9e026402291d500e601e41918321282e0d1400984990bee0f7c73a4079808a153c1da8075807a042a039c09900160c04039801d0506017c09084cf05fa1c2c3c587110d361c343d383b504ae0b2c3eb808108fe01d423480a30d1a2c9203acb6f04422972039d2390d6901760008132801b0ed4005800d04aa07ec16f82dd04020a0c1aa829f055601cc02291d5008a153c02e807500f201ec388869b0e92024c20d89a50442262a049d171132a27ac066822c80f722ec17d865d140101e6256899080eb01d403c807b07463a8c521407ba2e21b8c3a5869d01660eec1624079940a3a8c1f6407583220be438687110ec21a6c3a4807522e202cc1878315275e106203ac0790a7601d404283bc80f30f2c3fc83e280eb14ec04283bf07820f6c330842d0e75017600e812103220be4388869b0e92017454c8a510bfa0d5a02ed171140e2bdc1fa403789be2a32006c00d00170174005400d80ea00342958fdd093e125c2818045006e03ec190810a801b017c0069261022a01e41b6849f092e0c4a03cc00d00f20b449308115008a17dc764941702aa12dc08540798602003493082e310ce180c138822a801b0c04153805f001a01e417188670cd601142a4839c80f3003435c85f6801b0c0402f800d054e0db49d2836f2722231424f8497094e01e40a5881b10020b8c0df804d029101d610081fb11c20744039826d10ce01d42fa805f05c501d60fd827306e201ec03c818c80e7071472d81c2808b011402e4071869200ca022c1fb00e2153c02f8075008a19c424383b508ba20045e581fe80e319c424383b500be01d40fd845d00e22f2c400407180ce0a0c180854f00be01d41da845d100204d409084cf003a19c42438045008600b400782bf05f2209c38887091a160d040d3869b0e9242c4049807306ae0fd403887e10192310a049c09306ae0fd4291809b06620e7a049c093017901d62a7807481af440416883ce80eb0c8c03a84c500ba421402a8801076a19c42438bcb0a92019402c846f066e035c06d82cb02a210fc01280df83fe020206dc185023a498206bc879189901d602e908500aa19c424385490402095c312818511c901ce84e8715153101c61fa81eb06ad00f604c91d5275900de9f3932103e900ce01b83e500663e0a01cc25d043a2182019c037007247ec0db85e300a200f40dd911f072200cc01488ab097601c41ca4033a3f600f40dd805115b606dc88f839106ee017c19b81f91a4e233c30583f71f220c9411781a1006606ca01cc037007a44cc8fd8adb0bc620f41cc8028806f355468980371aa601d40fe8d5719ce00e40398d4727aa2c8c6a88da91792352a03ac0731a8e48346a940739aaa0c640398d57006f00dc6a940739a8e01cc1fd805080e7035c6978d4719ce1cc403986670d0201d40d887170272415c94d809521dd035e4698d472562344a06ad29b21861b6482b871d0f0619e42c2896a8187045404c812a815f196405786370c664f642e240af8cb215043c8878f0f4e1e2c13d409980ca00040088099223e07fc12f87b3099a02bc44d8176815f))) (q (q (ReplayFast.packedGroup 6 0x1a4c3b4912d26920f1c04f4075802601cc22d8433023a006403480ed0cb215ec2178075013e04f48eb85a50be101d65e8805f002640746bd902508fa226407183af2539006606880df01d2291c00380190cbe017c4c88a450af611a48eb87ad0f4a1d8c396878b00ea0294524807d146903a600380df084e00641d78a4308be038e08b842523b242f42d9847107ad037e00380190b7e2f44520850f00be120470140d18026293a05ac2cb0011006600c8a470052132451385a9021e473422b8013149e109c02f8991000e02d41d78a410132021428785591b9a056c0d68355071e1cfc3a086ed0d3a09ac74a828301d102d62138007148606040b34019805216bc08b87f118c613240cb82ab0012422c09b80b5010e0cdc00c900b198a4a0a037c18700dd03260098a70818337c41348cfe815f0844811409d84b6004c04e40ab84ba0184004409d805a166a03ac5a508561aaa01fc2d50011007e2be80ae801301d4027801f001200b40608075007e004c50d806900be26d40af83af010202740d1407580ea034400f8009005a0304064865f007e004c4dd818f01562ea40fb8a8e81a3007c16c80088193004c0648075803e002401680c117a2130200fc075007e007c50c83af003e004c512801f143601d401f801f03260d8c50b40ab8026289203ac007003f02ac00f807501be00fc0c9805f239a034409d84570516055a06fc03f00d2004c0648193018222f430b817500be057409d401f807e064c17b801f018222f48c786fd0e1a145c367806903ae185c0d6808f01f1007e01f80df0fba1c3c3c9801f0e1a1b3c33180ab0026003c0498d9d150e14d403491cb03ae06b41db40df815600fc009828b00be13240078ab717ce26ba055c03f032602ac45e828b01a2198c1d780d1099200fc2f48ab881a3132409c40ab875e00fc03480ab007e004c0648a11026902ae01f80690326082c33187dd24f20cbc54487d90156472a062c517076d00fe062802d00120464009844d007e017c182845901a247b4387879306c60c2c1d788ef0665034606284c9089200b4004828b086d031607180ef018a030408c8013089a0ffc176851f01be0b1c22a80d10bde083c22340ef886e030408c844901c6092c1ff40e383ee031206fc301018b00240608013089a017c062845925c6002408c8013089a196c1e8843681af01a405c40ab811e145c1af40919d82062a02dc05100ce00cc18c805b17a2315a01fc05f018900b601f80d7005a0c0433980ab043e16fc17b812f0266309c0b883070222019c2f290eb0bc6164c569838700e2158441187450d6608bc1148090805b0c0433980bf24e600042388d19075e05a410f80d705ee0b540fb83cd091636ac016804301be088c05884c281bf16fc06f80b10445037e07188771c660c4435940d7a4e60c0470493d50bc5029e17585a92601004e009821308ee0262009c2df0025013628284a88027084c23b804d07ca494400986250c3a11cc3348177014e35bc62481ff01020f5c01240a7842611dc02683e524a2004c31284730cd20b8465780250102029c09786d5022a21ac03080c1136a116404284ba814f084c312804d24a211cc3348013195e009423b82e1024e02040bb83e524a2188c31281ff10fe0e941b5818d066e035a026c213002604b430e866902662b94180827d01f1004e1098013009a029c09983a70259029e02682130026193c23b83e51e06469406f821308ee18942398669014e0092026c21324a2013409982db06b500be01792f281a720d473b409781de275404b8b3b169e034c59080ed04ea0d645b28473010a0f246e940ef81da025c170825316ca11d459d8b4f08ca0b742cd92e32059025e07683af168e147413a805f13aa063c3538b650cb6025c8bf802881a70b44077814f0c0611c4069845281df0b44076825316ca09d459d82cf13aa0f5408440d386aa09d407683af168e2d9432d80d280fb11c4457406f9c320904772406398aa3992010c10b072e024a007c66d239a01f400783370032024c238801700423c0c6828c2918c50086093812900ce0aac1568283006219b4264805f034e05ac010806301fa03bc0378193011e025c0fa81c1008903be11380ef089903f64eb80ef001101be0c9913705f1018e1bd804f16a24efc5cb402183e207bc87c85ad0ef90066093866d09920ebc00c816b1b9a3dc4031869e80330ab4264903b0009003e03e82ab006247342648087001e0264049812d022605ac00c86a11b99006629a810b1ee24f6c44a802117d5003e03e82ab010e19b41d780fd00de003c00c81dd08d903f619e8b2720ca1ffc55a4087822e02d48ea406fa39a0e4c23883af06ee01f415582ad050600c4264805f021635a40ac815527b60f5c043830d0436411475f887701fa01a40e7935700de3bb207eca25149e29f42bf899e810f0dec0278b511b0a2e5a03ec66d099201f407e90af026201740418113075e021a07ec0fd00be0cdc192866d066e05ec04180fd00624734264805f025e044c1fe80170bc633fc6878341034e054c11e844d137628940428c6b0e8a426207ec07d0062473433684c900be08bc07e817b0106060c0c2812f02260ff400b81990bc6343c1a080f702a613d40c4809306ce11f20c4c377228e0e6473b8a70830b01f40c180fd239a017c032820308e2) (ReplayFast.packedGroup 6 0x29aa026c05f002610c44cf82d503ee00244c58b2f0afa02543c8844f277a1e9c4cc81ad1bfa263c2d382891199011602f8013007a002c02a8045009a014c218899f22762654032c19304b2015e28783af0241014e026803d00aa0114005866100be004c14b807b0e1a1c4438786cf0d361e4c03986b1035a3734116819300b901360058191007a0154022866105fe1c34388870f0d9e1bb43d3869b0f2601ac0d6807300ea09642a080bd0c6e05d40bc805300fe1f3402691bf085e0324466860b0012155c07387d5207a28b2029c055007a011400581910cc20bfc38686cf00d606b403980750e221a6c74a870f0f260514385878b0ff6004c141805300ca02042c58057075e2972040c403010101d6385878b00260bcc03a8065083e02941be407580260bcc38687a711160df2039c29703ad01ae00581910cc20bfc38787930e221a6c38687a70ff6004c6e6805d07ba0f8c14b888b070101762a080c501790116005866100be004c00380cf052e0bf43ec870d0e2206b43d3869b00d608846e6805d008901ae14b801300ba032a02ac00b0cc2017c0098055000e033c034829705fa032c38687a700bb222c027405580160154141805d00e601ac217834b075e0e04358851d102a1e5c0b792b680d70a0c035800a80e7019c02f80130132475403988410dd6089c11d81210b4a0282039c42d041208ec18f81910a1e096202ec0670016017c00980690f9a10bc2168167075e02648ea8a7713322f9c782405580ce002c857805500d2014c6c287cd085a01741d78a6080a70154029800b0cc2004c1468065278e4efc036870b0f16015c1d780c31452143c44140658016038405a4057946e29a4052816680a742bc005805f133210b43db87cd132a014c44f40558016015414b8d71215e004c38687a703160824445837480ab42bc005805f086211143fd8191085a0f8c99b843500a70ebc061404d89a2048a011c06901ae4dfc0ea401d87ce34241218d208033061c011400b8032004c039800b00ce017c03481ed033e0b0c00e8bd104ea10bc2bd804d050224fc3d2878b014a108421782cb118501362bd811711861bfc812401d80e6004c005801900d207b432d805f0586067c033866d239a132401882c5007a00741d784710746076c28e80a70502012e04382ab215d007600e80990126143c8ea8ae50a6a034a005c00b239a014c23c847100320ddc005804b0cda13241c98055066e005c02b808918c60cdc18c803d143e01d40328ab50099022619b8129030a0c92032c3191a1e069c0328cff21d60c1c0e6823d15a63b9c84c40658632069c68782ab049a019400440758632343c299852f0f8a32dc07b8129049a00240d38065846e4acc1a38f5a80af0f5c1ec92f918510156029800b08e2012c18c803d00ae01540858a1f18c647dc8ea405782b202c40b283d70add015618c84ff0cda0ebc0858ab5164d014e039801d0016012c009831b00a601540208b5080ab002c025801d0636067a029c00b0096007418d805f1399002e0058055003a014c18d8b4e80ab002c02a805f13a90156005807304ea004c5b2865b0032063c2f483af168d010628781a28017010402a800b00ae0c645e88065003a07fc6b7809280cb0104005805500ae19ec02f8bd100e6004c1bb8065085e27340cf818f21e61032032cedd1cfa4ac491c902480af0cdc5e8801316ae3b7473e805706ee4ac4812859b187a08bc80783f12131015e02f8bd1003a0c6c6fc89cd010a067a02ac04117a20064021812900ca4214045805901c62d5c40b404197a2347c02a8bd10132017c02b8019008212f41bb8d7b0632004c217810b21320c741d793e7045e1c5c9bd82e320ae00f415881e503be34c202acbd100a9015e025805317a2002c6bd842f1ac2361c1cb8d81002644cc6c4860b16a1014e0258bd10016358402981bb00ab35ec8ea8b5680a7002c0258bd11b0235ec009805f05e2025c2178d870026014a025c04b0cda002c8e693d5072e487404982050f8a00f40568835068a35da025c00b1ac2002c02580b103ce0592025c66d009605648e6803d00aa425c87e843b08e21b2406840558096002c8e693d501620c340b2404b801647340dd8d608017006402a866d0062132400b800b025243ac34f8c6a80171324336801900960aac005404b806243ac635830715a5002e19b84c90026003c01891cd0cda002c3ed932d0f89002e00480130032098c04487ff21f231ac093804b075e4a74005404b80e60074025850f108e368a02ac01917a201d43bf82ef15b6015404f805681a33dc4049409f864e481406e849916ae0cd440b8edd204a403c094879b1cf901d65e880131d8e027c0948fe1007a079406880751ba90346117859b00c5027e5e88fd5003231ac169867b16ad01f601e81e500eb430c799403997a2017c19b846f23320c9c902877f15b6100c24c806f00aa015c1bf81f9066a002401c815107e61014238901480e701cc03e80eb009e0c6c03a80e5023a017c09b80fb0062027c04284291ba101ce009807300fa03ac02784650636047400c806901da19642bd842f0ffa1c9c39587590f56102444591d701ce0a0c33d809e80fb01d40728471239a03b402f80fb002601cc0278469085e050203ac04f0866047400c8069002601cc02f80fb031e01d4083812b213a)) (q (ReplayFast.packedGroup 6 0x74006800b007a008c138826f04da009402380d903c2227431f926d02c50096003801d001a008c153835a8047002c01882ae803b0034004800b0032011c078400d84920b5401e82510596000400580210c2a00740be800c803b001c20e400d8cda177a005c00b049e0034180803d003a4c8c157803503e619b4082401d801a0a9c000401b858e07dc01591a8801b002c127801b206e0a940d5800c8037001c81a400d8012001c5d1823f1c75002e011830100160944003835b0016159c12880071d320a9c011400b80460c040068249001200945e8803d0016079400d801d069a073c153852d211603fc5c3401d800e00745af86670e2e415c94d8cf9048634ca012c007015e39545d18389256200941a68e7c804b001c792400d804600341808249001200940e7803d00c603d401c400d804600cc005c30104920a0c5e8800b054e017c01691e3001900e678782431c4900ce011824900c60022012c00719fa090c6b24023800e04ca007c2431a710036103908b18c6009451591a314d5001e001802307de000401980390ae61ae402f82ad00160a0c016870f0f260034003800f239a115c0a2880a807300cc1f2802300124a0c3e282a7066e19b415a40338002008c1f2803b007200ca01dc5e30012023406082148067309c1f28cb701f100be4158cf2804700dc00183e505aa008c01e80931b9a0164086800080470f94000866d199a47342f2839310f6119a006c3e5066e008c01e802f000600ec028800d017619ec50f8c56801b00bc011803d045e0034033802f007600cc001807126624262006c00d000100ee0178023007a002c148800900023c7465b81f500730164086400d808617fc169808b001a20e425f402f805e00de1558000805f00bc0008337054e4cb411484a709320564241402f805e04a46d38000805f0024017812907ca4a0a017c023055e1ae4004880f00461ae42eb80b10ae600f40f281290506002c002877b0126121c007837708ae0e4c40587370bda01da016c2f91ae2033a015c1150056228c13c8265066e00b401b82bc805b0b1c0a1402ba13609e416c8578805300f4011c02d000100869ea819c803f00bc3b540038062000600f800123aa026485780030052017c009805304aa00f4005802100d2033415d83af0075000600f81170006017c009806700a600f4005816d00460004141829f0f8e00fc29b81f50c9e4692000c67b00023c74169853701c5008e00f8053007a0cdc033800300be004c01080bb0cf50086005816d005222f417d870d0d9e0b8c1578021007e3472010c029186206b40eb401f800600a45e8801f0016008c010803908de0cdc02182d30056205c02d8b1501e2441a01ccbd1003e00f400180290042287c01181e50016017c694817303de0104117803900d2361c9bf8d1e808322f4676876a8043008c00f803d0252026402f801317a2287c1d7810b0042053402384870c82095400482e3055e06a40a381b880470104009801f001605b4011828305f61c4434d803d03ca000c014805f17a248e401c806901ae361c68f8d311e4a430a020c013003e002c0b6802305060bec38787930e221a6c38686cf007a000c014805f00ce00e40eb8193044206b46e6805d024900fe04780ad2396033415d803b8ff60efa011c01f0016000c014805f007201a401140398026033416682bb06f21fec0c883bf06c60ebc19c402380be000c00f800b002605b401493c70e221a6c11080b90046021404d8a0100ca27aa011c003003e00f4005801302da4f1c388869b017200a4110870f0f261c34367819317a200ec11781e5007e01b402e81ad0fb2008c0ea8081066e00e4861807d08023cdc1f88e36807f04941d78078803f0c0400f803f000600a45e882d503ee01046d58f008083027402f82d5058e00248d480c71a0d00fe02f82d5022a0a8c0fb82c701e500ee004859b00de08ca00fc0030052017c0098bd1003e386c1d782d50b3606941bc804f175a27cc5ca8069031e445a00fc2c1007e000c0148013003e2c2c03c8b7f007607dc54e401f800600a402f8013003e07dc0268041019a021404d4041808a00ec020404d99020e1200fc0030052017c009801f008a013401d81f700830c3c4d58041156101361c28bbb13f2063c28790b8808b0ae44e18b19008301a4020403b8a3e0a1c0878317035e16a437781010f26413c166401f800600a406680b30146035c0fb8287021e00ec06d400380262f44022800305aa014c004813f02964fb2001c0450006007c0fb805300be0b5400482950026013402a89a9085a1edc2d289a500ae1e8202ac2d5001215f402f82d500120a549c280a8809b26b44fd851f0121007e001865f008a004c0268069031e43cc5d482d503ee002400f82951546014c556818b0f5a1a6c74a83af153d014e1808052803f002414a867315de007a029d0af0cf6101c0718000809b000c32f804500260b540fb8009052a01341fc8053041242843c6840b0fca0b9a029c51f00120a54048404d808a0b54004801317a215f4180817e80070114009800305e60b540fb8009087a147c163848f083e3b249998444800701140fb804500262f4416a800314e2072c2cd842f2049000e16a8009009a063c32f8301058e014c50187d10005014e2be818f0cbe025428f844f0c02019c8578a3b0fa2) (ReplayFast.packedGroup 4 0x2001433680bf010600c400180170015001600380b102b22f44180802100120a9c0068337025243ec3f5800520161f4a006c00717a2012c010800b143e00a2001c0031a1d002626680088017000c75f4007801a001c0018001054e00c4687903b055a05ac094822f000a287c94e8c63004a1254250908b0b3e4a0a003c001000600c400a40038006004400380990031001e0018009003e0002001c0110132000c0108155001a002c007811b06021f5c01e823903ca006c00940038006001c006c0370011001e117805f00220c04003804921c6002c00681490911004e005800f04c6103c08d87d7047203546c84011802600440038001239a04cc1c9801c803f001c00f825b0265007e00581850155004e00180090022007c0588012803f0004004800b000e007c011830318a2020a011c0070012002c00f8001007a398450f4011804613345e881550042004400480270016001c05b40238022008c0008027943e001c02540258d72009a011c00702160584000401d82060eaa00dc11f1b2100660058061016200ba009c00b000e0aa2006c013037a121a005c00b0ace0034011400b803a0034004800b0602006c00c401d801a00742b3802380161a9435c917c803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27775 : (runProg 6 (evenMask 217) (s27775,get4 s27775 0) p27775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h52 h76 h84 h86 h88 h94 h100 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R Z7811 u108 108),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5192,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,(R (R Z6095 u70 70) u118 118),Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z256,Z4450,Z256,Z256⟩,⟨Z1393,(R Z5311 u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6490,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z7166 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z497 76),Z4766,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5602,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2738 113),Z6740,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3594,(R Z7340 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z747 79),Z4892,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,Z5806,Z1933,Z1933⟩,⟨Z2981,(R Z6878 u52 52),Z2981,Z2981⟩,⟨Z3774,Z7648,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4194 u84 84),(R Z7845 u108 108),(R u65 Z28 65)⟩,⟨Z1273,(R Z5232 u84 84),Z1273,Z1273⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6163 u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u94 Z3216 94),Z7055,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4528 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1424,(R Z5481 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2531 113),(R Z6583 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7215 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5661,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u63 Z2824 63),(R (R Z6762 u82 82) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3642,(R (R Z7395 u52 52) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5091,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),Z5829,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3017 u106 106),(R (R Z6907 u70 70) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3854,(R (R Z7680 u108 108) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4251 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R Z5259 u84 84),Z1304,Z1304⟩,⟨Z2329,Z6246,Z2329,Z2329⟩,⟨(R u127 Z3248 127),Z7101,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4628,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1492,Z5520,Z1492,Z1492⟩,⟨(R u113 Z2570 113),(R Z6674 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R Z7249 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z646 79),Z4825,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),Z5726,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6814,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3679,(R Z7576 u118 118),Z3679,Z3679⟩⟩,⟨⟨Z961,(R Z5120 u106 106),Z961,Z961⟩,⟨Z2083,Z5915,Z2083,Z2083⟩,⟨Z3087,(R (R Z6977 u70 70) u108 108),Z3087,Z3087⟩,⟨Z3880,Z7744,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4371,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5286 u84 84),Z1343,Z1343⟩,⟨Z2357,(R Z6319 u85 85),Z2357,Z2357⟩,⟨(R u63 Z3271 63),(R Z7132 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4686,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5560,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2636 113),(R Z6713 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R (R Z7287 u52 52) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z697 u30 30),Z4868,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R Z6845 u52 52),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R Z7609 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R Z1046 u22 22),Z5163,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2137,(R (R Z6034 u70 70) u82 82),Z2137,Z2137⟩,⟨(R Z3120 u108 108),(R (R Z7006 u52 52) u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z3998,(R (R Z7766 u52 52) u118 118),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4146,(R Z7816 u52 52),(R u1 Z12 1)⟩,⟨Z1236,(R (R Z5215 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2162,Z6106,Z2162,Z2162⟩,⟨Z3188,(R Z7037 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z268 u22 22),Z4470,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1398,Z5423,Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6547,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R Z7171 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z524 15),(R Z4771 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5618 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2756,(R Z6746 u118 118),Z2756,Z2756⟩,⟨Z3614,Z7354,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z752 79),Z4903,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1943,Z5814,Z1943,Z1943⟩,⟨Z2989,(R Z6882 u52 52),Z2989,Z2989⟩,⟨Z3817,(R Z7655 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4206 u84 84),(R (R Z7849 u52 52) u118 118),(R u65 Z32 65)⟩,⟨Z1285,(R Z5238 u84 84),Z1285,Z1285⟩,⟨(R u36 Z2244 36),(R Z6194 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3232 63),(R Z7063 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4536,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1432 76),(R Z5492 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2536 113),Z6607,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R (R Z7222 u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z605 76),Z4807,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1763 u106 106),(R Z5688 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2840 127),(R Z6776 u52 52),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3654,(R Z7413 u85 85),Z3654,Z3654⟩⟩,⟨⟨Z888,Z5096,Z888,Z888⟩,⟨(R u104 Z2010 104),Z5837,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R Z6919 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3861,Z7684,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4326,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 Z1315 94),(R Z5263 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2339,Z6262,Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4646,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1530 94),Z5534,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2607 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,(R (R Z7255 u82 82) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),Z4836,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1822 36),(R Z5732 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6820,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3686,Z7591,Z3686,Z3686⟩⟩,⟨⟨(R Z967 u84 84),Z5139,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2104,Z5966,Z2104,Z2104⟩,⟨(R Z3095 u52 52),(R Z6981 u70 70),(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z3886,(R Z7754 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4394 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1364,(R Z5291 u84 84),Z1364,Z1364⟩,⟨Z2367,(R (R Z6339 u52 52) u85 85),Z2367,Z2367⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7136,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z465,Z4706,Z465,Z465⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2694 u100 100),(R Z6721 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3566,(R Z7294 u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u94 Z716 94),Z4874,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1912,Z5790,Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z6854 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3733,Z7622,Z3733,Z3733⟩⟩,⟨⟨Z1142,Z5167,Z1142,Z1142⟩,⟨Z2141,(R Z6055 u70 70),Z2141,Z2141⟩,⟨Z3124,(R Z7012 u70 70),Z3124,Z3124⟩,⟨Z4014,(R Z7774 u118 118),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u106 106),(R (R Z7835 u108 108) u118 118),(R u65 Z20 65)⟩,⟨Z1242,(R Z5222 u84 84),Z1242,Z1242⟩,⟨Z2193,Z6135,Z2193,Z2193⟩,⟨(R Z3200 u30 30),(R Z7043 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4502,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1405,(R Z5436 u106 106),Z1405,Z1405⟩,⟨(R u49 Z2521 49),(R Z6558 u52 52),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3380,(R (R Z7183 u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4776 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6751 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,(R Z7365 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R Z5062 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1951 104),(R Z5818 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2995,(R Z6888 u70 70),Z2995,Z2995⟩,⟨Z3828,(R Z7664 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4218 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1290,(R Z5245 u84 84),Z1290,Z1290⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z6214 u82 82) u108 108),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,Z4548,Z353,Z353⟩,⟨Z1447,Z5508,Z1447,Z1447⟩,⟨Z2541,(R Z6619 u52 52),Z2541,Z2541⟩,⟨Z3460,(R Z7228 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4814,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u36 Z1772 36),Z5717,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2849 127),(R (R Z6790 u52 52) u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R Z7433 u85 85),Z3661,Z3661⟩⟩,⟨⟨Z923,Z5104,Z923,Z923⟩,⟨(R u104 Z2059 104),(R Z5844 u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3051 127),(R Z6959 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3866,Z7733,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4343 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1321 94),(R Z5277 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2344 u111 111),Z6278,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4663 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5539,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6690 u52 52),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R Z7264 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z669,Z4850,Z669,Z669⟩,⟨(R (R (R u36 Z1843 36) u40 40) u52 52),(R Z5737 u106 106),(R (R (R u36 Z1843 36) u40 40) u52 52),(R (R (R u36 Z1843 36) u40 40) u52 52)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6825,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3701,(R Z7595 u118 118),Z3701,Z3701⟩⟩,⟨⟨Z978,Z5143,Z978,Z978⟩,⟨Z2109,(R Z6010 u108 108),Z2109,Z2109⟩,⟨Z3101,(R (R Z6996 u70 70) u108 108),Z3101,Z3101⟩,⟨Z3931,Z7758,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z194,Z4410,Z194,Z194⟩,⟨Z1371,(R (R Z5297 u84 84) u106 106),Z1371,Z1371⟩,⟨(R u112 Z2376 112),(R Z6430 u108 108),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7151,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z479,(R Z4751 u84 84),Z479,Z479⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5571 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6728 u52 52) u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3578,(R Z7306 u85 85),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z730 15),Z4878,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1920,(R Z5796 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2958 113),Z6862,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3742,(R Z7627 u52 52),Z3742,Z3742⟩⟩,⟨⟨(R u88 Z1162 88),(R Z5175 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R Z6071 u70 70),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R Z7022 u70 70) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4026,(R Z7790 u108 108),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4178,(R (R Z7840 u52 52) u118 118),(R u65 Z24 65)⟩,⟨Z1257,(R Z5227 u84 84),Z1257,Z1257⟩,⟨Z2230,(R Z6151 u108 108),Z2230,Z2230⟩,⟨Z3209,(R (R Z7050 u52 52) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z317 15),Z4520,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1415 u12 12),Z5473,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7189 u82 82) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R Z4782 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨(R u63 Z2808 63),(R Z6756 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,Z7387,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5067 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5823,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z3012 u106 106),(R (R Z6898 u52 52) u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3832,Z7674,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4232 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1297,(R (R Z5251 u84 84) u106 106),Z1297,Z1297⟩,⟨Z2319,(R (R Z6223 u52 52) u82 82),Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z7081 u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4600,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5513,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6655 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7235 u52 52) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4819 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z5722,Z1808,Z1808⟩,⟨Z2859,Z6809,Z2859,Z2859⟩,⟨Z3670,(R (R Z7487 u52 52) u85 85),Z3670,Z3670⟩⟩,⟨⟨Z934,Z5113,Z934,Z934⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5860,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u127 Z3062 127),(R Z6970 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3875,(R Z7739 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,(R Z5282 u84 84),Z1330,Z1330⟩,⟨Z2353,Z6290,Z2353,Z2353⟩,⟨(R u63 Z3265 63),(R Z7116 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4670 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5556,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2632 113),(R (R Z6703 u52 52) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z7280 u52 52) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R Z692 u30 30),Z4854,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1892,Z5742,Z1892,Z1892⟩,⟨(R u49 Z2921 49),Z6840,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3708,(R Z7600 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z5157,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z2131 u106 106),Z6026,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3112,(R Z7000 u70 70),Z3112,Z3112⟩,⟨Z3978,(R Z7762 u108 108),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4428,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z5304 u84 84),Z1388,Z1388⟩,⟨(R u112 Z2389 112),Z6454,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3321,Z7162,Z3321,Z3321⟩⟩,⟨⟨Z484,Z4759,Z484,Z484⟩,⟨(R (R Z1627 u24 24) u30 30),Z5585,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R Z6733 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R Z7330 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z735 15),(R Z4886 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1929,(R Z5801 u106 106),Z1929,Z1929⟩,⟨Z2976,Z6873,Z2976,Z2976⟩,⟨Z3756,Z7643,Z3756,Z3756⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5181,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2149,(R (R Z6083 u70 70) u108 108),Z2149,Z2149⟩,⟨(R u127 Z3154 127),(R (R (R Z7028 u52 52) u70 70) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4042,(R Z7805 u52 52),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4134,(R Z7812 u52 52),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5210 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R Z6098 u70 70),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R (R (R Z7034 u52 52) u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,Z4458,Z258,Z258⟩,⟨Z1394,(R Z5312 u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z7167 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z499 76),Z4767,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5605,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2743 113),(R Z6743 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R Z7341 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),Z4893,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,Z5808,Z1934,Z1934⟩,⟨Z2982,(R Z6879 u118 118),Z2982,Z2982⟩,⟨Z3810,(R Z7649 u52 52),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4198 u84 84),(R (R (R Z7846 u52 52) u108 108) u118 118),(R u65 Z29 65)⟩,⟨Z1274,(R Z5233 u84 84),Z1274,Z1274⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6170 u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u94 Z3219 94),Z7056,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4530,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1426 76),Z5487,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2532 113),(R Z6590 u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7217 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z593 76),Z4804,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5673 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u63 Z2826 63),(R Z6763 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,(R Z7396 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z878,Z5093,Z878,Z878⟩,⟨(R u104 Z2006 104),Z5830,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R (R Z6909 u70 70) u82 82),Z3018,Z3018⟩,⟨Z3858,(R Z7681 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1308,(R Z5260 u84 84),Z1308,Z1308⟩,⟨Z2330,Z6254,Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7102 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4630,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1499 u85 85),Z5521,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2575 113),(R Z6675 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R Z7251 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),Z5727,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6815 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3680,Z7577,Z3680,Z3680⟩⟩,⟨⟨(R Z964 u84 84),Z5125,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2084,(R Z5935 u108 108),Z2084,Z2084⟩,⟨(R Z3092 u52 52),(R Z6978 u70 70),(R Z3092 u52 52),(R Z3092 u52 52)⟩,⟨Z3881,(R Z7745 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4374,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R Z5287 u84 84),Z1355,Z1355⟩,⟨Z2358,(R (R Z6330 u85 85) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3273 63),Z7133,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4688,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1549 94),Z5563,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2645,(R (R Z6714 u70 70) u82 82),Z2645,Z2645⟩,⟨Z3542,(R (R (R Z7290 u52 52) u82 82) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u94 Z703 94),(R Z4869 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1899,Z5751,Z1899,Z1899⟩,⟨(R u113 Z2943 113),(R Z6846 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,Z7611,Z3722,Z3722⟩⟩,⟨⟨(R Z1048 u22 22),Z5164,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2138,(R (R Z6035 u70 70) u82 82),Z2138,Z2138⟩,⟨(R Z3121 u108 108),(R (R Z7007 u70 70) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨Z4002,(R Z7767 u52 52),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4147,(R Z7817 u118 118),(R u1 Z16 1)⟩,⟨Z1238,(R Z5216 u84 84),Z1238,Z1238⟩,⟨Z2189,(R Z6111 u85 85),Z2189,Z2189⟩,⟨Z3194,(R (R Z7038 u82 82) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z270 u22 22),Z4472,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1399,(R Z5424 u106 106),Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R Z6551 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7172 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z529 15),(R Z4772 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,Z6747,Z2764,Z2764⟩,⟨Z3615,(R Z7357 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z754 79),(R Z5058 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,Z5815,Z1944,Z1944⟩,⟨Z2990,(R Z6883 u118 118),Z2990,Z2990⟩,⟨Z3823,(R Z7657 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4210 u84 84),(R Z7850 u52 52),(R u65 Z34 65)⟩,⟨Z1286,(R (R Z5240 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2245,(R Z6195 u82 82),Z2245,Z2245⟩,⟨(R u63 Z3233 63),Z7064,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4542,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1436 76),(R Z5493 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2537 113),(R Z6611 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R (R Z7224 u52 52) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4811,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1765,(R Z5690 u106 106),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z6777 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3656,(R (R Z7420 u52 52) u85 85),Z3656,Z3656⟩⟩,⟨⟨(R Z889 u22 22),Z5100,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2013 104),(R Z5840 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),(R Z6920 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3862,(R (R Z7685 u52 52) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4328,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R Z5265 u84 84),Z1317,Z1317⟩,⟨Z2341,Z6263,Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4650 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5535 u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2608 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R Z7256 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z658 79),Z4837,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1827 36),(R Z5733 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u104 Z2902 104),Z6821,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3688,(R Z7592 u108 108),Z3688,Z3688⟩⟩,⟨⟨Z969,Z5140,Z969,Z969⟩,⟨Z2105,Z5978,Z2105,Z2105⟩,⟨(R Z3096 u52 52),(R Z6992 u70 70),(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨Z3915,Z7755,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4396 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1366,(R (R Z5292 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2368,Z6402,Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R Z7142 u52 52),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z466,Z4722,Z466,Z466⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),(R Z6723 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R Z7295 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4875,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1913,Z5791,Z1913,Z1913⟩,⟨(R u113 Z2953 113),Z6855,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,(R Z7623 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z1153 u24 24),Z5170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,(R Z6062 u70 70),Z2142,Z2142⟩,⟨(R u63 Z3126 63),(R (R Z7013 u52 52) u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z4018,(R Z7784 u52 52),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u106 106),(R Z7836 u108 108),(R u65 Z21 65)⟩,⟨Z1247,(R Z5223 u84 84),Z1247,Z1247⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨(R Z3201 u30 30),(R Z7044 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4517,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1407,(R Z5447 u106 106),Z1407,Z1407⟩,⟨(R u49 Z2524 49),(R Z6559 u52 52),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R (R Z7185 u52 52) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4777 u84 84) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5637 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u22 22),(R Z6752 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3619,(R Z7367 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R Z5064 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1952 104),(R Z5820 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3002,(R Z6889 u70 70),Z3002,Z3002⟩,⟨Z3829,(R Z7665 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4222 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1291,(R Z5246 u84 84),Z1291,Z1291⟩,⟨Z2295,(R (R Z6215 u82 82) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7069 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z364,Z4550,Z364,Z364⟩,⟨Z1464,Z5509,Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6623 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z7229 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4815,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1782,(R Z5718 u106 106),Z1782,Z1782⟩,⟨(R u127 Z2850 127),(R Z6792 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R (R Z7450 u52 52) u85 85),Z3665,Z3665⟩⟩,⟨⟨Z924,Z5106,Z924,Z924⟩,⟨(R u104 Z2060 104),(R Z5846 u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3056 127),(R Z6961 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3868,(R Z7736 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z113,Z4346,Z113,Z113⟩,⟨Z1324,(R (R Z5278 u84 84) u106 106),Z1324,Z1324⟩,⟨(R Z2345 u111 111),(R Z6282 u52 52),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7113 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4664 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1536 94),Z5540,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),(R Z6691 u52 52),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3514,(R (R Z7269 u52 52) u82 82),Z3514,Z3514⟩⟩,⟨⟨Z671,Z4851,Z671,Z671⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z5738,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨Z2912,(R Z6826 u52 52),Z2912,Z2912⟩,⟨Z3703,Z7596,Z3703,Z3703⟩⟩,⟨⟨Z984,Z5145,Z984,Z984⟩,⟨Z2121,(R Z6018 u52 52),Z2121,Z2121⟩,⟨Z3106,(R Z6997 u70 70),Z3106,Z3106⟩,⟨Z3943,(R Z7759 u108 108),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4418,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R Z5300 u84 84),Z1375,Z1375⟩,⟨(R u112 Z2377 112),(R Z6431 u108 108),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7158 u108 108),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4753,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5576,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6729 u70 70) u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3579,Z7320,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),Z4881,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z5797 u106 106),Z1922,Z1922⟩,⟨Z2965,(R Z6869 u108 108),Z2965,Z2965⟩,⟨Z3745,Z7629,Z3745,Z3745⟩⟩,⟨⟨(R u88 Z1165 88),(R Z5176 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R Z6078 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R (R Z7024 u52 52) u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4028,(R (R Z7794 u52 52) u118 118),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4182,(R Z7842 u118 118),(R u65 Z25 65)⟩,⟨Z1259,(R (R Z5228 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2231,Z6155,Z2231,Z2231⟩,⟨(R u94 Z3210 94),(R (R Z7051 u82 82) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4522,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1416,(R Z5474 u106 106),Z1416,Z1416⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z7190 u82 82) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),(R Z4783 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1723 36),Z5654,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2811 63),(R (R Z6759 u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R (R Z7389 u52 52) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R Z3014 u106 106),(R Z6900 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3847,Z7677,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4242 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1298,(R Z5252 u84 84),Z1298,Z1298⟩,⟨Z2326,(R Z6231 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3244 63),Z7095,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4610,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),(R Z5514 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2550 49),Z6659,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z7236 u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),Z4820,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z5723,Z1809,Z1809⟩,⟨(R (R Z2881 u24 24) u52 52),Z6810,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3671,Z7568,Z3671,Z3671⟩⟩,⟨⟨Z935,Z5114,Z935,Z935⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5862,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u127 Z3063 127),(R Z6972 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3877,Z7740,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4362,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1333 94),(R Z5283 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2354,Z6291,Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4672 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5557,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2633 113),(R Z6706 u52 52),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7282 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z694 u30 30),Z4856,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1893,Z5744,Z1893,Z1893⟩,⟨(R u49 Z2926 49),Z6842,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3710,(R Z7602 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z1037,(R Z5158 u106 106),Z1037,Z1037⟩,⟨(R Z2133 u106 106),Z6027,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3115,(R Z7001 u70 70),Z3115,Z3115⟩,⟨(R Z3982 u84 84),(R Z7763 u52 52),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4434,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1389,(R Z5305 u84 84),Z1389,Z1389⟩,⟨(R u112 Z2390 112),Z6455,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3323,(R Z7163 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z486 76),Z4760,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5586,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2707 49),Z6736,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z7331,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z737 15),(R Z4887 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1930,Z5802,Z1930,Z1930⟩,⟨Z2977,(R (R Z6875 u52 52) u108 108),Z2977,Z2977⟩,⟨Z3763,Z7644,Z3763,Z3763⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5182,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2150,(R Z6087 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3162 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4046,(R Z7806 u118 118),Z4046,Z4046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R Z7813 u118 118),(R u1 Z9 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5211 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R Z6099 u70 70),Z2155,Z2155⟩,⟨Z3175,(R (R Z7035 u52 52) u70 70),Z3175,Z3175⟩⟩,⟨⟨Z262,Z4462,Z262,Z262⟩,⟨Z1395,Z5418,Z1395,Z1395⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6539,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3342,Z7169,Z3342,Z3342⟩⟩,⟨⟨(R Z510 u106 106),(R Z4769 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u88 Z1650 88),Z5606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6744,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3596,Z7342,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z749 79),Z4901,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,Z5809,Z1941,Z1941⟩,⟨Z2984,Z6880,Z2984,Z2984⟩,⟨Z3813,(R Z7650 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u84 84),(R (R Z7847 u52 52) u108 108),(R u65 Z30 65)⟩,⟨Z1282,(R Z5234 u84 84),Z1282,Z1282⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6175 u82 82) u85 85),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u94 Z3222 94),Z7058,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z340 79),Z4532,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1427,(R Z5488 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2533 113),(R Z6595 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7218 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z594 76),Z4805,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1761 u100 100),Z5678,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3652,(R Z7397 u118 118),Z3652,Z3652⟩⟩,⟨⟨(R Z885 u22 22),Z5094,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2007 104),Z5835,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R (R (R Z6914 u52 52) u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3859,(R Z7682 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1311 u30 30),(R (R Z5261 u84 84) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2331,Z6255,Z2331,Z2331⟩,⟨(R u127 Z3250 127),(R Z7104 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4638,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1527 94),Z5530,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6678 u52 52) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3495,(R (R Z7252 u82 82) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z648 79),Z4830,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z5729,Z1817,Z1817⟩,⟨(R u104 Z2891 104),Z6817,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3682,Z7588,Z3682,Z3682⟩⟩,⟨⟨(R Z965 u84 84),Z5129,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2089,(R Z5955 u70 70),Z2089,Z2089⟩,⟨(R Z3093 u52 52),(R (R Z6979 u52 52) u70 70),(R Z3093 u52 52),(R Z3093 u52 52)⟩,⟨Z3882,(R Z7746 u118 118),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z5289 u84 84),Z1356,Z1356⟩,⟨Z2365,(R Z6335 u85 85),Z2365,Z2365⟩,⟨(R u127 Z3291 127),(R Z7134 u52 52),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨Z2678,(R Z6715 u70 70),Z2678,Z2678⟩,⟨Z3553,(R (R Z7291 u52 52) u82 82),Z3553,Z3553⟩⟩,⟨⟨Z704,Z4870,Z704,Z704⟩,⟨Z1906,Z5752,Z1906,Z1906⟩,⟨(R u113 Z2946 113),Z6847,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3726,(R Z7618 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z1129,(R Z5165 u106 106),Z1129,Z1129⟩,⟨Z2139,(R Z6038 u70 70),Z2139,Z2139⟩,⟨(R Z3122 u108 108),(R Z7010 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨Z4006,(R Z7768 u118 118),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R Z7833 u108 108),(R u1 Z18 1)⟩,⟨Z1239,(R Z5219 u84 84),Z1239,Z1239⟩,⟨Z2191,Z6130,Z2191,Z2191⟩,⟨Z3198,(R Z7040 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z272 u22 22),Z4482,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1401,Z5429,Z1401,Z1401⟩,⟨(R u49 Z2516 49),Z6554,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3375,(R Z7175 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z530 15),(R Z4773 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5632 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2765,(R Z6748 u82 82),Z2765,Z2765⟩,⟨Z3616,(R Z7359 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5059 u84 84),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1946 u40 40),Z5816,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2991,(R (R Z6884 u70 70) u82 82),Z2991,Z2991⟩,⟨Z3826,(R Z7662 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4211 u84 84),(R Z7851 u118 118),Z35⟩,⟨Z1287,(R Z5241 u84 84),Z1287,Z1287⟩,⟨(R u36 Z2250 36),(R Z6203 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3234 63),(R Z7065 u52 52),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4544,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),Z5498,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2538 113),Z6615,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R Z7225 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4812,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u36 Z1770 36),(R Z5692 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2846 127),Z6778,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3658,(R Z7422 u85 85),Z3658,Z3658⟩⟩,⟨⟨Z917,Z5101,Z917,Z917⟩,⟨(R Z2029 u111 111),(R Z5841 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3049 127),(R (R Z6929 u52 52) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3863,(R Z7686 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4334,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,(R Z5266 u84 84),Z1318,Z1318⟩,⟨(R Z2342 u111 111),Z6270,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4652 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1533 94),Z5536,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2609 49),(R Z6686 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3508,(R (R Z7260 u82 82) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z659 79),Z4838,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1833 36),(R Z5735 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u88 Z2903 88),Z6823,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3697,Z7593,Z3697,Z3697⟩⟩,⟨⟨Z972,(R Z5141 u106 106),Z972,Z972⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨(R Z3097 u52 52),(R Z6993 u70 70),(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨Z3923,(R Z7756 u52 52),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4398,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1369,(R (R Z5295 u84 84) u106 106),Z1369,Z1369⟩,⟨(R Z2369 u48 48),Z6410,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7144,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z476,Z4726,Z476,Z476⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5569 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6726 u70 70) u108 108),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3575,(R Z7299 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R Z4876 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,Z5794,Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R Z6860 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3739,(R (R Z7624 u52 52) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5172 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R Z6063 u70 70),Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4022 u106 106),(R (R Z7788 u52 52) u108 108),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R Z7837 u52 52),(R u65 Z22 65)⟩,⟨Z1248,(R Z5224 u84 84),Z1248,Z1248⟩,⟨Z2214,Z6147,Z2214,Z2214⟩,⟨(R Z3202 u30 30),(R Z7047 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),Z4518,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1409,Z5455,Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R Z6562 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R (R Z7186 u82 82) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4778 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5641,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2778 u22 22),(R Z6754 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,(R Z7383 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1955,(R Z5821 u106 106),Z1955,Z1955⟩,⟨Z3004,(R Z6891 u70 70),Z3004,Z3004⟩,⟨Z3830,Z7666,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4226 u84 84) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1292,(R Z5247 u84 84),Z1292,Z1292⟩,⟨Z2300,(R Z6219 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z7070 u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4552,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1465,Z5510,Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z6627,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R Z7230 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z618,Z4817,Z618,Z618⟩,⟨Z1785,Z5719,Z1785,Z1785⟩,⟨(R u127 Z2852 127),Z6806,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,(R (R Z7458 u52 52) u85 85),Z3666,Z3666⟩⟩,⟨⟨Z925,(R Z5108 u106 106),Z925,Z925⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5850 u106 106),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3057 127),(R Z6962 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3873,Z7737,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4348,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1326 94),(R Z5279 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2347 u111 111),(R Z6283 u52 52),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7114,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4666 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5541,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6695 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3515,(R (R Z7270 u82 82) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z682,(R Z4852 u106 106),Z682,Z682⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R Z6827 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3704,Z7597,Z3704,Z3704⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),Z5146,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2128,(R Z6019 u52 52),Z2128,Z2128⟩,⟨Z3108,(R (R Z6998 u52 52) u70 70),Z3108,Z3108⟩,⟨(R Z3947 u106 106),(R (R Z7760 u52 52) u108 108),(R Z3947 u106 106),(R Z3947 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4422,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R Z5301 u84 84),Z1376,Z1376⟩,⟨(R u112 Z2378 112),Z6435,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,(R Z7160 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z481 u12 12),Z4754,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5579,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6730 u70 70),Z2700,Z2700⟩,⟨Z3581,Z7322,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z732 15),Z4882,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5799 u106 106),Z1923,Z1923⟩,⟨Z2966,Z6870,Z2966,Z2966⟩,⟨Z3746,(R Z7631 u52 52),Z3746,Z3746⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5177 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2147,(R Z6079 u70 70),Z2147,Z2147⟩,⟨(R u127 Z3152 127),(R Z7026 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4030,(R Z7795 u52 52),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R (R Z7843 u52 52) u108 108),(R u65 Z26 65)⟩,⟨Z1262,(R Z5229 u84 84),Z1262,Z1262⟩,⟨Z2235,(R Z6158 u52 52),Z2235,Z2235⟩,⟨(R u94 Z3213 94),(R Z7052 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4524,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1420 u12 12),Z5479,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R (R Z7199 u52 52) u82 82) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),Z4799,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,(R Z5656 u106 106),Z1737,Z1737⟩,⟨(R u63 Z2814 63),(R Z6760 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z7391 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5826,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3015 u106 106),(R (R Z6901 u70 70) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3848,(R Z7678 u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1302,(R Z5255 u84 84),Z1302,Z1302⟩,⟨Z2327,(R Z6234 u85 85),Z2327,Z2327⟩,⟨(R u63 Z3245 63),Z7097,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4614,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),Z5518,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2551 49),(R Z6662 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7237 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z634 15),Z4823,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z5724,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6812,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3672,(R Z7573 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z936,Z5116,Z936,Z936⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5866,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3068,(R Z6974 u70 70),Z3068,Z3068⟩,⟨Z3878,Z7742,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4366,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1338 u82 82),(R Z5284 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2355,(R Z6310 u85 85),Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z7129,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5558,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2634 113),(R Z6707 u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R (R (R Z7284 u52 52) u82 82) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z695 u30 30),Z4857,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R u49 Z2927 49),(R Z6843 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩,⟨⟨Z1038,Z5159,Z1038,Z1038⟩,⟨(R Z2134 u106 106),(R Z6030 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3118 u108 108),(R Z7003 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z3990,(R Z7764 u118 118),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4442 u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1390,(R Z5306 u84 84),Z1390,Z1390⟩,⟨(R Z2399 u106 106),(R Z6474 u108 108),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3324,(R (R Z7164 u52 52) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z488 76),Z4762,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1629 u30 30),Z5599,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2713 49),Z6738,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,Z7333,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z739 15),(R Z4888 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1931,Z5804,Z1931,Z1931⟩,⟨Z2978,(R (R Z6876 u108 108) u118 118),Z2978,Z2978⟩,⟨Z3765,Z7646,Z3765,Z3765⟩⟩,⟨⟨(R u88 Z1217 88),Z5186,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2151,(R (R Z6090 u52 52) u70 70),Z2151,Z2151⟩,⟨(R u127 Z3163 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4122 u84 84),(R (R Z7809 u52 52) u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R (R Z7815 u52 52) u118 118),(R u1 Z11 1)⟩,⟨Z1235,(R Z5213 u84 84),Z1235,Z1235⟩,⟨Z2156,(R Z6103 u82 82),Z2156,Z2156⟩,⟨Z3177,(R (R Z7036 u70 70) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z265,Z4466,Z265,Z265⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6546,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨Z3352,(R (R Z7170 u52 52) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z512,(R Z4770 u84 84),Z512,Z512⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨Z2755,(R Z6745 u52 52),Z2755,Z2755⟩,⟨Z3613,Z7353,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z751 79),Z4902,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨Z2988,(R (R Z6881 u52 52) u118 118),Z2988,Z2988⟩,⟨Z3814,Z7651,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4202 u84 84),(R (R Z7848 u108 108) u118 118),(R u65 Z31 65)⟩,⟨Z1283,(R Z5236 u84 84),Z1283,Z1283⟩,⟨(R Z2241 u111 111),(R Z6186 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3224 u118 118),Z7060,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4534,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1430 76),(R Z5491 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2534 113),Z6599,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7221 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z599 76),(R Z4806 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5687 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2837 127),(R Z6774 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3653,(R Z7411 u85 85),Z3653,Z3653⟩⟩,⟨⟨(R Z887 u22 22),(R Z5095 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2009 104),Z5836,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3860,(R Z7683 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1314 u30 30),(R Z5262 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2338,Z6258,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7105 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,Z4642,Z406,Z406⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5533,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2594,(R (R Z6679 u52 52) u108 108),Z2594,Z2594⟩,⟨Z3496,(R (R Z7254 u52 52) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z656 79),(R Z4831 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1820 36),Z5730,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u88 Z2892 88),Z6819,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3683,Z7589,Z3683,Z3683⟩⟩,⟨⟨(R Z966 u84 84),(R Z5131 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2090,(R Z5962 u82 82),Z2090,Z2090⟩,⟨Z3094,(R (R Z6980 u70 70) u118 118),Z3094,Z3094⟩,⟨Z3885,Z7747,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨Z1361,(R Z5290 u84 84),Z1361,Z1361⟩,⟨Z2366,(R (R Z6338 u52 52) u85 85),Z2366,Z2366⟩,⟨(R u127 Z3292 127),(R Z7135 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z459,Z4698,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5565,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2684,(R Z6719 u70 70),Z2684,Z2684⟩,⟨Z3561,(R (R Z7292 u82 82) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u94 Z707 94),Z4871,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1911,(R Z5789 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6853 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3729,(R Z7620 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z1141,Z5166,Z1141,Z1141⟩,⟨Z2140,(R Z6054 u70 70),Z2140,Z2140⟩,⟨(R Z3123 u108 108),(R (R Z7011 u70 70) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z4008,(R Z7773 u52 52),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R (R Z7834 u52 52) u108 108),(R u65 Z19 65)⟩,⟨Z1241,(R Z5220 u84 84),Z1241,Z1241⟩,⟨Z2192,Z6131,Z2192,Z2192⟩,⟨(R Z3199 u30 30),(R Z7041 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z300,(R Z4486 u106 106),Z300,Z300⟩,⟨Z1403,Z5430,Z1403,Z1403⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),(R Z4775 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5635 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2767,(R (R Z6749 u82 82) u85 85),Z2767,Z2767⟩,⟨Z3617,Z7361,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z760 15),(R Z5060 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1948 u40 40),(R Z5817 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2992,(R Z6885 u70 70),Z2992,Z2992⟩,⟨Z3827,Z7663,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4212 u84 84),(R (R Z7852 u52 52) u118 118),(R u1 Z36 1)⟩,⟨Z1288,(R Z5244 u84 84),Z1288,Z1288⟩,⟨(R u36 Z2256 36),(R Z6211 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3235 63),(R Z7066 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z349,Z4546,Z349,Z349⟩,⟨(R Z1442 u84 84),Z5506,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2540 113),(R Z6618 u52 52),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7226 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4813,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u36 Z1771 36),Z5700,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2847 127),(R Z6781 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3660,(R (R Z7429 u85 85) u108 108),Z3660,Z3660⟩⟩,⟨⟨Z922,Z5102,Z922,Z922⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z5842 u106 106),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u127 Z3050 127),(R Z6931 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3864,(R Z7687 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4342 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 Z1320 94),(R Z5267 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2343 u111 111),(R Z6274 u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4656 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5537,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6687 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R Z7262 u52 52) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z660 79),(R Z4842 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u36 Z1841 36) u40 40) u52 52),(R Z5736 u106 106),(R (R (R u36 Z1841 36) u40 40) u52 52),(R (R (R u36 Z1841 36) u40 40) u52 52)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6824 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3699,(R Z7594 u52 52),Z3699,Z3699⟩⟩,⟨⟨Z973,Z5142,Z973,Z973⟩,⟨Z2108,Z5999,Z2108,Z2108⟩,⟨Z3099,(R Z6995 u70 70),Z3099,Z3099⟩,⟨Z3930,(R Z7757 u118 118),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4402,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1370,(R (R Z5296 u84 84) u106 106),Z1370,Z1370⟩,⟨(R Z2370 u48 48),Z6411,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3297 127),(R Z7149 u52 52),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z478,Z4730,Z478,Z478⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5570 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6727 u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3577,(R (R Z7304 u52 52) u85 85),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z728 15),Z4877,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,Z5795,Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R Z6861 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3741,(R Z7626 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5173 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z6067 u70 70),Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z7015 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4024 u106 106),(R (R Z7789 u108 108) u118 118),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4170,Z7839,(R u65 Z23 65)⟩,⟨Z1254,(R Z5226 u84 84),Z1254,Z1254⟩,⟨Z2229,(R Z6150 u108 108),Z2229,Z2229⟩,⟨(R Z3203 u30 30),(R (R Z7048 u82 82) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z309 15),Z4519,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1412,(R Z5457 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z6563 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z7187 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4781 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5650,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z6755 u82 82),Z2806,Z2806⟩,⟨Z3632,(R Z7385 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5066 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1961 104),(R Z5822 u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3006,(R (R Z6896 u70 70) u108 108),Z3006,Z3006⟩,⟨Z3831,(R Z7673 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4230 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1296,(R Z5250 u84 84),Z1296,Z1296⟩,⟨Z2318,(R (R Z6222 u52 52) u82 82),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R (R Z7079 u52 52) u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4596 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1470 u30 30),Z5512,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6654 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,(R (R Z7233 u82 82) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z619 15),Z4818,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1791,Z5720,Z1791,Z1791⟩,⟨Z2855,Z6808,Z2855,Z2855⟩,⟨Z3668,(R (R Z7476 u52 52) u85 85),Z3668,Z3668⟩⟩,⟨⟨Z926,Z5112,Z926,Z926⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5851 u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3061 127),(R (R Z6968 u52 52) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3874,(R Z7738 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4350,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1327 94),(R Z5280 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2348,(R Z6286 u118 118),Z2348,Z2348⟩,⟨Z3264,(R Z7115 u52 52),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z437 65),(R Z4668 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1539 94),(R Z5552 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2624 113),(R (R Z6702 u52 52) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R (R Z7278 u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z689,Z4853,Z689,Z689⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z6828,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3706,Z7599,Z3706,Z3706⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z5147,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2130 u106 106),(R Z6023 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3110,(R (R Z6999 u70 70) u118 118),Z3110,Z3110⟩,⟨Z3963,(R (R Z7761 u108 108) u118 118),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R Z5302 u84 84),Z1382,Z1382⟩,⟨(R u112 Z2388 112),(R Z6438 u52 52),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,(R Z7161 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z483 u12 12),Z4757,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1606,Z5584,Z1606,Z1606⟩,⟨(R u49 Z2701 49),(R Z6731 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3582,(R Z7329 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z734 15),(R Z4883 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨Z2969,(R Z6871 u52 52),Z2969,Z2969⟩,⟨Z3749,(R Z7632 u118 118),Z3749,Z3749⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5178,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2148,(R (R Z6082 u70 70) u108 108),Z2148,Z2148⟩,⟨(R u127 Z3153 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4038,Z7804,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4187,(R (R Z7844 u108 108) u118 118),(R u65 Z27 65)⟩,⟨Z1265,(R Z5230 u84 84),Z1265,Z1265⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6159 u52 52),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3215,(R Z7053 u85 85),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z331 79),(R Z4526 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1423 76),Z5480,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R Z7201 u82 82) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z556 79),Z4800,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1757,Z5657,Z1757,Z1757⟩,⟨(R u63 Z2815 63),(R (R Z6761 u52 52) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7392 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z5827,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3016 u106 106),(R (R Z6905 u70 70) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3849,(R (R Z7679 u52 52) u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4250 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1303,(R Z5256 u84 84),Z1303,Z1303⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z7098,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4624 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),Z5519,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2569 113),(R Z6663 u52 52),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,(R Z7248 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),Z4824,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R Z5725 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6813 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3674,(R Z7575 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z941,Z5118,Z941,Z941⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5872,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3071,(R Z6976 u70 70),Z3071,Z3071⟩,⟨Z3879,(R Z7743 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4370,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5285 u84 84) u106 106),Z1341,Z1341⟩,⟨Z2356,(R Z6311 u85 85),Z2356,Z2356⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5559 u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2635 113),(R Z6711 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,(R (R Z7286 u82 82) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R Z696 u30 30),Z4858,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1896,Z5746,Z1896,Z1896⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3718,(R Z7607 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R Z1045 u22 22),Z5162,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,(R Z6031 u70 70),Z2135,Z2135⟩,⟨Z3119,(R (R Z7004 u70 70) u108 108),Z3119,Z3119⟩,⟨Z3994,Z7765,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z249,(R Z4444 u106 106),Z249,Z249⟩,⟨Z1392,(R Z5310 u84 84),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6482 u52 52),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z7165 u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z496 76),Z4765,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5601 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6739,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R Z7338 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z741 15),Z4889,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨Z2980,(R Z6877 u108 108),Z2980,Z2980⟩,⟨Z3773,(R Z7647 u108 108),Z3773,Z3773⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5190,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2152,(R (R Z6091 u52 52) u70 70),Z2152,Z2152⟩,⟨(R u127 Z3164 127),(R (R Z7031 u52 52) u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4123 u84 84),(R (R Z7810 u108 108) u118 118),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27775 ok27775)
