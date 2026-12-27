import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s36492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 828737101985349640) (lf 57349)) (node (lf 1318945) (lf 1117009268907638868) (lf 891820490707484728) (lf 1318945)) (node (lf 1495245659191197708) (lf 1008901985317683246) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 15772246187) (lf 891817738975625228) (lf 15772246187) (lf 15772246187))) (node (node (lf 1188963496369373188) (lf 3277173) (lf 891820487754694668) (lf 1188963496369373188)) (node (lf 1044936279962468516) (lf 7600842263873569800208) (lf 8707908158857985982556) (lf 1044936279962468516)) (node (lf 117112149942421) (lf 1080959575597252654) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 990882084351082532) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 107212584730648) (lf 8117513229723985657876) (lf 1187857)) (node (lf 2007219) (lf 1008889885857382424) (lf 2007219) (lf 2007219)) (node (lf 6241869853) (lf 963883575726948416) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 1044940128856637490) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 954858784151683107) (lf 828755795293700138) (lf 7896026202252887867526)) (node (lf 11806492703664705568816) (lf 95668786282524) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906709733) (lf 9150593986731289870426) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1062960575552520266) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3211601) (lf 990899679288590344) (lf 1597575)) (node (lf 303139) (lf 123156242071648) (lf 108864805142598) (lf 303139)) (node (lf 8781650092016033906830) (lf 136350717116474) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 1062972117002059788) (lf 7449960495) (lf 7449960495))) (node (node (lf 11342651529) (lf 3506557) (lf 8560280119092047478796) (lf 11342651529)) (node (lf 1400973) (lf 79169132642320) (lf 1400973) (lf 1400973)) (node (lf 16577650899) (lf 9150593962542034059310) (lf 16577650899) (lf 16577650899)) (node (lf 16443547861) (lf 122608701194278) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724123619464) (lf 95668450738204) (lf 8117369123332002562084) (lf 79724123619464)) (node (lf 31339772796967) (lf 7600842268271616311320) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832845012) (lf 1080983764853276736) (lf 14832845012) (lf 14832845012)) (node (lf 1007735) (lf 122608835657798) (lf 1007735) (lf 1007735))) (node (node (lf 10805780629) (lf 963877534855512118) (lf 108864805060656) (lf 10805780629)) (node (lf 56630687948871) (lf 954858784151683100) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 120959097626716) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 134148203995216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 6051198665889813790732) (lf 11074084997)) (node (lf 15369314469) (lf 7895891089861657165840) (lf 1062964973934575698) (lf 15369314469)) (node (lf 102157552558725185994768402) (lf 1080980470076670036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186161) (lf 105013293219860) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624369291) (lf 92369916657680) (lf 891794094777827348) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 7822347307946563190800) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2040021) (lf 9150512902146787754038) (lf 2040021) (lf 2040021)) (node (lf 16577781975) (lf 107764958707754) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 136352529055772) (lf 945846087204864036) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008889885857628184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450596896) (lf 9150548944137946316878) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023615) (lf 127558315704424) (lf 2023615) (lf 2023615))) (node (node (lf 119857170497674) (lf 10939760698) (lf 1098989367538040880) (lf 119857170497674)) (node (lf 13356277897) (lf 117653516058652) (lf 13356277897) (lf 13356277897)) (node (lf 1621357445551800420) (lf 891817738707189768) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162407) (lf 1098999263142862940) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 828739301008605196) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 1116971880478375952) (lf 990902974870585418) (lf 6715398561535624495238)) (node (lf 8929188018558074372242) (lf 7896026214343152943150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541480) (lf 860285396368900132) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 1008913528579162128) (lf 909834886801080340) (lf 5301739535)) (node (lf 1466419) (lf 963849493416689680) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 1116992771468492854) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 122610311200816) (lf 16712130805) (lf 16712130805))) (node (node (lf 14295441557) (lf 119859855032410) (lf 107763280248870) (lf 14295441557)) (node (lf 16711622825) (lf 8855392002071987912728) (lf 16711622825) (lf 16711622825)) (node (lf 1990887) (lf 8855446078252865290324) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 1044943972181205062) (lf 17249018081) (lf 17249018081))) (node (node (lf 516111) (lf 136352529055808) (lf 945863685833375794) (lf 516111)) (node (lf 1053962173398212802) (lf 116556554731548) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145129) (lf 1098983321566609416) (lf 16175145129) (lf 16175145129)) (node (lf 3309875) (lf 8559919828922833928200) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3162439) (lf 1044909887320358920) (lf 90119)) (node (lf 6509830173) (lf 1080981571400237142) (lf 990899682509815864) (lf 6509830173)) (node (lf 61028331806791) (lf 100066832941110) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389501035) (lf 1004413776973873164) (lf 8389501035) (lf 8389501035))) (node (node (lf 92918464454791) (lf 3408249) (lf 1044942875085570060) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 8855220860888101011472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832803989) (lf 8265069182209072152622) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 1062939679261450276) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 9003074038853966594068) (lf 44531361882121)) (node (lf 1515685) (lf 783718704340123672) (lf 1515685) (lf 1515685)) (node (lf 53332555767837) (lf 113258019799104) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 107764958822456) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 1008913530592428078) (lf 1044928579018293290) (lf 18143619751945)) (node (lf 1597507) (lf 113260972589084) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1117015861212676192) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 115461539381328) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3162451) (lf 8560199052099731406856) (lf 1335443)) (node (lf 1351843) (lf 131952335093872) (lf 111063828398154) (lf 1351843)) (node (lf 62128917192783) (lf 119858042454080) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 1004393986301149204) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 3408255) (lf 738671705970737172) (lf 2885787659)) (node (lf 1941669) (lf 1008885487811117072) (lf 1941669) (lf 1941669)) (node (lf 135804116164807) (lf 1116988373421981742) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 105014501179430) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 10939269148) (lf 8707691955289546227748) (lf 1204243)) (node (lf 65424633258023) (lf 9150368770466037219352) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1117015860944044096) (lf 778331) (lf 778331)) (node (lf 974943) (lf 13153992767) (lf 974943) (lf 974943))) (node (node (lf 10805780617) (lf 100066497888310) (lf 120959433146416) (lf 10805780617)) (node (lf 12027736546106338197510) (lf 1116988373152940060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 860277697908342792) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1004423677276291154) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 666609716033650700) (lf 13221601413)) (node (lf 56628540137479) (lf 9150269686876188377104) (lf 1062977068562481256) (lf 56628540137479)) (node (lf 120410953392339) (lf 1117010366607327318) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926083956785) (lf 990896931314827284) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1140957195) (lf 819744752043212816) (lf 1044916484390125588) (lf 1140957195)) (node (lf 855780147877691534) (lf 8855364976076177129488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711950489) (lf 954863184882860086) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 105015306240048) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 107214062026798) (lf 1098968476817162276) (lf 7748434236364146507923)) (node (lf 1515577) (lf 963853888912883736) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 1008919574550937678) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 134153573490804) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 116553870213155) (lf 129749620490288) (lf 85837127537679366701088780)) (node (lf 1908933) (lf 136347495432220) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 1004413776705437704) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 1062977070374420584) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 990868890009862156) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 92368640884752) (lf 8560280153176907939914) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 819750798014988334) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 122608701177892) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 1116999919636250640) (lf 1062957274131955732) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 8855446040869469945872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 123151745286202) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 134153237332016) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 131954482937968) (lf 1098986072358944806) (lf 1677910035)) (node (lf 67623924949035) (lf 8855401009271242670104) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 1080980467123880020) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1098987173548294214) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 954876383787122766) (lf 891810588123512882) (lf 1319055)) (node (lf 8634058124478159274122) (lf 117656066375708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 666609717040283660) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 666607514862911496) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 8707664918298619166728) (lf 1106053)) (node (lf 4362346513) (lf 1008926174237950042) (lf 909828285167910968) (lf 4362346513)) (node (lf 131405532717255) (lf 1080963977402253366) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177957) (lf 945832893937762316) (lf 16175177957) (lf 16175177957))) (node (node (lf 84122371432581) (lf 3539321) (lf 8560181039900245147660) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 819734301314039824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206597) (lf 8265096203806836424750) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 860280998456541222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 1080971123154092056) (lf 107763145768996) (lf 44533509398537)) (node (lf 16443187365) (lf 954855490180513816) (lf 16443187365) (lf 16443187365)) (node (lf 8389369941) (lf 1080980466318344256) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619436) (lf 122607895183416) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345598996) (lf 1116999921649516590) (lf 107764085309488) (lf 10330428900450345598996)) (node (lf 1614019) (lf 123156577386524) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 105014501302310) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 120952655151184) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3342675) (lf 1062924286098538504) (lf 872488965)) (node (lf 1351717) (lf 684626310076760080) (lf 1098989372907094090) (lf 1351717)) (node (lf 6510223377) (lf 11275305024) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 1004400583371014164) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 89619861889040) (lf 9002749779680795328532) (lf 5033517067)) (node (lf 1433647) (lf 927820693310537744) (lf 1433647) (lf 1433647)) (node (lf 14430150809) (lf 954863182198341686) (lf 14430150809) (lf 14430150809)) (node (lf 7986798647) (lf 1004423674323501094) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 116561319460892) (lf 945863684893851684) (lf 5570207763)) (node (lf 101717107957911) (lf 7600878297068635340824) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 136347764326464) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 115461875818578) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 113260637044794) (lf 108857020432432) (lf 1269787)) (node (lf 15503843527) (lf 963870381587218460) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 860280996443275272) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1098993765584724050) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 738667307924226060) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 79168729743376) (lf 945864778902536262) (lf 100617059377319)) (node (lf 120410819158163) (lf 1117015864165466208) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 1062930883168428052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9887580933094851559428) (lf 89619861864464) (lf 882806691966943252) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 8043735258429244735504) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 963870384137617462) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 122608834625584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 11275624512) (lf 8707908128071660404772) (lf 15944596496389)) (node (lf 66524816023577) (lf 83571205734424) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 8043744303011894837332) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 909835982755938374) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875768844) (lf 117660831105088) (lf 1044956066809086000) (lf 10478164982626875768844)) (node (lf 127556637982856) (lf 1008919572671741980) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257833) (lf 945830694914506760) (lf 15638257833) (lf 15638257833)) (node (lf 3326251) (lf 1099008059235991647) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 8560090967907697573900) (lf 13355901063)) (node (lf 101716168335497) (lf 963862688898400272) (lf 1044950569250865232) (lf 101716168335497)) (node (lf 1531287650685304852) (lf 1008901980485533742) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8255332403) (lf 909817291058266148) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 107212048400400) (lf 9002902902068126203924) (lf 11745239183)) (node (lf 133602945163411) (lf 1080943083728535568) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 1008919572671742010) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 122608701292594) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893331) (lf 13087604860) (lf 1044926379995037734) (lf 10268893331)) (node (lf 532543) (lf 9150566928849641881624) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 9150566962934502342742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 111057050402890) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 113260637421646) (lf 8560199075189475590194) (lf 1269903)) (node (lf 7315628107) (lf 1117015860944044060) (lf 7315628107) (lf 7315628107)) (node (lf 7181262891) (lf 1004392886252634124) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 7748299118475156291592) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8707691939896383438856) (lf 1597573)) (node (lf 15100813465) (lf 1080987066810892384) (lf 1062950674377605176) (lf 15100813465)) (node (lf 1071978770998051014) (lf 113260972589114) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 1044940126306500620) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268778629) (lf 3391869) (lf 1044912086343876620) (lf 10268778629)) (node (lf 1053937981793255562) (lf 8264961079325340647440) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 1004400584578973734) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 89620399226904) (lf 1062939679261065252) (lf 79724190736521)) (node (lf 2007189) (lf 92369178296344) (lf 2007189) (lf 2007189)) (node (lf 123709890978005) (lf 1008923970718318656) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056887) (lf 1004423675531460664) (lf 1056887) (lf 1056887))) (node (node (lf 101715094462601) (lf 107214598045750) (lf 891813885987192880) (lf 101715094462601)) (node (lf 15369674949) (lf 819750793317302300) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 122608834625599) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 127558314950736) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8707854069482969071624) (lf 2483134469)) (node (lf 1315106069256880132) (lf 684626312090026000) (lf 129755526299728) (lf 1315106069256880132)) (node (lf 1728595) (lf 1080977171541786702) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 891794096455729172) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 734170311808974864) (lf 882798995385434132) (lf 13624254603)) (node (lf 26941189316623) (lf 1008885487811166224) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761433) (lf 1080963973643763766) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 1098983323579875366) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 123158389325852) (lf 1098986072224727076) (lf 10403094675)) (node (lf 100617327796375) (lf 9150404799263056248856) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 8855392031758801862734) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 120959433171036) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 123158389325882) (lf 1098987168514752560) (lf 3959644171)) (node (lf 127008023109831) (lf 4295442460) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 860288693024784392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 1044957723861254236) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 8560027917512914272268) (lf 4764803079)) (node (lf 127005875314855) (lf 963849490866077712) (lf 1098987168514834502) (lf 127005875314855)) (node (lf 133605092909203) (lf 136350717149304) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 860278799299035172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 954852740864573456) (lf 8117396136133673811988) (lf 1171471)) (node (lf 1369129474381430800) (lf 954842294161932304) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138003542139091) (lf 9150593966940080570422) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 12818448432) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981046450943836164) (lf 116559508168788) (lf 91264834207782) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9150512885654113337368) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 963886876812034132) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 945864779774967878) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 131952334995520) (lf 1099008059235991600) (lf 221207)) (node (lf 58829979639883) (lf 981901273039798300) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899561) (lf 1044940126038065160) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 6789032397843495747592) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 828739302619283468) (lf 13745036271623)) (node (lf 128105521160357) (lf 92368641425424) (lf 1098999263142838352) (lf 128105521160357)) (node (lf 14295916693) (lf 927837185984954414) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 122606553006116) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 990873288056635412) (lf 11745222791)) (node (lf 12416606357) (lf 819738698689249304) (lf 12416606357) (lf 12416606357)) (node (lf 6241869909) (lf 1008923970718318650) (lf 6241869909) (lf 6241869909)) (node (lf 8389615731) (lf 945860937054306354) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 95662008434734) (lf 107763548422186) (lf 14429642899)) (node (lf 1564855) (lf 1008889887736987672) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1008923972597448790) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1004423676739420234) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 1008922875703066708) (lf 1098976173398556722) (lf 1826967)) (node (lf 6241787917) (lf 95668786380846) (lf 6241787917) (lf 6241787917)) (node (lf 15906726059) (lf 105012756086796) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 882795696045195272) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 107761266720776) (lf 90117)) (node (lf 2214830105) (lf 116561319788628) (lf 909834889216999480) (lf 2214830105)) (node (lf 1495254456089526284) (lf 1080959579355742254) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 9224444023324234301610) (lf 891789698409218060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1188963496839159814) (lf 3309941) (lf 909834886264209420) (lf 1188963496839159814)) (node (lf 1044928033423917192) (lf 7822203192758487072784) (lf 9003056064037875679324) (lf 1044928033423917192)) (node (lf 134704470319253) (lf 1116988373153087534) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 1004423674189283364) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854093) (lf 89620398735384) (lf 8707854076080038838292) (lf 26939175854093)) (node (lf 12013838485) (lf 1080947480969052184) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605853) (lf 1008919572671742016) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1062954527366152242) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 954858789453594670) (lf 107763548684330) (lf 1253401)) (node (lf 11806492703664705568800) (lf 100066832859164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 1008926171620704346) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 1062972121162809418) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1062957273326649352) (lf 1204363)) (node (lf 319523) (lf 123158389555296) (lf 990900782826750022) (lf 319523)) (node (lf 6510223439) (lf 113260972589120) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 1098955282677751820) (lf 7449731119) (lf 7449731119))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 8707854071681992327180) (lf 6198790635083801870468)) (node (lf 1941675) (lf 927820693310488592) (lf 1941675) (lf 1941675)) (node (lf 14430134423) (lf 1008901982364893230) (lf 14430134423) (lf 14430134423)) (node (lf 1117027414004498644) (lf 891817740720455718) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662170764) (lf 107214061027356) (lf 9002812838871671652388) (lf 87970662170764)) (node (lf 31339772796951) (lf 7822203197156533583896) (lf 31339772796951) (lf 31339772796951)) (node (lf 15034196180) (lf 1117012562409111616) (lf 15034196180) (lf 15034196180)) (node (lf 1007727) (lf 111063829307466) (lf 1007727) (lf 1007727))) (node (node (lf 10268876937) (lf 1008913531129298998) (lf 111063828348976) (lf 10268876937)) (node (lf 47834057990151) (lf 963865983540641820) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 860264503768612872) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 134155384815696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 666609713886167052) (lf 13221568645)) (node (lf 1351813) (lf 8043465042451602014224) (lf 1098993770953605202) (lf 1351813)) (node (lf 102158438002440724053245970) (lf 1117009267095699540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 81370236452884) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624500363) (lf 107213659176976) (lf 81369229557780) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 7896134284241535614992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1745049) (lf 8265096208204882935862) (lf 1745049) (lf 1745049)) (node (lf 16577781943) (lf 909832139498405930) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 10939760668) (lf 990882084149657636) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1116976278525132824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821469) (lf 963883578277150798) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 129755526979692) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 13087244346) (lf 115454224498736) (lf 15944730714125)) (node (lf 1908935) (lf 119852807749660) (lf 1908935) (lf 1908935)) (node (lf 1621361843598311524) (lf 891787499385962504) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211559) (lf 1099000919389798492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 107761535156236) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 79173158928400) (lf 1044946171204337738) (lf 8486322024707362447522)) (node (lf 8929206032956583854226) (lf 8264961095818015064110) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663525096) (lf 860288694903832612) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154239499) (lf 1080953530431176720) (lf 107762072289300) (lf 3154239499)) (node (lf 32439284424723) (lf 8855419019271705673744) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 113254932676666) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130793) (lf 127556167467056) (lf 16712130793) (lf 16712130793))) (node (node (lf 14295408773) (lf 123156577935456) (lf 945863685028069414) (lf 14295408773)) (node (lf 16711622809) (lf 9150539907251877609496) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 9150593983432754987092) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 1062958376529264710) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 10939760704) (lf 990899682107162674) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 1008923970718318620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016041) (lf 1098953083654496264) (lf 16712016041) (lf 16712016041)) (node (lf 3326259) (lf 8707493781512778776584) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 1062924286098276360) (lf 155655)) (node (lf 2214797329) (lf 1117010368419266646) (lf 1044942878038360120) (lf 2214797329)) (node (lf 61028197556295) (lf 954863187835650102) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389533805) (lf 105012756348940) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731907719) (lf 3424633) (lf 1062957273595084812) (lf 9731907719)) (node (lf 1400875) (lf 9150368766067990708240) (lf 1400875) (lf 1400875)) (node (lf 16443416773) (lf 9150512897748741242926) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867123) (lf 1098983323445657636) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26940249612301) (lf 981891931351760920) (lf 747687703466000420) (lf 26940249612301)) (node (lf 1515669) (lf 819747501359153176) (lf 1515669) (lf 1515669)) (node (lf 8389402717) (lf 963886874261880896) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 122608701341752) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 1080959579020197934) (lf 1062942977796210730) (lf 31337759285257)) (node (lf 581699) (lf 116559507521564) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1117024657305698416) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 115455096930384) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3195219) (lf 945830694042075144) (lf 1597587)) (node (lf 1368227) (lf 131954482577520) (lf 990902981850005578) (lf 1368227)) (node (lf 53331750412305) (lf 123156577386560) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1004396185324437524) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 3441023) (lf 6789140490831622602772) (lf 5033271307)) (node (lf 15906152589) (lf 1080943082922786832) (lf 15906152589) (lf 15906152589)) (node (lf 9076798001593970114710) (lf 100059853570102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 945860936248999974) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 13086752796) (lf 891820489365307428) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 783709906368053272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 123153624596544) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 13154902096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458905) (lf 107214598537270) (lf 127556503011376) (lf 12416458905)) (node (lf 12027736550504384708614) (lf 95665833492508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 738665112055087112) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1044950569250971730) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8117234002149041668108) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 684626316519211024) (lf 1099005865581510760) (lf 10847144912193109418018)) (node (lf 133605092925651) (lf 117659019477078) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 990873288258060308) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1946263563) (lf 878301992559493136) (lf 1062930883168043028) (lf 1946263563)) (node (lf 1071961176664260774) (lf 9150512881256066826256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2039961) (lf 8043744286519220420662) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 105015708942384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 107214598897718) (lf 8560280132286187012132) (lf 1220629)) (node (lf 35737953558553) (lf 1008889885857677336) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 9150666037728258162766) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 134153572876383) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875818004) (lf 116553870237760) (lf 134148203872304) (lf 10478164982626875818004)) (node (lf 1613961) (lf 8322023452) (lf 1613961) (lf 1613961)) (node (lf 132506789404841) (lf 105012487913480) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 1099005865245966440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 1044912086343614476) (lf 11208351879)) (node (lf 101716168335525) (lf 92368640933904) (lf 8707908148962381332554) (lf 101716168335525)) (node (lf 51132995624981) (lf 95661807058990) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 891802892548751396) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 79173158985744) (lf 1098986071150985236) (lf 5301985295)) (node (lf 12282388627) (lf 9150593946049359642640) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 131948912050234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114409) (lf 134148203995184) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691192343) (lf 136350717468792) (lf 891803991053746214) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 9150548914451132366872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 1117009264142909524) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1098987168514957382) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 8117459203021131530290) (lf 1564833)) (node (lf 6241787979) (lf 1008926169741606940) (lf 6241787979) (lf 6241787979)) (node (lf 7315742763) (lf 1004384090159480844) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 6789068426640514777096) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 9002812823478508863496) (lf 1138821)) (node (lf 6509830161) (lf 1008926176385433690) (lf 8707773031077955321912) (lf 6509830161)) (node (lf 113813078204559) (lf 1116992774421282870) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957302051044) (lf 990896930777956364) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 92918464454789) (lf 3187075) (lf 8117477196528920117260) (lf 92918464454789)) (node (lf 11745452171) (lf 7600878292670588829712) (lf 11745452171) (lf 11745452171)) (node (lf 121510330671253) (lf 8855392014166615818286) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306045013) (lf 105014500917286) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 82209907356971112272592904) (lf 1116982327987077144) (lf 90165322580004) (lf 82209907356971112272592904)) (node (lf 16443187349) (lf 1008898685709058072) (lf 16443187349) (lf 16443187349)) (node (lf 6241820701) (lf 1117009263874179136) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619420) (lf 1004418177973239864) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330428900450345598984) (lf 95668451377198) (lf 97861903990832) (lf 10330428900450345598984)) (node (lf 1630403) (lf 131952670539804) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 105015306608690) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 122610311200848) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1098953083654373384) (lf 1409359877)) (node (lf 160531180961796) (lf 756688309945827344) (lf 115461874925648) (lf 160531180961796)) (node (lf 7583965201) (lf 954876381975183438) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 107764958527508) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 13086515228) (lf 747678905225494548) (lf 9597722763)) (node (lf 26941189349415) (lf 954842291477413904) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843415) (lf 963870381587300406) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 1044940128051331110) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 117660831105052) (lf 990899681167638564) (lf 5570256915)) (node (lf 135802102669491) (lf 7822239225953552613400) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 7896161339924160348238) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 115461875032146) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 113262784528442) (lf 945864778902454320) (lf 3959660571)) (node (lf 13893165191) (lf 1080963973643681820) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 105012487651336) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1099000918718709842) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3473761) (lf 882795696313630732) (lf 1105927)) (node (lf 96218610196615) (lf 79169132396560) (lf 990900775847329862) (lf 96218610196615)) (node (lf 133604958691475) (lf 123156577615968) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279994892218925104) (lf 1062972117538930708) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731940491) (lf 107212047908880) (lf 7305739396888977145876) (lf 9731940491)) (node (lf 62126769446959) (lf 8265096187314162008080) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357961242) (lf 8265123229802647207990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515496) (lf 111063492804656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 13087604800) (lf 828753594659766310) (lf 46731190542357)) (node (lf 1405189058732695576) (lf 7896134288639582126104) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 106994141370981130044981282) (lf 8265105231896812109908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 108864469598278) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 119859854393408) (lf 1062970465587003440) (lf 270363)) (node (lf 1663051) (lf 1080977167783411740) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1004418174752014344) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 5460866824533992112136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 9002812825677532119052) (lf 13356032135)) (node (lf 128105521160359) (lf 1008898685172187152) (lf 1098993765584617552) (lf 128105521160359)) (node (lf 14832804051) (lf 1080959575597203502) (lf 14832804051) (lf 14832804051)) (node (lf 7718199347) (lf 1004413778584485924) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 107212584484888) (lf 909808493958610964) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1116971880747565072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 1117005965339246650) (lf 6510321755) (lf 6510321755)) (node (lf 16712016057) (lf 891817741525762098) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893319) (lf 819750800632234030) (lf 1062940778772955174) (lf 10268893319)) (node (lf 516155) (lf 981868289972715544) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 981902374833176662) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 122609103142986) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 113262784905294) (lf 945853783786258482) (lf 1564827)) (node (lf 6241738765) (lf 123153624596508) (lf 6241738765) (lf 6241738765)) (node (lf 16040960235) (lf 860278797688422412) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 8117233999950018412552) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 909834885995773960) (lf 1138823)) (node (lf 15100813457) (lf 1080987068958376032) (lf 8560280143281303289912) (lf 15100813457)) (node (lf 999912930287337614) (lf 116559507521594) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 1044912086343999500) (lf 7584211023) (lf 7584211023))) (node (node (lf 11342520453) (lf 3416479) (lf 1062926485121794060) (lf 11342520453)) (node (lf 1400997) (lf 8855256889685120040976) (lf 1400997) (lf 1400997)) (node (lf 12618104422856248672278) (lf 8855401021365870575662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662549) (lf 860288695038050342) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417976457) (lf 107212585271320) (lf 882803394505752612) (lf 88520417976457)) (node (lf 16443023509) (lf 6715398552731947221016) (lf 16443023509) (lf 16443023509)) (node (lf 123160135155924) (lf 1080981565829988416) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056879) (lf 1062950674377728056) (lf 1056879) (lf 1056879))) (node (node (lf 10268893321) (lf 927848737836482614) (lf 101160438923312) (lf 10268893321)) (node (lf 14295801989) (lf 95661404307484) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 111063492976714) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 129749620613200) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 9003001974662858768392) (lf 2483200005)) (node (lf 1315106069256880132) (lf 684626312492679184) (lf 134153572876368) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 1117005968560816206) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913457) (lf 1004411578487455764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 8707628896098669903892) (lf 11476787339)) (node (lf 61026184060967) (lf 1080943082922835984) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843413) (lf 1116992771199598646) (lf 1843413) (lf 1843413)) (node (lf 16712130743) (lf 1099000915765919782) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 131952334995484) (lf 8117459195324550135844) (lf 12013707411)) (node (lf 135801968418983) (lf 819738703387082776) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 954876379022393422) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056383) (lf 122610312052828) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 131952334995514) (lf 111056043720752) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 117653516009500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 107764958429192) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 1062970471157170268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 882796795825274892) (lf 2617368583)) (node (lf 127004935774343) (lf 981863889643995152) (lf 8707854103567829532742) (lf 127004935774343)) (node (lf 133605361344659) (lf 819750793585803310) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 1004393987374891044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973579) (lf 954870333050617872) (lf 8560117993903508357140) (lf 1140973579)) (node (lf 1369155863667154990) (lf 8265105194513416765456) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510733439131) (lf 1008906380411404342) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 6375997488) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876947) (lf 116561320149076) (lf 882806693174902822) (lf 10268876947)) (node (lf 101717107875993) (lf 927825094444171288) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876163) (lf 8265123246295321624660) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 1004418178912763974) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 131948912074816) (lf 828760193340211250) (lf 221199)) (node (lf 58829174300683) (lf 1008922871206674460) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638241449) (lf 1044909887320743944) (lf 15638241449) (lf 15638241449)) (node (lf 3162419) (lf 882782501905465352) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3539313) (lf 8117396131735627300876) (lf 13745036271621)) (node (lf 128104447385737) (lf 6715398548333900709904) (lf 1062977062656868432) (lf 128104447385737)) (node (lf 121510330785989) (lf 954858784151830574) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 945846088077295652) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 1044916484390387732) (lf 13892706439)) (node (lf 16443187379) (lf 83567178907672) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605909) (lf 1117012562409111610) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 990896933328093234) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 107214061174830) (lf 93463857463338) (lf 12282159239)) (node (lf 1564847) (lf 9150666008041444212760) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 9150666042126304673878) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1044946177043005514) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 1008922877850550356) (lf 8707908135768241799218) (lf 1564815)) (node (lf 7315529741) (lf 95668786429998) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 860285394758287372) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 738665111048454152) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 74772159791112) (lf 155653)) (node (lf 2214830097) (lf 1008923975214694486) (lf 107764488208440) (lf 2214830097)) (node (lf 1695823) (lf 1116988376374771758) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1004411577950584844) (lf 1941613) (lf 1941613))) (node (node (lf 1188963496839159812) (lf 3252619) (lf 107761535418380) (lf 1188963496839159812)) (node (lf 8560118005452542083208) (lf 7895990169053459496976) (lf 9003074078436385194076) (lf 8560118005452542083208)) (node (lf 14832804037) (lf 95665833639982) (lf 14832804037) (lf 14832804037)) (node (lf 16309182643) (lf 1044925280483532836) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 107212584779800) (lf 8707908119275567382548) (lf 26939175854089)) (node (lf 16443138213) (lf 1116976278524887064) (lf 16443138213) (lf 16443138213)) (node (lf 6510321749) (lf 1080977167783411776) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 1062947375842844722) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 981880382318559267) (lf 990899681570291754) (lf 13745439023113)) (node (lf 11806492703664705503264) (lf 11274764316) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 1098989367538212938) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3293521) (lf 1098986070345678856) (lf 1335435)) (node (lf 352291) (lf 1117024659922944112) (lf 1062958376864809030) (lf 352291)) (node (lf 7583965263) (lf 116559507521600) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 1004392886789505044) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3359103) (lf 8707908114877520871436) (lf 1138699)) (node (lf 15906201741) (lf 954842291477364752) (lf 15906201741) (lf 15906201741)) (node (lf 16577650887) (lf 9150666020136072118318) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1004411579695415334) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170760) (lf 107214597963804) (lf 882806693040685092) (lf 87970662170760)) (node (lf 65424767508531) (lf 8264925054926368129048) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826911) (lf 119855089664064) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 111063828521034) (lf 1007711) (lf 1007711))) (node (node (lf 12416393365) (lf 1080971125167358006) (lf 13153992752) (lf 12416393365)) (node (lf 12027736550504854511682) (lf 1008901980485435420) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 630578720997998600) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 990907379560972370) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 1876133) (lf 8264825971336519286800) (lf 1062970471492714588) (lf 1876133)) (node (lf 102158438020455122562727954) (lf 116559507849300) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084153393) (lf 122605479264276) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7453250302387237781643) (lf 783715955024183312) (lf 945837291111579668) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 8043708236831480463376) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040033) (lf 8855392018564662329398) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 1062954526829281322) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 13087244316) (lf 1044925280483409956) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 927825091357048856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 8855446074954330406990) (lf 15101304993) (lf 15101304993)) (node (lf 1958079) (lf 129755526299743) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 113260637044800) (lf 120952453726256) (lf 51129237020685)) (node (lf 1630345) (lf 123151745286172) (lf 1630345) (lf 1630345)) (node (lf 1621361844068098150) (lf 1004411577682149384) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227943) (lf 1062977068226936936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 891789696731316236) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 783718703803252752) (lf 1062960569982255178) (lf 8486285992611741450374)) (node (lf 8929206034056095482002) (lf 8855256906177794457646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 107764958658596) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 1080971122617221136) (lf 945863683820109844) (lf 5301723147)) (node (lf 63225878470707) (lf 9150566924451595370512) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 116553870213178) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130745) (lf 127550328922160) (lf 16712130745) (lf 16712130745))) (node (node (lf 954846693886673028) (lf 123158389915744) (lf 990899681301856294) (lf 954846693886673028)) (node (lf 1116994424628641944) (lf 8043744270026546003992) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1892515) (lf 1008922873085821012) (lf 1892515) (lf 1892515)) (node (lf 141303889133792) (lf 1062958370959122502) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1319067) (lf 8322048064) (lf 1098986073164251186) (lf 1319067)) (node (lf 1053955576127045770) (lf 1080981565829988380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 1099000913752653832) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 9002641686692668473352) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 882803392626704392) (lf 155659)) (node (lf 4362346521) (lf 117658683932758) (lf 1062957276547874872) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 963870387090407478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 76972189941772) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92919001325703) (lf 3449251) (lf 891789697402585100) (lf 92919001325703)) (node (lf 10994520702000933650442) (lf 783705508321542160) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295802005) (lf 927837189072076846) (lf 14295802005) (lf 14295802005)) (node (lf 66528306159701) (lf 1098968476817285156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44533509398541) (lf 1008895936929988632) (lf 882798996459175972) (lf 44533509398541)) (node (lf 2007225) (lf 92369177804824) (lf 2007225) (lf 2007225)) (node (lf 6510321693) (lf 981901273039798336) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366109) (lf 891813887665029176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 1080971124630487086) (lf 8707908131370195288106) (lf 84626873552489231146975240)) (node (lf 614467) (lf 117659019165724) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 105012756471820) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 122609640030288) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 990866690986868744) (lf 7158066364012550996100)) (node (lf 1400995) (lf 136350381604984) (lf 1044946177378549834) (lf 1400995)) (node (lf 62127843434513) (lf 131952670539840) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 105013292957716) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885902347) (lf 3506559) (lf 882795696850501652) (lf 2885902347)) (node (lf 1941645) (lf 1116971880478621712) (lf 1941645) (lf 1941645)) (node (lf 15101255893) (lf 1116992771199549494) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 1004418176765280294) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 113260637044764) (lf 909834887874822180) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 819738698957897752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 1117024657037197376) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 13154115664) (lf 2105595) (lf 2105595))) (node (node (lf 12416393353) (lf 10939269178) (lf 129755526299696) (lf 12416393353)) (node (lf 98531217821735768159698950) (lf 100059853537308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 860278797419986952) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 1062964968028889170) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8559955859918876213260) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 92368640638992) (lf 1099008064604766316) (lf 10847144907794593103878)) (node (lf 118211795902611) (lf 1008926174573494362) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225344864161882050265136) (lf 1004423673115541524) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1946296333) (lf 89619861815312) (lf 1098959680723877908) (lf 1946296333)) (node (lf 1071961176664260750) (lf 927820696397660176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1117015867253227672) (lf 8265105215404137693238) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 66528440295481) (lf 13154902064) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15944596496403) (lf 11275624506) (lf 8707854084876131860516) (lf 15944596496403)) (node (lf 66524816023607) (lf 1080947480969347096) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 1080977168588996686) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 134155385471092) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875817996) (lf 116561319460928) (lf 990907372917112880) (lf 10478164982626875817996)) (node (lf 15637979273) (lf 954876376337989660) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 74773166686216) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 1099005860212703327) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1062926485121531916) (lf 13355835527)) (node (lf 92919941079177) (lf 927833891879370768) (lf 9003056054142271029322) (lf 92919941079177)) (node (lf 64327135158293) (lf 954858784151781422) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 1004411579561197604) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 89619862355984) (lf 891794095449096212) (lf 9731956875)) (node (lf 16308953267) (lf 1008885489690476560) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 136347495432250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114361) (lf 107764958773298) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838675991) (lf 136352529449080) (lf 8707755006783841157158) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 963853891463200792) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 8265123247394833252438) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1099000917913403462) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 1080977173353726030) (lf 9002902918560800620594) (lf 1826977)) (node (lf 7315529803) (lf 119855089664028) (lf 7315529803) (lf 7315529803)) (node (lf 7449960491) (lf 860277698176778252) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 882786899952041992) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 882806691161636872) (lf 1204357)) (node (lf 6510092321) (lf 1117012567442522202) (lf 990893079265935416) (lf 6510092321)) (node (lf 131405532717199) (lf 100066833432630) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 990868890211549196) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 3219847) (lf 8560199054298754662412) (lf 9731907717)) (node (lf 15772016811) (lf 7822239221555506102288) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 9150539919346505515054) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 122606686961702) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429036952849072140) (lf 1116976278525206552) (lf 990882084149395492) (lf 82209907429036952849072140)) (node (lf 1351829) (lf 1080956279747117080) (lf 1351829) (lf 1351829)) (node (lf 68725718556701) (lf 116556554731584) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227553884) (lf 990896933730746424) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330428900450345582600) (lf 107214061666350) (lf 1098976173398310960) (lf 10330428900450345582600)) (node (lf 1663171) (lf 136350717116444) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 105015709261880) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 127556167467088) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 8117513223126915891208) (lf 2483101701)) (node (lf 160535408844834) (lf 6420151563962208682000) (lf 120959433146448) (lf 160535408844834)) (node (lf 62128917192721) (lf 963883581229940814) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 107762072412180) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 95668450910254) (lf 882796796362145812) (lf 10403029131)) (node (lf 26941189349391) (lf 963849490866372624) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711950551) (lf 981884780365217846) (lf 16711950551) (lf 16711950551)) (node (lf 16712130803) (lf 1062954526560845862) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 119859854393372) (lf 1044942876696182820) (lf 5570453523)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 8043735292514105196622) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 122609640964178) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 116561319460922) (lf 990900775847247920) (lf 6107144219)) (node (lf 15503909063) (lf 1116992771199516700) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 74773166424072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 1044956072647655516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 738667310071709708) (lf 1006706695)) (node (lf 127005338443943) (lf 927820693310242832) (lf 1044943972181082182) (lf 127005338443943)) (node (lf 133605361377491) (lf 1117024660258488432) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 1098959680724262932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940485) (lf 927831143100301328) (lf 7453313349478921994260) (lf 9731940485)) (node (lf 62125695688721) (lf 8855391997673941401616) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 8855419040162426601526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 122609103093808) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182728842672787832836) (lf 113260973285454) (lf 107763279986726) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 8265069170114444247064) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 8855401042256591503444) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 108858027147334) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 123156241842240) (lf 1098999263142838320) (lf 270359)) (node (lf 6107553867) (lf 1117005965339246620) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388457) (lf 990896930509520904) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 6051162634893771505672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 882806691430072332) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1080956279210246160) (lf 1044956066809086032) (lf 128104447402121)) (node (lf 14295916741) (lf 1116988373153038382) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 105014366961700) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 92369916723224) (lf 8560199058696801173524) (lf 11745222795)) (node (lf 1515699) (lf 92369177509912) (lf 1515699) (lf 1515699)) (node (lf 68725987057755) (lf 1008922871206674490) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 1004411580500721714) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 95668450836526) (lf 8707854085975643488294) (lf 12282175639)) (node (lf 516151) (lf 8855446045267516456984) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 8855446079352376918102) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1004418179181199434) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 963886879429279828) (lf 990889780731052082) (lf 1237135)) (node (lf 7315480589) (lf 1117024657037197340) (lf 7315480589) (lf 7315480589)) (node (lf 16846266603) (lf 1004393985764278284) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 8707529810309797806088) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 107761266982920) (lf 1204359)) (node (lf 123156108083344) (lf 1117015863829921888) (lf 8707854095871248138296) (lf 123156108083344)) (node (lf 1071978770998050958) (lf 123156577386554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 1044957718492545036) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268844169) (lf 3441021) (lf 1098955282677628940) (lf 10268844169)) (node (lf 11476967565) (lf 9150404794865009737744) (lf 11476967565) (lf 11476967565)) (node (lf 12618104422856248573974) (lf 963865986091106350) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 1004403883113906214) (lf 16712114405) (lf 16712114405))) (node (node (lf 720655664502898824) (lf 11275624476) (lf 7453286336677250744356) (lf 720655664502898824)) (node (lf 1098979476094877844) (lf 783709901938868248) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123160135155924) (lf 1117010363385823296) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056863) (lf 108864806051910) (lf 1056863) (lf 1056863))) (node (node (lf 12416393367) (lf 954863187500105782) (lf 1044936275599491120) (lf 12416393367)) (node (lf 1026937276495052932) (lf 95661806960668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 115461539487826) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 129757338239056) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 8707908112678497615880) (lf 9463472261)) (node (lf 1384613) (lf 7600743184681767469072) (lf 990907379896516690) (lf 1384613)) (node (lf 50033618214931) (lf 963886879764824148) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 909832138022010900) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 89619861569552) (lf 828743699055116308) (lf 13624270987)) (node (lf 61026049810447) (lf 1116971880478670864) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711950549) (lf 100063880151094) (lf 16711950549) (lf 16711950549)) (node (lf 16577880279) (lf 105014769352746) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 131954482479132) (lf 8117477209723059650596) (lf 14161191059)) (node (lf 135801968320663) (lf 83567179153432) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 8265105228598277226574) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 127556503724136) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 131954482479162) (lf 990902974870536240) (lf 14698111123)) (node (lf 1630405) (lf 113254932676636) (lf 1630405) (lf 1630405)) (node (lf 13282196226605860044900) (lf 107761267105800) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 1062970465587028060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 747674509326467084) (lf 4764852231)) (node (lf 100617059360903) (lf 1008885487810871312) (lf 9003002008747719229510) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 819750793988456494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507124990184) (lf 105014366699556) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973575) (lf 963877532305375248) (lf 8707691946493453205524) (lf 1140973575)) (node (lf 1369155862660497424) (lf 8855401004873196158992) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 138003542139083) (lf 9150666024534118629430) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 115461539381296) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408787) (lf 117659019796566) (lf 7305739406784581795878) (lf 14295408787)) (node (lf 136901614297257) (lf 7896161310237346398232) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 8855419056655101018196) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 990900776048754758) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 131954482479168) (lf 891820490304831538) (lf 778267)) (node (lf 129207314800843) (lf 1080980466318344220) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081641) (lf 1062954524547579912) (lf 16712081641) (lf 16712081641)) (node (lf 3195187) (lf 630578719991365640) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 8560117989505461846028) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 783705503892357136) (lf 1099005860212703312) (lf 128105521160329)) (node (lf 121510330785941) (lf 963865983540789294) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 1004418176631062564) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 819744752580083736) (lf 1062930883168305172) (lf 13892968591)) (node (lf 1466533) (lf 963853888912588824) (lf 1466533) (lf 1466533)) (node (lf 51133398294557) (lf 1117024657037197370) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 990889780932476978) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 927837191689322542) (lf 990885382684278826) (lf 14429642887)) (node (lf 35737953509409) (lf 1080947481775046680) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693605) (lf 1080981566635507798) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 1044946171204460618) (lf 3260681) (lf 3260681))) (node (node (lf 1826959) (lf 1080980469741125716) (lf 9003056040948131495986) (lf 1826959)) (node (lf 7315628045) (lf 954858789789138990) (lf 7315628045) (lf 7315628045)) (node (lf 16040943787) (lf 107764958461964) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 8117306057544056471560) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 990866690986606600) (lf 286725)) (node (lf 4362346525) (lf 1008923977362178134) (lf 945863686236028984) (lf 4362346525)) (node (lf 44535523139655) (lf 95668786921518) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194667) (lf 909832137485139980) (lf 7584194667) (lf 7584194667))) (node (node (lf 84122371432583) (lf 3375481) (lf 990899679557025804) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 8264925050528321617936) (lf 9003074085033454960744) (lf 1044936279962468488)) (node (lf 16443482325) (lf 7822347324439237607470) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 1062954526426628132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 927848735823216664) (lf 9003056024455457079316) (lf 26939175837705)) (node (lf 16443138197) (lf 83571205439512) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 1117005965339246656) (lf 68725987057749) (lf 68725987057749)) (node (lf 138004951548122) (lf 1098983324385181746) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 990885382684540970) (lf 31337759301641)) (node (lf 96718788228421268019740704) (lf 11274813468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241445) (lf 1080987064193646688) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 1099000918181838922) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3342673) (lf 891787498379329544) (lf 1597579)) (node (lf 417827) (lf 1117024662070427760) (lf 1098987173883838534) (lf 417827)) (node (lf 5436465169) (lf 117659019165760) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 860278798225293332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 3383707) (lf 9003056020057410568204) (lf 1812045835)) (node (lf 1351821) (lf 981863889644240912) (lf 1351821) (lf 1351821)) (node (lf 14430036119) (lf 1080959576402952238) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 909832139229970470) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662154376) (lf 13086703644) (lf 8560118002699601379364) (lf 87970662154376)) (node (lf 30239992635415) (lf 8855220865286147522584) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1080987063388209216) (lf 794719) (lf 794719)) (node (lf 974959) (lf 122609104093258) (lf 974959) (lf 974959))) (node (node (lf 101715631349897) (lf 1116999922186387510) (lf 115461874925616) (lf 101715631349897)) (node (lf 12027664488512300269574) (lf 1080959575597105180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 666607518017028104) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 990907373118521426) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 882786900220477452) (lf 11074117765)) (node (lf 1368103) (lf 8855121781696298680336) (lf 1098999268511744092) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 1008923975550238806) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129454063665) (lf 1004418175557320724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 878297594512916496) (lf 990873288056373268) (lf 1155085)) (node (lf 131403384971431) (lf 8265069165716397735952) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843353) (lf 9150539923744552026166) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 1098983323848310826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 95668787241006) (lf 1062939679261327396) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 954846689523925016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 9150593980134220103758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 129757338959980) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10477894764999764770828) (lf 113262784528448) (lf 127550328799280) (lf 10477894764999764770828)) (node (lf 15637995657) (lf 131948912050204) (lf 15637995657) (lf 15637995657)) (node (lf 1621361844068098148) (lf 909832137216704520) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260711) (lf 1062977062656868447) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 76971183046668) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 819747500822282256) (lf 8560235117180634153034) (lf 8486322021408760414342)) (node (lf 1744981) (lf 9150404811357684154414) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 107763146154020) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239495) (lf 1116982327450206224) (lf 990899680093896724) (lf 3154239495)) (node (lf 11289920813158002606098) (lf 981863891926204432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 119852807749690) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 129749620613168) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 131952670957680) (lf 1062957275339915302) (lf 1237015)) (node (lf 32439015923739) (lf 8265105198911463276568) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 9150666041026793046100) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1062972120894373958) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 13087244352) (lf 7453376416366379712562) (lf 1319063)) (node (lf 1053962173196812426) (lf 1117010363385823260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 860268902083624972) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 6051198663690790535176) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 801715505831755784) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 117660831416406) (lf 1098986073566904376) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 1008906383364194358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 122604942393356) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342520455) (lf 3506553) (lf 8117459182130410602508) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 819734300911386640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443416725) (lf 7896161322331974303790) (lf 16443416725) (lf 16443416725)) (node (lf 68727329415253) (lf 1099000915631702052) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26940249612297) (lf 1008913529116033048) (lf 828752495148138532) (lf 26940249612297)) (node (lf 12416491669) (lf 927833892416241688) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057693) (lf 1008922871206674496) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 1004411580903374904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330320810210796666888) (lf 1116988376039227438) (lf 828760191729549360) (lf 10330320810210796666888)) (node (lf 680003) (lf 119858042454044) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 122606687084582) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 120959097602128) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1044909887320621064) (lf 1089541)) (node (lf 1466531) (lf 136352529088632) (lf 1062960575888064586) (lf 1466531)) (node (lf 7584096337) (lf 136350717116480) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 122605479002132) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 3539327) (lf 738671708118220820) (lf 5033385995)) (node (lf 129753781928076) (lf 79173159174160) (lf 129753781928076) (lf 129753781928076)) (node (lf 1761493) (lf 927841584031465526) (lf 1761493) (lf 1761493)) (node (lf 7986896951) (lf 990896932522786854) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 113262784528412) (lf 107763146031140) (lf 3422724115)) (node (lf 101717107957927) (lf 819738699360550936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 131949717749824) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 14966882384) (lf 2105591) (lf 2105591))) (node (node (lf 6789122479188201341064) (lf 13086752826) (lf 134153572876336) (lf 6789122479188201341064)) (node (lf 14430101703) (lf 954863182198259740) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 1004393985495842824) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 1098993770618060882) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 9002677717688710758412) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 783705503086903312) (lf 8560199086184591867974) (lf 10847144912192639614982)) (node (lf 133605361361107) (lf 1080987067146436704) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 1044916484390510612) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1946263557) (lf 107212047859728) (lf 801722102901522452) (lf 1946263557)) (node (lf 1071961176664227982) (lf 7896161305839299887120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 8855401025763917086774) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 13154115632) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46730922074131) (lf 13087604794) (lf 9003001990056021557284) (lf 46730922074131)) (node (lf 66524279136281) (lf 1116976278525181976) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 1117005965608026190) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 909835989198389318) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164980977407000588) (lf 117658683621440) (lf 1098993765584617520) (lf 10478164980977407000588)) (node (lf 1908873) (lf 963883575726948380) (lf 1908873) (lf 1908873)) (node (lf 136904835915945) (lf 122604673957896) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309867) (lf 1099008064269221996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1098955282677366796) (lf 11208417415)) (node (lf 128104447402149) (lf 954855489643642896) (lf 990907372917112912) (lf 128104447402149)) (node (lf 64327672045589) (lf 963865983540740142) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896979) (lf 909832139095752740) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 79173159247888) (lf 8707754996888236507156) (lf 9731956871)) (node (lf 16308920467) (lf 9150666003643397701648) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 8322023482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018089) (lf 107764085678130) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 11275624572) (lf 990883183661285414) (lf 5838921751)) (node (lf 1564735) (lf 8265123213309972791320) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 8855419057754612645974) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 111063492853834) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 1117005970372755534) (lf 909824986633027634) (lf 1269911)) (node (lf 5436432397) (lf 1080987063388209180) (lf 5436432397) (lf 5436432397)) (node (lf 8255266891) (lf 738667311078342668) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 666607517010395144) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 828737103596027912) (lf 1335429)) (node (lf 10805780625) (lf 119859854671962) (lf 1044936275599687736) (lf 10805780625)) (node (lf 131405532684431) (lf 11274813498) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 1004423672578670604) (lf 7584211051) (lf 7584211051))) (node (node (lf 92919001325701) (lf 3375485) (lf 990868890010124300) (lf 92919001325701)) (node (lf 15771984011) (lf 7896026197850478526480) (lf 15771984011) (lf 15771984011)) (node (lf 9003002017000365523092) (lf 954858786836348974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 860285396503117862) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072136) (lf 1116999920173121560) (lf 1044925280483147812) (lf 82209907429036952849072136)) (node (lf 2007205) (lf 1116985076766146584) (lf 2007205) (lf 2007205)) (node (lf 8389369885) (lf 981902372551442496) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824900700) (lf 990893079467360312) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268893333) (lf 100066497396790) (lf 107764488011824) (lf 10268893333)) (node (lf 1728707) (lf 11275304988) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 13154902111) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 127550328922192) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 9002956938666584981512) (lf 1409392645)) (node (lf 1315106069256880132) (lf 6715299469142098378768) (lf 127556503011408) (lf 1315106069256880132)) (node (lf 12396716473473078771728) (lf 1008919577503727694) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 122608701046804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 13087244323) (lf 8707610881700160389140) (lf 11476770955)) (node (lf 61026184060971) (lf 981863889644290064) (lf 61026184060971) (lf 61026184060971)) (node (lf 2040023) (lf 1008906378532094006) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 1062972118746890278) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 123156241842204) (lf 1062957275205697572) (lf 10134659219)) (node (lf 135802102669479) (lf 8855256894083166552088) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 8265096221399022469198) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 120959433957468) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 123156241842234) (lf 1062958370958917680) (lf 3959644179)) (node (lf 14430036103) (lf 100063880069148) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 860285394489851912) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 1044956066809110620) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 8117306059743079727116) (lf 2617319431)) (node (lf 100616656707719) (lf 954842291477118992) (lf 1062958370958999622) (lf 100616656707719)) (node (lf 120410953375891) (lf 131952670638192) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347177) (lf 1099000914557960212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79174300680324) (lf 927848735286345744) (lf 828743700665794580) (lf 79174300680324)) (node (lf 62126769446929) (lf 9150539902853831098384) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733439179) (lf 8855446061760190873654) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 5369225264) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981044251920580612) (lf 113262785265742) (lf 891803990382477350) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 8855364980474223640600) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 9150548947436481200212) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 122608834707526) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 123158389325888) (lf 1062977062656868400) (lf 778273)) (node (lf 5302214667) (lf 963886874261880860) (lf 5302214667) (lf 5302214667)) (node (lf 16712016101) (lf 1004423672310235144) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 630578717843881992) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7453313345080875483148) (lf 1122313)) (node (lf 101716168319113) (lf 1116985076229275664) (lf 1062970465587003472) (lf 101716168319113)) (node (lf 16443416787) (lf 95665833590830) (lf 16443416787) (lf 16443416787)) (node (lf 16846332147) (lf 90166329475108) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 107213659242520) (lf 945837291111841812) (lf 13892706443)) (node (lf 12416606373) (lf 783709901133414424) (lf 12416606373) (lf 12416606373)) (node (lf 53332555816989) (lf 1080980466318344250) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 909832140035276850) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 95668450885678) (lf 8707908129171172032550) (lf 12282159251)) (node (lf 516143) (lf 9150593950447406153752) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 990902981514461258) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 981901280086278228) (lf 1044932977064804402) (lf 1564823)) (node (lf 7315628113) (lf 819750800967778350) (lf 7315628113) (lf 7315628113)) (node (lf 15906726091) (lf 860280996711710732) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 9002677715489687502856) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 945863683014803464) (lf 1335431)) (node (lf 1335331) (lf 1117015865977405536) (lf 8707908139066776682552) (lf 1335331)) (node (lf 1071978770998018190) (lf 131952670539834) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 1062926485121916940) (lf 7449960527) (lf 7449960527))) (node (node (lf 11342585993) (lf 3473789) (lf 8560235083095773691916) (lf 11342585993)) (node (lf 15906201765) (lf 819734305340571664) (lf 15906201765) (lf 15906201765)) (node (lf 14430134471) (lf 8855446057362144362542) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 107764958674982) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 13087604764) (lf 801730898994544676) (lf 720655664502898824)) (node (lf 1499191) (lf 783709902341521432) (lf 1499191) (lf 1499191)) (node (lf 15034196186) (lf 117656066375744) (lf 15034196186) (lf 15034196186)) (node (lf 1056831) (lf 108864805265478) (lf 1056831) (lf 1056831))) (node (node (lf 88520954912905) (lf 963870386754863158) (lf 1062950674377408560) (lf 88520954912905)) (node (lf 1630279) (lf 927837185984806940) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 122610311200831) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 134153237332048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 9003074032256896827400) (lf 10000343173)) (node (lf 11342749829) (lf 7822104113566684741648) (lf 1044950575425060946) (lf 11342749829)) (node (lf 102158438020456222141603906) (lf 1008922876038611028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695729) (lf 1004413777510744084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 107212047613968) (lf 107762072027156) (lf 11476885643)) (node (lf 61026049777679) (lf 79173159223312) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101239449) (lf 8265069186607118663734) (lf 15101239449) (lf 15101239449)) (node (lf 16577880247) (lf 860285396771553322) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 136350381572124) (lf 8560199067492894195748) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 927825091356999704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095471648) (lf 8855401038958056620110) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 127556503011423) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 136352529055802) (lf 1062960569982206000) (lf 14698111115)) (node (lf 15637995717) (lf 116553870213148) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044900) (lf 122608700948488) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1062972122370768988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 8560036924712169029644) (lf 2617434119)) (node (lf 127005875364007) (lf 1080943082922541072) (lf 8707908146763358076998) (lf 127005875364007)) (node (lf 8043744303020015894674) (lf 7822239238048180518958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541484) (lf 90166329212964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 891820488291565588) (lf 3154255887)) (node (lf 1369155863667154960) (lf 9150548910053085855760) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510733373595) (lf 1080963974449463350) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 120959097602096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268876933) (lf 117660831776854) (lf 909834888009039910) (lf 10268876933)) (node (lf 12416524441) (lf 8043735262827291246616) (lf 12416524441) (lf 12416524441)) (node (lf 1925351) (lf 981901275321548884) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 1004423676470984774) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 136350381572160) (lf 107764085555250) (lf 778263)) (node (lf 120410416439435) (lf 1117009263874179100) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 1062924286098661384) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 8117197971152999383048) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188959098322862084) (lf 3195253) (lf 8707691942095406694412) (lf 1188959098322862084)) (node (lf 828755251310133384) (lf 783705504295010320) (lf 1099008059235991632) (lf 828755251310133384)) (node (lf 134704470319301) (lf 1008901980485582894) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 990896932388569124) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 1098959680724140052) (lf 7600842263877932630150)) (node (lf 1466517) (lf 981868287690506264) (lf 1466517) (lf 1466517)) (node (lf 8389369947) (lf 954876376337989696) (lf 8389369947) (lf 8389369947)) (node (lf 8255266875) (lf 1004423675128807474) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 882806693443338282) (lf 14429905047)) (node (lf 11806208975238511067168) (lf 1116976278794076184) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852564517) (lf 1117010363654537302) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1044957722653294666) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 1080980471888609364) (lf 9003074055346641010738) (lf 8191210140627507527822)) (node (lf 1495254456089575498) (lf 963865989043896366) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16846250187) (lf 107761535541260) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 765686708812726280) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p36492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3b7800e8ed71dac00747678ece003a9c6c04d09260e721b5c37306d50db61b9836c89a714a4269449b8a56126a24ec52b0939103e296840e888b0e3c222538b8a4e14f229cc5270a7114ee293853aa6eb0e449ba536d842a4db29a1c26d26854cce1159332a0830e44820533f87224cfa9a3c22d268d4cf61cb933ca60f16cc983531984264c62973c75d25cd4c0e1ca9302a61b1a1498652f1872a4bc297cc39525f14b8e1c592e2a5a7012496952ef8a624bba960c37b25810b2e1bd82ca884314d42105389872a4102273c53109cd0e761c8839c87d30e541f443e3872a0f8a1f0c39507c1106e29a841a883314d420c441f8a6a107a1a0c37906810d161bc8344868f0de41a3445d872e1172133c22b04cd098e115826284d308ac1344465872e119222fc39708bd09861158260895714cc255433f86f20cfa1a1c37906850bce11782f2853308b414c43bb87260eea1f2c39507c90f9e1ca83e688c70e5c23144ef8a6213ba275c53109d513a629884e889db14c427645478a5e151a9b9c39326e54cc61cb9330a5ab0de496a46638456198a24ac04d09294e1e3158660a70b04940358264a70706449c0c8510f3322343cc42cd84c2099c2d782cca6ff0b2407c80f101451eae3d581e2a6fb141c9a4537b8fd220f642b883c8fcf22343f3537980d607fa8b4c2170249458e8b19168a6ef1e4c44153758b160e729b9c0730b660eea9b8c0f901ea00b29b7c563004209929b6c5270eba14f29b5c75d0a12054c9a992ff26cd11861cb8460a2c7458c23690b4a6d314249a45367840e4d960d981caa47b11b491e523f88da48fa9b1c1bf01da07fa9b0c20910b2072c3d3c8070f4d4d2610a9348a6bf06ec380843b09a54d7610b81ae8a83149c2a0535b8c4e18942b8535986f205d419f53578a4e1d5429e86d326ab2144445c88d11154d4e29382090a1214f29a8d351161a0d34585535186a20d3c604495391ee0d444a9534f8b561792230c68508c1304e6098b1688c3051c230534d8a2614145f8534b819a29229a4c5270eba14f49748384a68f0e543008570a68b07940f781aea687010403480a28fa317ac0548553051e21843fc87d0982730bc1a58c12a68307b40fc81aea67f013c1ce533d827a118a99dc0190042028a99cc03f02ca4cde00e80a2a66b14cc29784cca66701a413353318a6214cc22e532f8b6216bc3a342e7844e0b9a996c2d519054cae1cb813d08c14ca61cb8460a64f166c02c85c3010248c6434877f90961dfa8dcd1b92382101c8e55227a44e48c4203923a901308ac2d582628fa720243e942c181be0b02167c37b059d0a3611280a905194c9616586338c6618bc2b85323a10e422c1f89082a6430fe41f7922aa0c34c84800810920c14c8608681111fb14c7e1f99244a63b04c401d846d047640de3c881568f27212c3c95035a06a11bc2359036a06b40d4236903a8e0f157c2b08706a53f16cc94f531b8ea20e0a98cc5270eb210d429f53178f961ed298ac3930a6a14cc1dd531384364bf23edc0b1051d049e44987da8243049c0f48120a6234c442bf857d24994c4689b857b22714c3e91c857b24754c360a3846486570dd4195530b80624212973c37125cd4c261c9806d01fa0eea983c32f253d4c1601692a505e20d0a981c0b907c54c0645387d2a5ff213c3cfc89b0f3d4bf60788124a5f717ec31b42658456099297cc0b907c94a7e115929ea5e748e49799228a5ef17fc1f283e1004a1c0c2b852f5836a1352979c3f52109107629a80fd08394bc605c83e6a5df1c0c22784eaa5db48e41fe9084a5d703c409052e99006215642b8854a5cf08541c352e5808a04dc01652e38b46018c1d552e1846e4b7e03f92dd8f6e1dee44a877aa5b718ac32f52d98306020211cc2210f6a08e296bc70d08de1a5a436c88510d94b56362817f06854b4e2b6855907394b4632b86550e8d4b3e236813102b108ee2bf823aa59b08240f1853d0f52229c42652cb82b21e463dd86e790de1e4236fc6df0dce1d1a964c16d0d564b1e0c986db258b1e6c42b888ea58718a432f52c18c560b3a95fc37502d61ab419686db0fca229c44352b58dc61bbc3a34775872a1dd2331c5ab04e60cd403782668cbb197439886628eeb180406183e48edb15dc3bd877f0eda1dd443f88690d2a04e62a885c2826f04e409b81fe8f834ad43e0441d8c6a107295ec37b05994aee0ba8357035d4ae629a841c9023212c4084809914e21c23b4c7691011001e00380010b3a093295bc809256b224c4314495872212523e5c8930f9520b61f891a88ee31dc441652b38b360ea2958c5c310cb1db443247df8ee21f7a405c76d10151f0e3e188950fb94abe44a87c2892b163c24a839c85930dec16452ad8f8622543e652ab91261f02954c8530f0f21dc3c352a782f205f401652a582f605dc016417182e605c401652a381be0b4408b52a18cbe1604330529f80e6099a94ec1e103b61bf41b6871525371fbc4538896870b0dc41c252998c8e190c90f5297a4060fd49064237844208da94ad29113ba234c16a897aa5234a444c682d111c94a4e16982d714f94a4616982d7118d4a3e035806f03fd4a3616982d715154106024839c9fcf4a347f38031006a41027f3d28d1fce00e47e9528d806600dc01d8fd4a51715bc2b6808f013600b2944c2150705) (ReplayFast.packedGroup 6 0x50e49548114a72303e412e82ce8f5f1ebc08a418d8a4e05b49c88540820706cc1b982052976071c08181070f521e640c654bb8f421e743cc8777020a0632a5cc057049d52de39c84eaa92b18d4a4a54b583ea0d1aa59c4bb188552c6104842f287152be37d8714a95b0b5432753efa7de0742a55c6fd03660daca54d4870395529e285851717e1529606693eaa94705b40f154a18a0e083ca4fd38b27321c4aa4ec7eb0e55526e07080df19154f463a793d0a9334dc41675497872e0e54274549581fa0b3aa49c6b3065552460de81fea91f1cb439884ed291b07c495c4cfb8dfa1bec67d548b8e5e1cc4a3e5489a7d20732a43c7a50fe94fae0d986fd27d60732966c8530e464b32a42d3e90e25520e14992bca9030dcc3f7877706d6059c170834289a706d4269547f83e213b2a3dc25105960b2439e947aa8fb0944167947b83ea0d129cfc0fd273d51e603b82470b6e0a1aa3bc2a525b551d604f8124a7db05b49f65473879e1982a38c04926e951be3029432a8db4e649c5546b83e204920cac20902a606549a954698f3e07329d7c215275d519e0768122a8cb20e442854638766107aa30c38528bf0734a2ec7a51005516e3059440a8b31d8ca095457906a21342a0545582960642a29c28b286d51460b581928f5f1e1c3d7481990862062438c8710c9d06569c08194a89f1d449fc544d8d7a1d1aa25c3d52893188c206467f8cfe1d1aa23c5c3288b21943db5443a3520fcc8d142398ece08e2a20c0df0c3a1e2aa1fc751070950f61029405287150ee3c388530a7550e6287874f0a7d50de0d986fd06d950d63b18546a8671d44a18c385285f1c54a16c8810ff950ae30293e4a853217c41c849ca84f15049c08192a84b01dc1238282a847076c9fc5421836607343cf884f0a751e169808784a83f07d40d7541d8e020f5426a541b81260354090541987064e940c95417a54a0d12a0ac0eb081d504e2f08660a823027c9f1540f8cba50361568120a81718442b8540981aa034c016540789de13b42248522a80b06cc2878209109e1e7c06681cca80710d416b93aea80305d41a153ff824e1ecc17386b10c3221729fec2d101be4fe29fdc04501ad4fe61c293b902294fde0778124a7eb027c98953f390f6193a9f8c60b0e9a145c0da86fb07aa1c543fc84d4a7df1e843cc8190a7db1e7c3d553eb8e2a4fa63d388a2a7cf027c09053e58bc219729f1c0f302494ace95981cca7c30a6415753df85160aba9eec17506894f6e04e9168a7b30ec42b853d780d209929eac7a50fd14f4e1e38124a7a34e6c29f53cf8b5609929e6c16d03254f2e2369232a79307c408f53c7836a140c37d84d4a78b0f1409247f98ff222829d3d3a70c9d4f0e1d7841a8e37054c0e5465386da0a2c95e464d8ca61c6c32653c1a76a4efe40193bd90aa15029ddc75b07094ee63c48802a76f03c495e53b58eba0e129d9d2ff03994ec607893a0a75f1d741c292e90a7d4eb60d981cca757073497f853e90f7201443d53a98436151a9d3c8790a814e963cd8802a747065c0ff487990aa21e29d0c62b25794e7e31a92bc8f47044c0e687870f454e769c5939b8e2a4e66440884ea72f4aa408b5395900621549b6539390ba21329c8c77710994e3e1dd83d080cb019403381fea6c716042f2535f83c621823c5c1150c9e1e2c43d53258c52107a98fc01b01454c762c0934ea63718a432c48858df62212982c6290cc14bde3a792f58a1e4e2a976c7f50e9e143c42a938aa5af03d416452cd90ea193a95fc62b05951fde1b687f710b14ace0638120a5471c4c2bd87148fa308943e8528986f24c12609c52725990b3611582cc92db0dec9924953806a4b8229ec7550a7922be2bd92d6915b0d3c95f48aba5da48d2454c53126c5229e294935e91370fd498f489992a625b2160c377058122569a88c1291270dc498d488d84424c723edc5f10fb5221629492f490ef0e2c959423b807608ea42bc39525ed212e2bc823684670884119438786e20e1a148c22505210a3e112828e90930844951453f8a4e14fa1d2c38b07490eae1c583aa865b0dd4196424f8446093a125c22304950936111824c85870ddc1614235844208d2174c22705d1201e1b8928887070dc41c1438186e20e021bfc37106fd110e1c78442874f0e2c1d343a987160ea21d6c38b075910fe1c7843e888f0e3c2234441871e110226ac52909a91036296840c8f5b201c3d64805900e20123fbc8070fed1fae40387ea8f17201c3c541e390ae078a3d2c8570f49207642b881c8ff3215c424478990ae1e223cdc8570f35003e3fc800e8f7f1fe43df47818ff21e023f1c7f90fc51dce4258772904b212c412478390961e0a417c84b105d21d643b8874903721dc40d4833911a20ca41cc88d1071220644d88989087226c4214815913620523f8c89b0fe12176453885c8eef229c3bb4841914e210241ac8a71069205e45388168fdf229c3f747e5914e1f92437c86f11011fb643787ec9047221441147d9910a1f62410c89510411f5e44a87d68f67224c3d9476791261d9a414c89310511cae457872a914b22a43954861915a1caa42fc8ab0e552176452872a8aa7217c2a9485b90ba154a3d9c85b0aa51ec6430855283c71ec40f147af8f5e078a3d6c7b303c51ea63d681e28eef1ea40f1400f8eee003a3b9c773001d)) (q (ReplayFast.packedGroup 6 0xde41bd83e107c6157c00d82689be71d140fd837906f6107c1d883b304d136b62fb92f082731cec0f981391c4e36b47578e9f009a3aa41fb83f907d63ad46f98ea70b1602e42fb839d07ce12042754e598036035a6d6ce9f1d5204e4713874503f601349c6849326ea155c75a83fb07da37cc75392f9077a107a4f2c58527190a162cd83a482733aa44f281391d723a7c142858b1d6a155c2378eaf08da3aac1fd83ed1be63a9c6c8c4d725e10a164f28e9f1d261ef43bf84672a86396401d90412a5637cc6d683bd1d463aa402c810900fd04e64f284672aba550c72c803b029607dc39d873503d607cc09c82851d5e3a7c2c7952b1d261ef43c98155038a142427e8df3061a4e240d784ed0a8e2dba142c2850b1e3a7a142ce9f1d261ef43bf813913ca119caa18e590076557ca958df32a7e36b209cc30d1d360a141a8955d2a86396474987b50f6e54b409388651d663a5c2bc813893cb5574aa18e5900760a141bc8e930f6a1ef43dd81270f2621bc0ac81571b223a4475c9549061a558c74d834b06a2331c34e89e4aa93557474987b5024e1eec43795431cb200ec3de879302b2055c6c88e911d723a5e142830d06023a6c74b834b05cd3a4614282072aa61a5c34a875106a20e0c74d87ff05ea1f9c74b94e905cd27967488dad13ca3abc243952b1d3d3a46aa18e59007655747484d91aa8639642bc8e9f07923aca4f2d5431cb208846c88eb90476364475c95532a863964aae803b0f7a1eec3c9886f02b222bc4f24d91aaba550c72c803b1b2236b4748ce930f7a1e4c0ab818b1d213a4eaa195171cb13a461868e9a9b2354cc74f49e59b223ad2142d5431cb254b475985792a9200ecaae82370f7a1e4c7488eaf1d263ae414281590a2e2792142d5491d263ae4186828508ce3a7caa0c58f2a553a4e7488eaf2a863964a968eb30af2552401d82370f7621bc3de87932aba554c457846f1d6a36440ac4e919d22550c72c952d1d6615e4aa4803b046e1ed411095551d263ae4aa98e9f00924dd475a83bd2a823a8c1c5859b0f653a4e748952d1d66550c3a28735061a0ab475a865b1d260a0431f8c2caaab121474f4e919d3e55b424295551d3e37ccaa18e592a5a3acc2bc9549007608dc3de955d044255ac9ba8e91008602a46d683bd1d460e2c02c8772aadb37ccaa18e592a5a3acc2bc9549007608dc3de87932aba3abc0e281590a222f2aaaaceb52aaa37caab5c37b0bf24dd40098298aabf163caaf55499c4e0c2caa455698fd21e6c0c85567890a4dd2ab2c1a506c9552618c95432a5a3acc74d87350e823ae437a86d1050230ba142d52d2a8636b40a581f703d63a6c14281af2a9136460e282ad1be5279668a87932a86396401d955d02b2055c10182211b220dbc1bc837b0d3e34c44f28cef197a3214a7481b302d61fa40f180e701c61dcaab1c3011d2e19cc23b8eaaaac319e4351555f89224102aa9c66d2aa63a5aaaec131025e3aac74b955b86f255660a3868505e5555e2fb8612aaab0fec754555386f2199433582f3028e3aaaaa8c0c727bd55062f595411d21553e26b8520aa9b34b41a78cb8aa970c5c37a554983162c32aa3c18b264d550e153823d03ee07ec0f58df3062a389c74983091d36550c6d6811d035e041c0c58a32aa8b19b4097954505ce1f84093879310fa055c1a88694aa8b0d341a5937782ae4ddc34a554387963a7aaa0c37b0bce17a414c80c31d4d54fe04281091d5154f60e281588f23055c3c8884aaa77166ca9cc059075554de01d953582ae1e4411b55338b1e122ca955531846e1a54a97c86f0f7554b61e48e9eaa57010c1ce55298cda1a529bdd37b0939549e1bc837b2a4b01a413054ad8c3a52b2a91c3730dfa2172a90c7e50ff54fe63ad821105ae4fe2a8fc22d04560b2aa8ec4590955546e3af85df0cb519fe341867eaa331bf438a42ef85de052433c831ca90700b49b89482aa2f00ec1195515819a08140e655138ec64ea2a88d2bd059e0a5412a8570a89303aca2453d987ba4f62a87c72f0e7a196aa86c6ab02da1272a85c0350afe54260409507a5ba08daa82c5b707a1527e3a7949eaa0703b4077802c81230244043802caa034ee41c3436b83661bf41b554ff8d860d1aa7ec4f307aa108c93054fb8d6605bc19654f98a1e0732a7bc16d0d56126a3f9c7e70fe553d628b93eaa9e71efc3d854f196fe4fac5a154efa7321c5aa76c50b085e182c37e93d08fd71504a7487eb10b153ae952802d05d60d0a972c0b7045a4b929d9c209036a13dc9d9938aa9b70d3ca6d47f783660824a1c86fd0fed53a61a7816b0d5a0cb2a60c1b30dfa53029abc2090a121a449ab54e782fe12aaa72c4f5160d538e37d93d0a9c3083c0c954df841e4f32a6ec6ab0dad536e0b594cca9b34c8c44d922aa9af05140a081fea9ab05b4a6654d38a1614342798beca9a3142c2868b06a99f142c286850517c153363aa9427841e509a5f8cd471b0a36246c093f117e1532ea658aeb08462b2aa65c431084e351aa31c0fb0c52518aa64cabd0856341aa63c4251a8d52fea5f8d84a98b18d407e841ea92705bca4954c38fe21ff29dac215276953063f7836ca97f108c6a554bda97a2bac2178aeea97b10c42198d84a59b145c305874d041210bca1c92cd27a1516e102874d019a516a438c85d10e152ee06682050862) (q (ReplayFast.packedGroup 6 0x13542bf8eb49d8f19ec3514ec5802a008c06b484580ae542226ac2ff1bfa38cc26a82a11d8113560078ecd0076556c79882370f7621bc3de87930f6a20a43e5813104461d140fd82b30fb63c8c75a846d0cd6223496786950d2e110c22281b50d5605b426786fb0a0613544228839260612741cf841e9d870d341a88b1a9d7f0acc16d4eb98da21a5275ac3011e913ace7608eaf85663b32755c59b00b2170403f842d07513aa62cd863d0b813a9e2cd8e9e9d4701fc91885c09d3f191c2e04e9b90c6170258fcdbb006237f23e9c59b0b811e2e16a82d7163d04e633c9328801f04e4007878b0fa63a6c18c8f488fa71f4c1bc837b0b5609a4029880904ea09bc7328dbb1c6600d40c580810ef61edc1194e9b86f20dec2d582690036014c008880904ea09bc7328dbb1d9a15fc01a82370f7a1dfc03f8101020e035c6fe4e978202035a724c0a901563b046db8f228fa70de41bd880904e63c223c5c00f02721f4c3c583091e111e2e79e8e971c923c746dd80590f163a6c76688690efe0a9c6fe8db1806237b23c5cf3d1d2e36ec7248f1d00b2166c74f837906f60984131878b0036157c7768299044e3b047518ea70b864c9c4318033006238cc6fe831b05563d243368db09d4f0d240fb81eb06f21b449a88f49063606ba751c3490e6a0de43a0818303162254719831b0de93a6e7248f1d0b3609ac7848e9f0b861b4474d4e9f9e7a15dc74dc3171e913a5e13695268fa7003c3e98de79e7a15e473247d3801e1f4c79e4dc18e8a1cd433047d38272003c7328dc11bce1f4a749c81b10753a2e008801d02c9379e11a87b710ca04e4724800f1e3a166c2e187bd0efe04e47248f1d0da23c246f38dbb006a016403f8ecd020e3a1e1568dfc8fa704e40078e651b82003c7a48589027239240078f1d0b360884302837906f608d43da87bd0f6e1f2c3b4877f10ca170c2e086390ea6184c2af85f70bf209a47918ec100a601a43ed83a91b76187420380350fa601fa73fc5550ac21a8a73ac5890d46159c3094e418aaa3902737d2c503211f4e16a94ad0fa60b02730c2d705aa31ea720c55f0c2538f62fb92f89c4f16243514e1989ae1172705c0590101381e01d818b2a1137b6083807e9bcf09c4a934dc19b82392478e8f3d1cca3d0c2cd8ded1b7600d46f382369bdb392478e859b2a4e09c47668f090c7e37763688235288a16fa3c5c37906f60984131801d0f1537066e08ddc9bcf1edc43285c10c7e3b326f0c059031602026eecf4906023bb26e0cf3d06f20dec6ee8e651b823d246dd8f432a4e09c40348ecd1e1209a431f85550ac208d43da87b7024e21942df86c90d46119c23b848f1e6238cc339813500761e441a782e69b97372c11b4dc19c920de41bd85950b3609a40348dc09bbb01dc72483d09bb300d43da884a9b6f0dec6d4c60101860a621d5c63f0b81003e09c8e4906f20dec00785550ae6155c2ac85910b0a163c2c5826900a6006c00e806905320bcc6d483991b6e3da47e58f071d163f3c763838b0b36089c01a85eb046e1ed43b487b3075619cc24c93291f5d36de1bc82f306f60a646db8ef31cc23c0475f8f030716166c11080350bd608dc3da87690f660eac3358dec9b6f1d140fd8db71bb23f1420f8f9507ca0fb47bd4dd9871619b4113837b0532166c6ec87690f6636c443b8ec5080a17a41f28ec29bb31ed443185c11baa3a1c31e8e749bab00d44254db18b360e2c6d84db78e8a07ec7a98f63083e0f941f68f4e9b631da43d988770be217ac20283e51f0136a66f08ddd1b8237646d48db11b6e17ac1c5859b044219b43d987b50469372ea2285c09b4700441ce4985802a0e723c5c56105e5003e09c8dd51b46379c1e5800e8e771dc4407440b8af2511c42543d78afe08da007ce491ea6372c02c838b03f61d1420f8e0b08ce0dec1e48475091a1214245873b1f2a3e247208f8f1f3e4c0c2cd81310cd600cc2bb8f6f09a20fc4222883110561e044058865010201fc43b85c10b86062407083d708161d4c007878b05aa26126f3c1391baa379c6d14e018a5a03ac0f14dfb90161daa6fbca37069a28ea6f3ce490e8a07ec242873b083e3e3c71383f31edd1e4609787909b473754724874503f60de41bd933f073a00440098015005e0134021804904c209a42af85610b2a174414c8da3083e0f926e3c82f0f79368e1bc82f31b46371c1c680ab1c82372c7a98e7500b20de417982211bce1da43b383ab026204bc6f6c49926523be26f3c7b52a2d3756724874503f60de41bd841f1baa4cfc1ce801100260054017804d0086012413082690abe15842e8829907ca0bcc6d183ef1b8f38f47a78ec31b8e39bc77b838b044a02a402c812f1be6545a6d1ce191bce38046fd8e071b4637b46fb838b044e04bc02c80b1109637ce3b987bc9bab37cc6ea8e270e771cec0f98475090a13aa6eac48d1be61cd40f584850a8e37541f583c90796371c7bd874503f61cd40f58661024a3b4c088864715932ba42118ac89c930de41bd8e138b6601cc1344dd59eee39241f683ef1f76384c1558e7f07923754098812f1f4a556c77d4dd588ce0de47da8e932a4e375426084c31d220d9478a4e9383f607aca3a8df31d260f2c6ea4e939f6a07cc39d84ed0e6a07ac2a387450cc23b7c088864715922ba4a7e8ae29d2300ec0c587909c4f) (ReplayFast.packedGroup 6 0x1e4c3da81271cda3a7471485510a4a366477a812f05d20b9c1918e9f1c8e3a440c5846702aa4cd40d986c90b8e0d4c0428e070eb6081c06e82d71eee0e1274fc3cb1f913a760fc873f0686166c2ce859526820f1475280a1266539b60fc873f068616742cd85490b2a16dc0a595891c62120c0c181a31c8e00d411b87bd0efe395c752808100a60a241334e57a62a014c0404e478a6614d46e293731b5d120e2db814b2b1238c42418e469ca7166c2a482370f6e21942e3863d1f920ef47ab4e478b6e1ccc29785330e7e1bd4266848d1f91391629985351e1e4dcc74e4e3f86160a926fac5330a6a37d271bc271266538c629985351cd938be18382a49c4b1e044094483854a387424186c90af212547e48deb8b8621ac3df8234890737ac1528e1d092a15e42418fc91e6a3a847128f0b060e3bc4339813506420b9c3ee87df255e1eec1278001046d38960d28e249bd714d429993731bd60a92712c48f266937ae24a848f266a068c1e84483890652e2152ce3b1bd6391c72982a51c6e36b62459470854b395c71885311c7637ac7238e531b5a38fc1c68e1d1c9a38942bc82211c523914152885b10ca38bc715c5791d3d0a962988e3b1bd6391c7298dad1c7e17c41528e2a9c8f38ec6f585310a6a391c1f68e449c8f4c0c71f4e318a6614c4335866d1c8e51d47184e4d9f323932ac5c4890a395626726852f0a6214742448e4d862a562471d85310a6a37ac7298e4d26060fc471f55899c760c541558dea9e8f11dca724e3b9c76518471d95891e8e56342428e369e8f3d1cac4958aab1b557471b4ae38c7a0424571558b87fa3932ac4cf471c7656241fd8f2e9e8f38ec7298f472b131234aae47c585661f1275bc5330a6a16742cd8eb6ab0f015c4a955858072212aabfc591267d2b8e299853115c538eeabf94471c7555fe71d84892afd3d9e2ce805704992b8e56a8ae308762b7275bcf6726e63ada736c59d0b36396e72d93731cd94e5610a875d272a0e1aac1c52f0a62124428d557f9c7655ec71b5575890a147271dd57f2ae938a629985350b3a166c71493731c752b162038109158955feabf83f307f23dca7e4c5330a6a16742cd8f6d9d424dcc790476f871a3f2409a876e9d7714cc29a8ebb26e63db2abfd57f091a3ceaabfcf792afe3cecac0c04d26e955fe1fa8fbeaafb14cc29a859d0b363ac675893731ebd21e643c864eaaeb39341f98e3e9f9313447a94fb98a6214d49814f998a5e55d27bfc0630b460ea27a0cf77070538767a08f991efe38741f783fb1f913dfe298853526063dfc1f58fb92af71214a23476f8ee21dba562c5330a6214d4561843b158955e61078755271655de9aa86daaaeb14c428f4fc99f923dfaab9c479297155c602b8766aadf15644c2556d8b164e32ab5cd151ad20b4c64b4fc9a8c23f22ab1c48b2abb14c429a83e307c2004c2ab839c81d310bc5ab40e581ca03a43b3555591161b6aaa9c5330a6251d2aa4c343068a0bb45b9c2590ae12bfe57f954916de143c5b9554989ee140c5bc46518ca214faaa1c7430e661982328c8790ca154fe43d864aaa5b541c04254e785660932a5cc5330a6252e2a72c679266152e609e845ea8eb0e5c9864df59c0a4dcc6fa54618a6214d4a27c5f707c1511e29785310a35510e3a78716a847145c21980cd040a1d3416b942328c150c63a886fb28614ffea2190628ce319c437e82e8a793142c36b935527154d46115822905014cf629385070d2214f49aa86d695ff2bfca728b009f9f0d6c1a24fcb83ca4f227e2c06304993cde2d58f369f7720bc3f04fb58e7610fa6e5c6471b953ebe1e482889f4b17dc1f24133844208ea053c38f0266029c3b34f9f835606740ff46078c0e17027c7c22110621efc11d4f698b3601641d44f37865e099a798c59d29713ace2cd85c29d5f1b14a734e33807200d47ed47c5849a0b743ec87c492f3135c99e47c38eae0da61c18f070dad0ca642e88870db50ae675784671cca13540078eed1bfa38cc3e18321064e0ca47848eb3055a3d0c79b803b09aa3bb40978dfd05423b0411b87bd0f2605640ab82030f721f643dd886f0f6a049c2f58d97001e088c1b7837b0cda0ba434b88af06ce0da43858f69039a3b3415c89790f3a4ffc16d4eb38afe3cda3e1c03b025e003c75987c29d5f399426a800f1dda37f471982a1007604bc7608f311d5e1f0a7c4c57f0cda08dc7c0c2e71de7049c3da47c39de61ed411b854d0a920b9c3e1824a9de74aac0938ef29e6339947c08dfd09aa3bb400783211e123e247988f37861a3d22798c00f05423b04111846d08de3cc479b82ad04763d0c3da85eb0f964aac3ed828f1e4600246c884d7049a159c22e85a3093e3c727c4c00f1bfa3ace1508eb29f0337f47c484d51dda003c6fe8f8106423c241508ec1025e088c1bd8c6d18f60c341728f49055a08ec7a18ba1192e1ed4103870d024e3da27c4c2a11d823abc0074f8185423b04007837906f63abc62f4f778eee1fea7b7c20728c13da617382e906420d9c7b1c1cd28ba224a7a9c1350ce611127a7ce0110c13c563ab86d7070e3c1e40288908573003c1b782b905764d7a781c805070d3c063ab83869df7155c2b386a29df3037c1688ef78422513a585c18b16153bce125855105cd3b7e29084bb0a3d3ad6955824c89ab135417e8e6489ab)))) (q (q (ReplayFast.packedGroup 6 0xf9a562c5312921261610d8122910705c40d74653836207c4329485f840e4eb23b6c34d06962dda39fc75529b9120eab7845e88cb19b417343e98eaa083ca2b94f687b700ec965823686a72d1c16b8a3e8623537441a88868477088411d93170fb50556233815529ca0c442418f3483f310bc2128c3682ab07e401d82310622119c0a5815501ba14cc29885351d423d342368f35072e4c3422f93311de204a401185610cca159c1f48f2706a636fc18e8e37063e3e221a9c57904420e2c02c82370f6a1da43b387b307b63da20fcc3110b6e1db442f8e6903f2119c29785330a623a8479a826b08be4cc400e856106a507e6233814b03f214cc39f85311d423cd41cb930d266211941a185611b5d217e3b6831108ce539479a476d8622119c241c46b288e3cea188c31108ce1564998858f288e220a188c4672a56119c0aa85330a62120c18890410eda261422f476d8eda374c23695831bc91db60a58fe708ce55740fe81ed0eda37c47398e7d023e2b1473c476d8af21db4a838e0a90231edc11b476d8af2119c06e8183046e1edc432885f0b850c46233881111061db42358e7d1ba63e3401a805915c602040c1818b06223c4a571c7790ed23da4203955d1ee91db644180dd1d06375c7c98579006a1db43bc87810ed221ac7b484250b811db66eb80590eda3814040488391063f0c2368fa8910711bc2358fb29023119c29985310a6a539422f93310046159c1f4888308de3a3c6f28f8710223e8a441ce831bae3e4c7bc8811880e1fb66ea8f690f2320443de476d9e32375c338c0331bc1120e233933e88cb1ccc29785330e7e4d0437a84cc82ab120c33881551cae013c2b9839d02aa15dc3f68eba82ab366472384830ce239340aa818b1b8905563c88e5708ea1db41c88ae31d76372c23384830ce239342328d991c8e00cc0ab878d0f26049c414888308861a543688e4505ee0554173816f1c5d2b8e72b848b0f23120c338957f1cad19c629985351cb5120e6cc8e470e661cfc2db82310af219c43b687911d76120c5718e531c7e391437a82890da2310a571c66b006a119423682372a6a1eec0c1886f0d2a217e36493348907366472380350af208dc338876d0f223aec335885f1b32391c01a85790906037429285b70f6a1ef43dd87b710521e4c43788650b82170c72b863b0d9612346c782a48f2316dc3c88ae290bf14cc29a8ed126e63a523c8c6710eda1e442358e57077a38c23c8c4650ce21db46cc8e47006a15e4748885f02aa1e4411b81850f6a049c4148e2e90bf366472384651d220bec72247ed8916395a338c6711e8e3aea338c5330a620e5c98681551b32391c01a80dd1cda19c4233845f266200742b093150fd919c66cc8e471baa1eec437803508ca3e243db88650f6a049c33685790906037429985250a6a1a5434b87911c521b3c36594e90ce24dcc3f38ed110be18ec2e04e6d8b6e55cc1524e578a6614d47b64e538a6614d471493731e4216dc152846729721db429a85331c524dcc24a8ebb08d23d7cabd8f209c633c84ac18f5e9c5f19cc173844329f61acc9bd4465826204bc232876d0d0a0552714cea5077a3a82702c183062137d601d859888cb14cc2988129026211943b64d99878a36626e5c5330a6219ac336876d261a05526e2c3091c8936661e58f2095c70c6415247ed9eae3b442ccc5791b950556299853502a90c46297853309161bb426640dd8b36167429785330b6e03747e483cb1c8e0c4471d8e4d054a37d471881a5091a51c401a84cd1d6e1b2472943118b3616741888ebb0b2a3f241de8ea501ba120c2cc85970a92154429985250a6200cc3f68e31046e1ed43de87bb0f72049c414879310de1f645718d8f0eda11d422f801d04d20ac47688f570c8e044416e4d8f826211b42218157088a1a5434b816d0d9e1beca14435384ce0d5c1ac84cc86233f242cd859d01ba152424586ed29ca550499a876d1c8e060c098803306a6055c37387bb046e0c4471843538b363f242ce848b01ba1bb41de8f57266a060caa094e506a61db2571c31f065e3bd409782e68fdb0c2406e44838a6614d46cc93731b1d0c16a97823682ab3bd49b98e9881bb16742cd8e4501ba554c74f8e4702aa120c019818b0eda04c45718fc9077a3d5c1a98e91060a38c21a9c3bd0b3a166c72380330a9211ac1a9957d1c62557c11b8e050f7a04243bf80848edb14cc29a8ead26e63d6a241c15501ba16dc71741558b3a166c7228e9f1c8e16dc75d86d102aa38ec72682a51bea38c42418161006a394c75b94711f9105562ce859b1c8a3aec36887330e7e16dc37a8e9f1c8e14bc299814b0066062c9a084cd08ce2b8c005876d010103762ce859b0b2a07e439f83431cda38a40aa8ea501ba00ec0198e311b5e371206ec59d0b36055475281f90e7e0d0c2ca80dd1c621fb46d7c26d26651fb67368e290b36167472281551dea04bc72387ed15c7062c2cd859d0a92154423381571f921e4c24588831d723aea3f6ce6d01ba38c474e87330e7e16dcaa5933486a7166ca728f5b0b3a391c3a181fd0e6607b42db846b1f9255f4027955f26ea3d5c702811f1d6e19645714155877a3f2206ece6d1c5216742cd8e450a9216542998535046e1ef43bf80dd26e60f146d7818b1cad03762ce859b1c8a152411b87b710ca1eec3f687bd0efe) (ReplayFast.packedGroup 6 0x58d6286938aac67143499a56318a164cd2b17c343068205ec132562d83ea0492a3cc1f502454d5610795d526aa51e2b15c2e12c0958a66ea87912a75589e21594050a8151e63aa9478ac4b10aca1e56238d56548ab10c5690c6d4e069c0938a8df3054caed432b841e149c356816b06ea1d4c287938b10a221343cc87e72a4621740c8832b29d21be40a6803305d2015c03f877f0fc1587e115822f068155beab78190ac3b548cb0dc6fd112e1c4ab0cc5a50bc9585e04f8288ac2b00d496f8dd49b1f18c46c7561386021bd2b08c74b0d221b5ab07c7450e8604dc0b2560d8a261d4c348860b0e2e50b41c1560786aa581ab05c88b02de1a24a6e560984a601d2b03c2512bfd581639c873d08961a6c34354fba9f6221a9bdd37b1121580e0228164ac03567c42788810eb2182c2858fb30da21c5aaffc2ed068157f6398873d06c21a6437a55fb845e0e5c3428570a8f35684a6d94791f9d1b76176834282df1acc0b787390e7a20e43f386dca7070bb4a005353841e054c9c19352abf3142499a5493845a08ac7e446dd8936524c21c82e10d0d1b6636e87190db157de35586daabd757ac64255f18e9e57c2afac6fd25131a44389424186be090494455f38412294aaf8c50b0a7157be04e812090333ab440c8eb6abdb13bc0f784aaa7d34fa40e555eb99061a4463d55e982da5062a36d46d2a31366609280ef1b31579e03b942687b704c41ed55e5910256429c2d3d72709578e285820f2885578625d8a82ab231d2c34895909cdb03347364f0b841e3c6434887211e15577e2118ab0839f054c0e755dd94ba108c52a55db9cde1b5aaecc4271915575e2188427191157563aa8540a87750ec08955d382fe0d1aae8c4ed2b9f13bc2398522a88751b4a21558f813a563aae6c50d019a425aae5c16f09355096a1294daab9301dc14155c7a6c214fa606c16b02da3032ae2c2510501570e97f938aab831d5462a55bf80b254ecadece2500fd1e5e3a587970f36220444787110e421b5aaddc2f3063956e684c86d1213956de0b5875329b65384323879b111e3f3aadac74f0a0e4e2aad9c351069633729dcc351277156c61078fb2ab5f0d347e755ad86aa0a02ad5c16b06551dae03f877b0ed556a627684e7037a4ca2ad3c3d12b4b12cc9b953318eba4cc2ad1c7552b43083c3f5559f8eb21502acec7590a714eae28693aa90e71d4c439559ba6e60f42accc42f267d565e2cd840aab07560c3e9559580b248c43e955938d5a0d3c36d4fb38eb23ecc2a055918a221c5aac7c0f322d154b601a952cab1b050c0ff5297a52e41d2441c55d0ab6220aac4c0351baa016496f52c583264b1436b558390c655f69558fc4aaf705fc1a24eb59d6a1ed2954d2a902253f162d18fc490231f5c4085573840e224a998d3310a7d52be42187fc83a706d4a4494ae83a31cc42a341cf839e074c0e8556f83b2072aaaed37326120b22aaacd671a220d34662554b813a2252a7dc7e529f555063ab9418aa6b4a6490c863f242d548661c8423189d5476037826698232c54616834b182150661069418aa23083c7894f879f0e44daa83c50f266953e669384231a0950fe03982649ecf01bca1f47c18b3a3d9c3e085c0a83b1d5c106941ca9df08349fe54e59a224cd46b054e3969a4cd45ba54b982da05ac66754b1841e52863568f189a43344469084fb1a5d527693e863f24fd52463bc807ea90718fc91c50fda1fa191c3219104a1fb43f431f90faa8eb1cc439e869d0de9516e1e2841aa8af1ab40b5935e80cf01a403383469ff741540838ffaa8971d541078540a88f05aca135441aa46221a956d2ad049950fe19a8266a8730fd4206541da9d254841c1515180663fe27b6cf6d283a4542a14c88711221f94402832d03aa0e0aa0ec64322893db631f8f6ca8071d2ca0292f4a7fb0e0c9f7d5550ffd4ee61069316a6f720141c15375a70615029a0c59d0b814cfe10a9316a67b07d408e5335a6da4cc69748806a62f1d749df8806a46348c403f53158e024e4a986c20327dd4b2eabb8540a5130284144510184a23a7a7e7c6ad0db50ca6356832890e7192c36d888b10e53f2607882c89f67214c43a864a9f0f0fec8294f7581561dba7b6c647228d3d6e37e949c9eaf04bc2324df1806a37c23b7c2270edd3d36a8f94829e8f18cca88418d841e063279ac2d528813c862b692889d7315dc75c4f198e964cf21d5c57507553c4e27a94e29e1f0824a7c4f0b8e9e528277ac43328b53bc610893fc9c6316947184dd38412374a768c039046d3aee01d82369d5315d47544e0186ee380275bc0eb28953ab60dd941c9d4b084ca01453d8a4e14f2750c755115938be0bd8e2e9d3f05d47e74e9d8d7a547274cc207287d3a5610494388fb708943ed48078eba201a748c0f326493a3e0f281f1024539f62cd859d22d539b621380e10422224c9dc81129cd302a42f5828e9cb7135c1f34e578b4a169c3a3432b8d5a0caa729c27f0b0e0a1a723c0b701664af2722c7590c1653bca584e3f8e7a1ce4343935a9c6317cc2c0857080db01b40ff4e2f84ae0d12714c12f07b538162ce824c9be3541c03e4de58a6a03cc0ff4de1841a06426e9c4f72715372e1038211041a28c26e2c215041a2dda6dfc5270a5635da6d7c43b09fa44026ccc6610506189c1344d8f8c5a15c2571c0c109be)) (q (ReplayFast.packedGroup 6 0x4fba49fd3fd0ea62e6449f93bd115a190c65a8b5129a22cf49f58afa97330b4c5a486ad2d5e318cb398b98a7fb5a3cb4d87592d8e4fbe69896d919d93b0e1ca96211b0b03cc20d4cd5869e32dc6c2842f2b61267e1698ec2927f32dc6c2842f2431075609082a703a91faeb648d2c83ab09fc1aa81d48c831d543ab8d268c6f2dec3208bf489a710945e841d582421cc43a287430e72395c9f2893f0c6e15acb1083c32c5a2674a0485fd25f609fc1a480c728d60f242db8d9902020c3418582f5029210e44cf84d30976151c25984f103aa1facb568ccf29de31866978bc71972598c6884b498eae4ff23f5d6ab2d3619066b394b92ccd075632081d50c9231843a987eb2c664fbc3568fcf111e222441e8881093659e41018b488fd7192498682030c162d42324c2d3041a081c57b46418c8258cc32487eb18c24fbc7e7888f11121e944408cd52cf32efcac88bcaa7df109465746418c821fac6308d851f9e223c3d2930d19ab073466a81b316794c363058bca9b0b182c65e4cd58d5a3f3c0b5888f261a20f40a9849b1a153186b55969b1a2659e468e47eb85a60e0c3ff880311161e94630969b10be31d2269c7390db2134ca7187eb041a5ae2269c4d32d8632d4b5f820d29f258ca4cfc1210e621d143a187391cae18dc2b59621078658b44ce94090bfa4bec063946b079216dc08082010436134c36c87eb933e1facb1994f9297e1d5c1c187ff111656bc5d98cd7276633523f5d4e30fd653e4a5f83f7266a335c6c38d612cc62fba3f5d4e31b0a1faca5882b32305267ea71844d2972267ca7c94bf0eae0e0c66793ee933f538c9878d850fd65a9c89795872a811b6627684510a45134e21c96d7095e115c269899f2c661d4ca7c82d307061ffc44595af0db2317c3488c68adaf10e4266845109a6267c3a9963329f20b4c1c187ff11163186ad786db0d563182b19d6d72061267e30a968f2d565a6cad8963329f1134e32186412d7e4cfc2698bc92766348a4cec0ef00e924fe13f81212c5a0f0c2ed87310e8a1d0c39c8e570b6e4f946cc873d0c5a03cca08841b00ea080410d839525e224fc1788346927f0d2406387390e7a0c3417a893f0ae2502422d8686927f24fca7189d914322894b39893a927f24fc3a996db133a12bc4cf56db935a275449489e32db306ccae1493fad1e277cb63893eadaf4c3c8a3958722e55b562cd83aaada701644a956d1aa9a5aacad9cb37069a2d32aa6d5b32a995b3e2be8e06a9df1d5ca7752df806a4b7c11956cd80de5a12b65c4670a45333e35586ad199d5b26b47969b2a0e362ab63c2d32a0e32a2b61c2152d851fae6c294e32d8a083c3f556c59a4e507466b47eba67e1d543f58cb8a9c732d4a6894e2ad8708241078afaad8338bca7553bd8ea61ab47e78873111e4ef4b5fd6bf05a6182c65156bf8c1634aab11c52b2c455af62fe8298ad2b5a545e256bb802608fc9f056b99a4e083c5a6533d83ce4cf2b5bc0ef02f601d2b55d6ab16f55a662aa9698ad6b08f4141828906aa5a12b59cce1195a32ec3a896b18c1653d2b57cb2f05a62c6aab5c5130a2e55aab56cb4d16c22df459b964916055a6eb4d8bc8ad572d3c1698b28996b2dd4b558b4a89a71d54aea8851109a222c4208fcf0db632d465e8bad0e42142c26956ab85a62c92b54ce2f1e415a9e16f87d70f6e48ec897813321c5267e3ab83830ffe222c7e786db0d56267a4cec75707061ffc4458fcf0db2267434889a885e308bc2b882f1281158b60f3962cad4b2d2c1018bc4ad472e74a0a8bbcad4308b411482aeaa5b15f4a964ccd8d563332a7cd4f9085e10946814d998e7a048406a80d31b32563cb1087310e8a1d0c39c969f1cae18dc2b58217024a03bcb50835b29d55a860908217024a03bcb42835f054e09fab4fc35f2d3b08f4144569b97520b4c5fa5695ad2a2fbab4cc5570c6d5a5e3a88d88ad2b0b4c5d256938d5a33326ccd69327ca085c3a287390e861cc439e92d105120d6c6cc569382420aac9f256498d5a5922b10c5632c415a363a287390e861cc4b4656858e8a1ce43a187312d0936166c2933f1a595a462fd83e4ad1f361469482d319415a36144828306b65a12b45c7450e865a2605a80b303fd5a1e218842314d95a169978268aca705c4b29802cad07130c1ce5681835207faa50ca7f190a3174a508c7aacff17ec97c567d93ae108c4e3567b80460592b3cc16d2ccd59de24384731c7d51ae0f2946aaceb0d3cb31567386a258caa3cc1e728f159c61a8963aac87590c3ca566fa536546298ac527262a374ab36c4f7036a304aae1c50f2b863c3aa50c213294152c664f8ca7192652c4632566b885e5802b34c83d1005599e0a985132619599625d8ad49cdf39bc36d55e5ac22579444456638e96080c0a996398d2258e2b30c34f06a232e2b2fc16d2a8159762db8fceacb70cacadb5355869e4d52b2cc905069e2662abbd5d50d5655dab2bc2ed2c5d595639c873d05da0d04343826f08f20c72b29c15b035d5946115822904fd593e1ab9382ac9b1154343564b842610ac2a05649840e224c7839610ac8f1d2cb22c6912c39590e0da8776ac831d2c34885112c3958fe1e78120aadf080cab78382ac7b079c2a34f7782d606cc7bb563b82a6083428a88932adf1ffc40187990f4a55bab1cc16b0d5a576ab1bc3550db9) (q (ReplayFast.packedGroup 6 0x7542d28d2106921e2c3aa96bf047a05aca128e59111e5ad455d80772b6d223e1078e59111e5ad4169807714be53842869380aaef2aecb538a88a84b1d54a1295a0a7df4fbc0164d219a4216949d954fb85120a040468268a99316940508e59054e5a329d9c0a12d3d4de6b5988e8a6af1d143a196cd26f209a297dcbc905a22ea2690c1d51a422ca45244d219a42075494692cb0e9e18a4a4d820f0a6e16940638e59294e5ad403b92a929920b44aec52a9a55214fa965cca905a234c2690c20f03aa4a343148537018e2bcc55694cb0a1650845304d1b898e349a630c7552aed2a9e1698a4e94f70f3c13f479b8e7a587c39883432cee58f20a3c14708c51926b5c8cb88b4b1e6c263823d0c921e6c050827f045607542f0928d252a130c2ed85a50b6e031c39c86150e7a349c3aa8a7b270605d4a008d8f25f6148c17f9345035e13b41e48201154e318496594f92d1e33ac690942098c310c46304aa79a4e1d5430a96c9154e2aec55f95df2c012a9e4438aa7149e0b4c52f4aa7a766570c0d98aa694f739641344873a51a1d5453d82131a3621ccb4786ab2d36143c9c5885111161b4caf5869105aa344253dc7552c421aac53d8abf15664d5c5294a7b94f60d34a7d95aea61b052c18e4c6185ae0b446538ba7261a31ca439c2d705a20844b2d8c648f37192406381d50e7a31842f0928d0f161e6c439820b2caa5a6c3a5968f2592320467580df0dfa06cc28b81cd0f3a1fbca40836b0a560b8496a8d1aad1f2f1cb32c2d517394b2616a92c929ea31aab2ac20b05ae0b441a88ca7174e31ccb06c51710be5786a2e8cd490e71e2c94680c72ad621cc55d8abf1537294c55082032d6121ce3c58887251a0d44106887305a6297cb38966490e72a24527960d2bc11e6e0ea85e10f164a3463085b715365a3cb2a969b0e9616dc3cd82d5197221cc5e3479b8f363202b4dcd2f05aa3212b47c2d705a20d4463286ad29dd2a6e2f0878b2d8e2a6cb35c4bb2d5d2a6e2f0878b0b6e0834b63968f05a659ac54d565b8d5a0d345a455d782ce05ac36e8a9ca94306cc55653178a2e5452964c2d52d35318632485b7018e075430a85e1251a1e2c693820f0eaa3184a5092c906a210c49658d2f19d62f1c986c50f28414b2e96582d5261a3214b6c8c6aa5931cf42f092952c3e1e2c693820f0bb616dc9648d1b02fe1b746c784af0a46575ca7c93172429575e16895d72771528663081d50bc21e2c94694a106a259561a796b92a9952862f085b70c2a5282630c1d50bc21e2c693820f251a19242db86152cb659541a88abb18c2182c55f56558e7a587c0ea85e1252a176c1e496551b1e5b266939205111e5a9ca7c56558e7a1b740bf84cd0d365952b2dc5e11a4e1e2cb6385b70c2a596ab5fca9114f729ec54d4b1b85a22c6a6fbd6bf1bee5b1e1a8834f15215afe55e8a4906962a72b5cc2d518b919262f08648ad6727841688990ad5f2a4455f8ab32cc6294ab56c1e50a8d51064ef82d1131d3ece55e95b1266a2baa630c42f1f6519260ea835f06aa4a343c583490b6e1854a5084b30976192468d86ab29de318416a8c5d173a3214b318c7a8c931e2c1a485b70c2a1924b10852b0d5653bc55d9441154155ae3ab8753157552c647182d311a152863c58d272cb64b2468d84af29420b5c16894b0a94355aca50565b8f161924b538abb14a62a44b2d8abead570b446324a7b85a629eab53c88705a6541c52f48ad83560872447c42f1511221e54682d315e121ce2db8fcf115a221c15987ef1a5e50dc675479b8416185416b875318ba1ab40b58fcf111e1e6c0c9811110e65a6e3058c84ad1f060c324ca7f151229ec324966b8d5a2d22a20c2d30ea62afca20968eac67346cb10d6211509349e6939632a59710d47d94d1bacd60b541688d1aa5931d5410792c90d5604449654d279a4e0b5cb4d566b98fa0b5c64d5633ac662ba2b10cab505a62b72592cb4b05a22c92996cca105a234a2594cb4f05a22ca2693cd2705a2327a946d621251a34b41688ca4a51b4a349965621ac422bba3c5d66b0f1628ec1698a34ad370b5463f568f8db63f3c3558a96acd72d3452382d1164d58ce54382d3157158869468abcabdb005c01280d6aad70b546305317aad65a542829317177d39660088e58ab632bac579850f14c1075604f81d4ab5b1ce439e95eca9c703ac16145d58baa184432e4af995f60d3457c4b2d967a0d3459648ffacb20d3447f54c18e9634aa4d3c9e10696269aa5cc23d2b5951b6287946ca7fb162430953ef8e8a1d0c09f958ca7bf086c0798122a77b53043fd4f5b8eb60e0a761c0bf2d793a869ef82c29b3352043fd4a25944a277c169898e99ab1d5c1c14cb587263b0a0ead40d03a92e6609e8164933f0a9c14445ad8b5a0eea36cc6d909dd1fae30593d083ab07549f28d990c2a08f4b5a82830512014c0778257048e0d244cf81250436538c3f596c50c82149c5cc8375283a53a43568d2f1eb633aa5ccccb919be2ecca838cd6933f04047b6830b21fa00eca8b87bd0efe01fc49fc93f0c8e18fc818493fa05e190c81e41d5a7ca0f0c76181d504e6091c115812101a6031ca0d85b71b32185439e96c12d0a03bc0928201043624fcb6894e30fd65b147508cb92ce62eca49fc93f1732267c66a8cb52cd62d425ccd68f2d565a6c3ac96b30696) (ReplayFast.packedGroup 6 0x2bdc58e962716410636b6186a10eaa149c08982b502d208f431486270c4a185454d818d1552037c55b8349069e304c63494b908620a2412380771c5e57545dc884d2a464c0440b86ab05865a8c5e0828b073e4b541578eaf0c2257ea634c5e10569304e5d68c1325e92ade15a96c3155208f431486270c4a185439e8c6906aa587c2f08431051201dca6681670dba38bc4958ab69c5f037c3aa850f1b3303349544c6986ee1d542938c6917722eb45de86fd0d5a4e4cb254c698eaa4bd4428884d1116304c3f28fcf19c616dc2159424982750146554aa9973a500c635418d8a4e08f431486270c4a185439e8d0919de2f2c64280e10856592c1b981b3031a213468f9301102e1ddc207816702d60e7c19584ab06aa4b54abd95fb048e18447504a9b86a20b44554950715362e7a554cc8d153710ac9dc47d59a560b44651432b997a0b4463441698d420ad431481d50c2a1cf40b48ab9148a2a1c5768a5d15522b1c6e583512d9206cc37e852d01d6224c1aa8d9882d31a8415a862903aa1cf43aa96c302d228ec5188a351472292c51e80eb0dfa06cc28785270656541a0b4c7550c722a6c7178a5314fe0b7c5588aa125ea143c1bb87d501d606cc37e884d1826049ca4f87ef0fca05a4232836a9c5f0d449dc95072bb92a6e55f8e2f27711a860ea932d0d424bec9658a9b08623a5254dca9b05a2501463a4a9ba80a33b2350c1d5265a0ad4314873d15162b2c0758aad15e61bf453081b3157a1d74ad896c30a4e3ecc195d38b069237dca40884c856b07543c58a9b06560754946811306aa3984b0086a12d1e0ad467553bd8a2a1c6a15ac1d5251a082c3a58c812ad60ad298bc51727794bd63a592f48d430d5410592950e7a0d441688ba718e659c464988930ff61fbc1b586a105c2052c98b4e6186aa082c0ea928d0c2a0b5c3a982d52d365a3c63595b71cc214540a994aaab6f0754946875304160d5416b82d518d61854adb8517295706cca5581cb05c21e7496a96232c6556de63581d5252a044c0a586a12ad71fd4a2ac5170f4a4ef60d99514a62f4b541a1963302ce14ac0814a9b83aa1e2c195888703aa5324946956b06aa2a6c55d8a5f15122aac1a8889329860ad254dc1d506aa5324946956b262e51549de835114fe0ad43f7889715364b22a2acaa714a54ef60ea8355262e08f4a64928d2ad6044c39e81b3277a29fca2a82b50fea1e9454d81ca856b06cc37e83730c2a1cf41b5943705c20ad496a83432c66059c295935f8d564d7aa2ac73d03aa044c946823d06aa4ef4ab594c9262e4a540a5815315661a843f7889728aa0abc3028a9b2a3151560ea928d2ad60a2cadb46a18e7a0d54b0f823d06d650dc170828b06820c7415782590d421a6c2f98570a77b4c5c37e94c92ad6224c9de87ff0ff61ff414587990fde2204157836b0c0a0b8438883430d12059ca2a831ca62f4a4c55052c98c165462195c32b03aa4a343c5864925925804b2a968f19d632040d987e50f3a4c5ab2ac2d1174e0334b2a52c984160b5c3a9968f2d36033496447e58fca1fbca74966b856650daadbc60b277a294c5508a9b2aef59bca1b53bd85a6224c94993bd149d0cae0ea86150656349c3c594c9251a19241a796d92cd50cae443878b29924a34324834f2aee56dcb6c832b14a55b66356834f169216dc0b5834f2a82507403b82472d655afe1d784aa8c931924b5f56d78d9a5872b68cb2b05a22d42b64d4c115722b1c5768a991552083429696c78d5a548c3fd8cd4ad7323844c482d113ad5ace11e8282ad6353dca6e84390d1238faa60c75729815abe07080df19115aae65b82d118c54cb69968aeaad4f00f406b568d85560a0ab1ec6fd1551588628b8d2aa8b712eca384d5f8a2e14042898d5e9a8b34249f58ce29a370a2419a82829537145c52941138226169615693e48227044c0ea8d1b0b491e8e2138d448b4b07549468a9b0b4a1e8c3c5820b018e3964b5a9655007a5a6cb4780d70e9602e405992c9084e516c6824a9b83aa221c3c5928d0f46031c54d560d8c8e190c9434a9ba99255ac54d83512c42297cb068aaaac43190c169929329ea293a3d1c1d50f46044c68d55eb9cc257ac68854c9841a080c52947a383aa4a34a6485a50f455806b4d82d1194d1e8e3d1878aabd70b4464947a38416031c72c96b500ee5954b4d968f0e964b246758c810366145c06f87a2ab43568455954c983aa1694089928d1a4e221c3c5956b018e08f4a64828915360d44af54a9b95362aeaaf5c3cb2409568656a82d3150553263c583552d7e05ac1a48e592d6a01dcaa0966aa70317cc3094e2f88462b32690c2132ba92ade2ea85708227044c2d282ad0cb9223ea3883d088a7114c22c84cc910f221c55f411383aa532469085a503aa4e0444793510f16083c94a8537018e1d143a1873d047a0a24aec8077007a5b0405a80b308620874aea81ff109e214c0b3879f0f0e5334089835103b65a3c2869514911f4e040ea878b1a4214dc2d2821d0e7a57ac7179351252a1d5439c86152d6a3b1403b803d005a02e405a968b02ce05fcb1986ab111e294c53f95a115420ddc1f49315087213bc55b488f8eaa0d4444794ccabd708f4aecc289050201a4b42538186aa4e040ea85a51a421e2c11e864908625092324c64905ae5aaa9c0c355270156862178abaa703))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4b4042b58e7257420f0d32329b2226c1fe922e83771d4475687f92a3105a606693aa820705a408182b50c521cf4b688b2903c214b40708367040a4f9430281bb0dfa06cc195835529020b0a195d6d10dfa0d9c3a5861506550d9e57d82d115ed0cae16195230d5a2c6c59742c3ada21d2c44b85170e29078659082d1168906ee59e82d1163905a608181d51492292c15a8629147a28d45188a3b1b964f943028517147214b43a586150e7a06cca8c88a1112e228c70087ef2a4620140b3836b0d5a0e0c1708a3706920d0a081c10302d20ad431486270c4a1cc430a873d047a17540f092fb0e3619541618929179624ac5de85710a5a06ec1a495d90dba0bb40f3817f1772151c5e096770d5659045df41bb8c522ef4213852d173a037c1bb85d51252189c312892b0ae22f2c3a586550c0a082c11e86150e7a0a8c5dc86fd03760d5417686dd23024b548ed816717820d9c9af41bb97961bf43148bbd0a5a2e741bb89290c4e189449585710e961854aec8bad061a0bd435694571c7e548c0dd88971786113cb3c42c38c0a082c314861506a20b443ab8bab173e14b466a8b9b0ff61ff4a9188810d5656445d184af174107860ea82b5020618a430a8a53299229845318a5506a21d44296871b0c0a335452887fb0ffa548c44086ab2b2229642578a5683a741e4083901682070784350820302d20ad4089823d02061d2c16181d30656009c4d796bd055e1c5e30287a883a718a411596a1138a181432a935129720d240e9432b82260ad40b486a103c2175408182c30e9608f431486270c4a1cc439e857106561c643cb83490e36181432a82a32bb20a24176834303de079c0fa81770a8e1e6c278928b01360314b0783d3063a1a2438b88a1103a109ca244797856a044c2ea823d04061cf438d86050caa074c1aa82ed06860a240b381e703ea01dc3cd81930f2e026c344960f0639074e3a5820303a61ea606694f483a71d2c1018cab2cc6033428b842719ca425c0e9851919cd1c6e9f282b48e330ad43a582030c524f9430280cd0a2e3512195c74b0406185439e8c6b18f20dcc0d986fd0a5a0384a2b8c5d06aa0bb496a834318fa059c9af42c3840618a41a882d12ce2224c3ff87fb0ffa220438c82c3003e5a84195897c8e3308f401387192d7a0aba38cc62912fe0084195c6552d6a01dc73642c38fde1d2c2ea823d058650dc1458aa9055d0b0e31386250ae2222c41c8c6d095a31bcb58960b05da316a081c5d5040618a431386250e621cf438c89e31a12279c64285710a5a03841bb8cef03660b0c3bb879d02060d241a7832b05da1b740f385470f3613c438d8d14820718a468480e10a5a06cc1018c8506ee1ea441c89e70c4e18944f185710206054c68a869b095a347ca7b816f08720cac1768e3e8e33080c31486270c4a1cf41b8835105a2264c4ca8c8d0ae214b40708cd5100631dc0d981e30587059c0b59637065507863508203056a18a4313862503aa185439e85d511921d2c0f088d114fe2ac4469837701d614b42b88aa103661bf4a2b8a9106aa231a0f0c1d5056a1a842ea88c90e96080c0b486270c4a044c39e83512ce2224c3ff87fb1072222c3f2852d03c21c6416185710faa0d5417692d52d621e6c56747d584060d4444987fb0fde59c43a581d50c2a233c3ea8a8e919f080cb6c47e584060d4444987fb0fde1ffc44588390e9618a454088d511ae2a8c3f2836b15260b841aa92d52d622b0a464c2b50baa1a8410186270c4a07544768abf11e215c41a8875719aa1ffc41c888b11920d5417692d52d622b82464cabf2db22a7a463c6dd02ce05fc0f18ab50d5621823ead52306d62a5435582e12c0a2a5a38cc22b2d42231446686550fca52e446442c38406231c46781b30dfa1f9416188ca83c314b43a582030c2a07840758a7f118e231453e83512ce2224c9ad86fd15061fec42e87ef0d560dacb158a848d4305a40ea86a115361c641a482b503aa18a43ea949b288214b49bc82030e7a08f42ea935b156e33b40d986fd164a0bb4a40879d277a1e6c6894b258366320c1bb81d50c521f542968203022632ecaec816b0caa1eac15787f128a52ade1a486292936080c39e82d1069631d463381b30dfa0bb4a40879d277a1e6c64a4719856a075431487d51536109c38c86a08e3f12ec2904719856a18a4a4d944103aa1f5429693790406044c2ea935b164a2adc38c871f0ea2320c6768cbb036605ac0f187e90fea59ac1964b2586aa033483c4ab78406185455b837705a233b465d81b30dfa05ac0f181030fea21840a9836b0d66344c17096051a392ade1018c8318ea319c1b88f7707052a6e0ea82b50c521f5429686a104061cf455e8a8b0ea203ac54d83491bee2ab40d986fd2902225c9f28aa98c0a2a7628b95189537075415a86290faa2a2c07586a1157a1d441b888e70a5a4de41018383100617549ad82030e7a52840f1816b2bae0d5454e47d59596322c1688d068d434b2c579418d80c6093a0b4c169031a2c940b4818d0faa0ad431496af0d42530430a873d04162a6c6748bc51a060dcc0d986fd0a5a515cb55835529021e74b1095149537082cb57837106a20b445d28c71191206cc37e852d1126200c3fd81e302d6318c161c3552901063615a86a102d218a43aa96c3031a5b4416182d1168a2becb128b3c8587) (ReplayFast.packedGroup 6 0xe9472a8f851f620ef44338f6b1026203c74680590f021dc42208467073a012471181092acd3a362c895491d193e16ab785570b163f441fd83f707da388c7e08d911f0955beab78e2300923362ab7c3fb07de0fe47e88f851f8217dc23d8e5b00260e72775c5f71cb5371e05980b925710a16296852b05091106294852b02621102433c52b07960ef46f1953b1ed50efe09e802c874b3d2c7758e23077e3e141d28e8d0b224e347e083f705563f421dfcf4b07da0fac43343a59dd6388c7a5804d01720e94ab78fc107ee3f44ac0846709020f041df8fb11bc63f342bc85290a564b840058dd51b8e1102ab7ceeb1c460e9405c8f4b009a14b4293956d13ca035c7e88fcd020218f41e084371bc655aea9888269dd73d2c1fd83f910cf3f44ab68fc0874b3dac7a580b9074a219a2a6c48d2b010e96026852d0a5214ac2a685490ae60e941ce880f08ce12043b8843f1f61219e7a5804d01ae040429685272ad6378c1e68fcd1dd6191c21b87d31046219aab5cf4b009a0a4602c92e0836f10dc41187b8815b1f2c0568291036e1d9a339c67305cd559e018807ea5c300d406b810125c1552640995318f7e3752a32d59f28ca1272a90c50f1d4954063ac853ea663085499854fb86f21aec3a3540b8c1e502aa6cc62b26595336398841ea9931d8c314854703d2107a947d28f04d153060d99437290e5452a55c57f2a6152a60d994a9286d529e07c826681eb1dd407a83e48cfb1a0433e8746a9434adc3e9549b9f4a1dd407ac0f52579204640882daa8ef16ac13353f38cee19d43a346b7a7621d8ca3b93f28d6b1adc35a8570a8af0a849d854538bc60d84b4e544184a251ec14f8280a87f0844a808116a84b0b5c54b54218ec61982a0ac16d0d561d5c1c387ff0f3220e44458de129ee11b436b53a5a74a2a5a9fcc75927f1500e1d794c4a7f3084c21a854088b703cc9e98e90810b116c2774083810a000404153f381e22612601d3e9180629d41688c2ca7df57acad043818c360e029f4d3e905ae0b4c53253e997f60b5453553c9aa3e00b49b88069059d4f066178a7705ae31529dfc211191902360469608a75708441c253a782ea06ba9c9c56d0ade0bbc01653839c5e46a29bcc42d27f14d7e39c872d0cb5294610a8a50a69b1ce4396865e87031d6c9f98380a65b177c3af8660a647088402b8df39be608ca97dd2fb0eb60b5c53c951914d14bee6188c170e9a5462328c75904121942979cb8117260b4c5c351e1826204bc8f052cb8eb21d3c6974ef585aa3bd2954c20b299119063a986408dbb1afc36e528b8d7e581a917c34f2b55484e31194149da315f476852078d7e593a8edc6c52af53a762d9943e82f305e474e51818e964f2283bc3fb07da41da7bbd2f31eee0fec1f69082a2d7483490283fb20e9455e1f69202a04b0f3c32e4fed87d6468a7d9c5fb07c13dde84583ef245d3b0e02195669d43064c9d2837e9d3f01a46384e6d8e721cf425581ef09d53986280850d1ab5139606084e50381304e60990be9c630fe48d241f983f25482717d0bf08de46ba6b5c2f5068d302e1a68c0a90f31d6443c959c9a8b03c408e42638b5e098a68ec0131f49339e23d957e97572eac6154ce1962a2c341698b0890f721ec54b4cd988ea0e72657c1532add32b624f8148991b21ec9dd4c8b9856303c1a68c50950b08541048b8690f721ec5424c898e8a1d0ca6b932899072ff461282d3188131f6242947098f315fc8ec4c758af215f49244c718b5e0992637c59d081531a623c8b9898cf44442bf91ae98c7483c236920698bb3fb4812846d203d316e022847d1731304e8d7846d234d2ee63358696976b44c4856846d22712eae62782d318012e7e1a3836496e7015c6f84b3786ca0bd4ae9462d8c5a4bc46c24b35869a2cc2597c057165315f44a94b25845e4fba342c05900ae455a0a3c685028d2c7601d8fec963715f411b4af980b2015c8b54a9b87da468a44dc89b15352ade1049420956b1d5c554c1b31edd2a8e1a78cae921b41fc1f792128ff324343fc4a9bad865a92486c35115f123fe1a68351166d1db610a820d12191c663b6871906a22cd21adc8ff06b52a5e3ad838695271aacb4948ff91fe0d44b2c4a858eb6193a540c20d031d29469df92e6946f04ec0b24a358eb24e9a47ec351069a23f24d3c2150eba4f02467cb990d0d23261aa961f2a91231e1aa961f02fe55ec36e8b7291375b0c1068207160106ee27f81ba90e71bf40d993e90e291fe65da834b16091f96106820716091f5604f827e8f3704f43434797902a213a38dd4a7269a35aa38cc76d19b11b665a1834b19591a860de86d886cf10bca5f435b934e245a120cb7f06963382089d6992701040e08184c70225075622785228227044c0ea86552766040a0eac1d50206044c2f983670e7a3a7c12c835b2c3e4a549c185711c6209021b3c1d51a4e0754081823d06be0d9c2db80a1098609fc12384b910e517f6242957e86cf08f41af95d886571d143a185fd05323b0c05d81fe856b580416b969a8227040c08987450e8608f41af82af0bfa0a6476180bb056a08640ff81752d9a066c13f41698862084c0b442c387ea546215ac113020608f415785fd053202ecb5d8ec31b520d7c15a851f03c20cac14095d904b20b0a195c5852d050b0e081835f047a1d143a1969f29f6)) (q (ReplayFast.packedGroup 6 0x273c68b8cb3184e0f7436e88c90d8615c2406c46f101a0f247db4c49808e1ca429681d70a56149c69e8d01189235042638b531b7b0d445a44c498a56149c29684c51a79203e1a88770901b11bc79c47718e52075c0ef871d1cdd1cee079841e8b7b14ac62443a78a5a14ac2938d3d1d1a13146998d410d22350a002c3a50882011c40684d70b7a0f2479983a5008e203426b8d73088216f41e783c90a5214ac3358f1f074e204c40787810ee2111c002800b1b7a552403f43a78a5a14ac1d380591b7916f62de83cb1e7d16f67d58d731ec214b429583d11bb616f402c843f0e760e9a6b9c3bd07863cfa406c80d074a14a429585271ada21a42628d710d2235ca6d2c0c107cd366e39481d703be1c74963485b8e7a10442554823869220861a792d519a5203625984af0a451a36009967a8b7b4e341e48fab08da393a0dbc5a70d7a15c2023c3a50a4a16dc0db863d0b7a1a344068d9707da0fec7928dff0172208c799882110b6129402385ff0bf61d1c2a183af0a5a149c25784b71a6e532c3488d48808f129c05c8d970a4a4be406b8e23008e36f47338f651d9d216e79280b910463ccc302852b0a4e216c97c92f10822366c28c865d1ae9366e29585271b36354c6ba8f6b0d2235e26cdc52b0a8a150c6cd86591c6a11b46aa485b8abe17ec42d83dd1b2339641dd485b8a5214ac2938d6d1fa235ba411c49f08e6135c72d856708b9208631e81010aee14b429388231056208421b48238cd6040405c83930a5214ac21f844708ce11b40058129026a38d47778045045e0c0c0b280911cce060c6f88dbc901b0ef42de468d8b7a0ef479c83f7036d16f60db85bd1f8206dc2de8441101a0fdc1fd868d073920362de81b708820e9423383f707f6377c346c0491c2916f60db84410b7a3c7c24283fb1b4916f60db863d07da0e942bb84410a5a149c1c5859b050a203c406876910161dc44118863086e16f41fd81010d1a216c2428da490b73ccc7928dff01723ec2346c57708e636947928dff09ae36440a38e550bce3bbc346822710b53696a9590412afe36926dac0491f0921a6294852b0a4e3d2c6a841b790d206dc6e84da78bea17dc273481f8bee15c20dbc441074a207c233839d2afe51c4ac0952b005e0ef46d28da708da11bc0db4da59b4a380c6f787911ba906de40f8467077a11041ce80132a5651c4abf81b69b4f14ac6d38e39021256fa0dbcde31c220a140db88130f7e36d240fc441074a207c6ef80130092010c02783bd1b8610fc6f1859b050a204c3b487bf10c638447158db59baa36d2708cdef1cf63a041f78eeb1ce1378e7ae8e031eb20fbc7758f509b8720c441587bf10160a146e18dd51cd5377e1ce83bd090a11d47ae8fa7050a1cec21f481f874a110429585271bbe0e741de83cb097611d425784c11aee0fe4368881f087e20c441587bf10160a146e18f0d1baa0c24735481f903e3d64708828510261efc6ea82ab1cf5377e0248043009e0fe46f78da51bc637526e8c86908820e946e88fbd1c3e377c415880b050a3a1270fc46708de0e740268e509bbf11041d2843f1f5a11d41ce804907f2387a6e8c869088236ae242957f208254ac7448ee51c3e04246ef48699e8a0ab46ff8ecf036e0aa4733482789660eea40fc4751ba1110622085910ae6209c773881f1b56397c6ea8ee70c7a0fb443480490a5a149c3da87bd0ed22094142843702023e141de8f509f0b02e406b4dab888236ac4134f6b8a5a14ac2938d3d1b7e18a43af86589b5715cc2c88ee7103e0f2c6da481f8c7a14b429383cb1ed636ac088881f086d3dae31e8f65046a1ed43b482851b870ef46e14f658a5a149c7b54ee78b16164429685271d123b9c32383cb1ed6377a772c52b07960ef46ef8f65006a56fa74bc6471dcd3a161de8f6490d3162c2c888691d120fec6f7481f903e1da414283bd1cd521a62c588691c3e0f2c6d280351636378e3da8769050a0ef470148698b1606dc1fd8ee6904f11042c288271c3616142c583fb1f8d209e22080490b221614742858b1f8e155c1d2852d0a5214ac2938ee50c8621a406b8101086e207c41388290f7e04cc72783f707da3edc7be84931b224be47d5958f0cd6111c094816490d302e41f68f7c8883155c1d2852d0a4e3e144348f4507f60fb46ff8f250172364497c92f11e66137c6f1883110561efc4108e971e7e161c73393a3088210da74bc3a51f0a21a47a283fb1bfe155c1f68f251b223ccc05c92f925e2137c6f1882b104214b429385b70c7a164c21b80471d2d21a62c088691e7d06de29685270c8e561408681b6aa9304447674fb1887e035c2368fb0a74704042b980b901ae00bc11b4fd18a8619627c2cf851e7e16047e6cf451f830fdc79c4fb1808a38d27c2cf3907ee3d14434c58d1cce3b3c2b9852d0a4e191c4348ea71e3e0f146de8f6b822255ac21b48698c8e14b4293886310d21da44128285086e3c7c08883c51b791e463c882849e9712ec6b64e8d8a5a14ac29384bb1a79366e022852501ae3b1405c80b3016a05946cd93a29cab14a429585271aa212cc6ad443f8a5214ac335843e9c4700f497884130172137c0ff811b01ad378e3358d970aba156c294852b088e10fc094813108ce38d4022802d01ae05940b981a11bc9219e05c802c8883190c76743a59e960f241e58de31f9a) (q (ReplayFast.packedGroup 6 0x1ae46aa860b0e1e227426384c511162d746ab86d706a2342a35cc4b3082e14ac35c8acf1d220f0c98246b9800a18a435c852b082e12cc2948d5117ae1f8c29280cd13ea19dc33c867527e607cc6c684ef098a557c4118d7293eb18a435c84c50d45208e00286a30a4a39d43148d9727e51f8e259841710d24ea420b87e30a5612ec56747e38a8e0794a4b841703d607a400285250a5610cc25d89f51aaa18a4a6486b927e64f6495c4665898e16f6294852b1a2e0d445b2441790461b2420b8467000a14942958b6b0d4619dc33a86650b7a1d1c1bc8d1f19a20d345f345bd8a56199420b85bd17d22dac0028629270235f421984c715c22db49d4815306322862332c00508ce208c3648b6b0d4619d433c86770cca3b1c2de84170d121ca439285290e3a14ac5b38511176218a49c08be50c161c3c7d68f05113a04d4263888b088e2bf436b8831069e1f8c3394bb18e52149438e852b0e8e0de45dd8bc11762334eafa834d113a222cb084b67800a119c41186c916d61a8c33a86790cee199476385290a4a14ac5b38747001e36746c98135088e20c43f182e718930c845f3c30d1b292da61fd8f4496cf16f43148b6b2702001420b86890e4a07740eb871d098e36f428a852b16d22d9c30583c91b563ef25b5c0050b12160c98d84170a562dac5f48be50c163a5c7e34b6b8b7a131c00285890b064c6c2c784170a562dac6be8c491e892dae00285890b1e1a2439281dd03ae1c746de8b678a562da43058f448b7b208c3648417000a14ac29396cb17c614ac2938d7908ce149428a8da10b7a18a49f986b90d4516f629585271af235d473a85bc9433001472883fb1bd2557c71a48239046149c20b852b14322d9c2658dbe9433105c41180050a56149c5f1852b0a4e1a2439281dd03ae1c746de8d789047105c411800494235214a8a4823898e13142958be716d61a2439281dd03ae1c746de8d7e882f105c41184b30a52149c25b8d809047105c25983af0972119c00286890e5214a40eb81df0e3a149c5b78d411d5e051c96a835518991b565088a130d12163c2c183d1097201dc5b792c5069e0d246698c4d0d8a026ca7546b98b12160c32c44178966105a254c3871e0e1b5220bc4171046138c25486b90d8a07ec292800527e603cc2338e2709721a8c00286890e52075c0ef871d0a4e163c2c1865907a252f403b8a1908662a646cd8a449433335c6cd8b7489531cdc254841289c707ec0fa85250e8e0ebc25584e30831105e39e882303ea105c25580050cf20e5c20a80f3096618a42938adf1431376e2c78fcc9b5700142c78dab1f8d208e259882308ce001425b83af264a107c73a8ddb0b1e1a8c33c85231cd9376e23385231f9937465398433189d370e1ef8395254e00b422b885a9b370d3c9624d738a4a366c6cb8d729b7b1454a4293bc9b370fdc7a24d738e8e137479c4823a786366c23380050d121ca429481d703be1c742938395096612e425b83af1ae628446c08b6f083e051c6c7858f0b060f4403b8823258918c62c186a2877318c41dc841e9b37001434487290a52075c0ef871d0a4e19e46b9c4b3097212dc1d78b6f1b023abc6a0ccd3069e576c0a98bea903f0e542c4881e989318f479f4adf800a16242c78f4507da3c923b8c04d073911560de802c882707c420984ee874f50bc1c143a5a8ba0e0a002c3a50a5214ac29383a70ee200146b684b71b021a446c144418832106c39e804783ea12aa002c005008e31242208d730832106c39c81f109dd1106624800515be10640028c4915be36141cb83a70882149c3148d4108aa28666c78a190866237a6a0c52b0a4e35d429585271b0a10cc56d4d018832106c39c947e9967139c2748739291931263b883a7074a14b429585271a7a352434884b71a8d1dc61d3800508821dc429685290a4e12bc69b89f91ab627ec1d789cf2b5a11546c74771874e001402384410a5a14a42958527140e35b469e8a051aa61dc439c8d8f089e35cc27781f108351dc62958527074e354c2608d7709862d9c2968d3d000a011c95c81e90ee12c6e3df8b1a874f12ec2598005008e11041d283a7189241041e48e1b07de3df2624c005008e110479f8f2507860fb420c8f450c524e0256fc0471ae5273e20c92b9093e0ee40f8880d09dd203ead68418901b1c0c38285708b7b182c7de4005808e203479f880d0b7a011c22080051c3612bc9c44005800a011c40683f91f6d203640683f707f2203c1e482ad1e89203e1e48dfe901b0f240028f388b7b00142de880d101e0f2479c85270a56354c2898be2901f011c2208fb707f23cfc9c48e1a901b312429485270a5616f46b683dd140a00141ca80470882130c2608b671aee1dc40f281e925de363c2b883b1083d1dc629585271a321ca40eb871d0a56149c1a886db1b36224403b8805070e04449f18ada8b7b131c26284bb000a31240238441074a14a429585bd0ec61dc4406880f1ae235ec6bf83dd0a22182c3098fbc901f14ac3488b6d101e347a3b8c72903ae14ac6ab8d0b1b7a2d722dec4c7098a12ec00280470e52075c38e852b275216f46ab8d0b16ba2b3c1a886db1b3622440888f028b7b00149d484c7098a31240238441074a14ac406877115be2f9c21985131af63edc2f085bc8ee3151c0f3852b0d222db41ca85290a561dc41a4834f06a2) (ReplayFast.packedGroup 6 0x42e0868f2a800f3a1c766800f1e7a0a8c1738ec102163c8c3ed87cd0f960aa495787b51cca001c425410b9c92031c766800f1e7a16746cb81fb03d60de41bd8db71d820b9c5fc8bf7055239946f3803910961ed43db87cb10ca0a3c2f6812317f629949f4810b0b7e301c1a687572d8d110e2038063078e3c72203cec1001e12c4173c00f05663b02127c20d042229120aac59d0642170c43192ab024e093c00582e68003000474182a900023a0c1538fbf1f260fec70b405d844a02a43b3400180ba38742bc80011f26191c770405d87923cea000c05d1e763ee47bc80dd0b82218c43587690f7e08dc6ea80011bae0f047af8877080e3e4a02ec7251bae385c79d83c11ebe01747bc94611f7e3b443db8865079a38747548f9280bb1c946eb8f3b00ba15fca998fc280bb385c05587251bae3cec1e08f5f071600e411082370f7a38ec37c877300c60554a99805d1f8505560aa83cd1c39017638e8039046e1eec43787bd0f261ed441480ab071608846cf852f0a4a14d437c87732a6e056434b94ab00c6018402e820303861ddc3d581e3109a1fc43f492f529d23e2477f836b2aa63ea422183a319e11c963928fc30afe385c3948039046e1ef43bf807f020e3b82392ce170e4a3de41f78f928e5314cc29a805700b23ac2392d5631e750c162bf830517711be6098812f0df11c76336866b0df33bfcaa98fa88dab10bca8046b98e9e510a34fc13108da199633584448b7b162caab454f8092035a2a5c0a9096312c42a5854909c74ab414744b1846e104c3da854f0f960a3a254c5791baa511475944139d6a08da1dcc50f0412527a0efd3f925d250920eec843106d075eb218190808f4d6c330400583be12ec0ef8047000a1a24392852d03ba075c38e852b0966131c6a18bcf1a6636f45a943698cf211fc35141df808e14b4293852b1a7a12dc29585270a5a011c69e8bd106d2001439481d703be1c746a384a91a6e104c344867b09722d541dc86f88953011c29685270a5612bc69e4455837e115220bc03d10cd104e29585270a5a34f425784b70d450ee61a4834f25aa32fa1b4cadf000a163c2ab804725f237fc00285890b1e2da217dd4890e25011e00284170dd20da402384e30e621cb439786890e4a075c38e852705f6122c23b8487082613ac7e6839507ba07bc0f88589095212c41dc8571045608bc50e89d5144224dc1a388fd0a2e1c3a254c52706d2119c002852b17c61a7c6bc42fb800a105c37484e305f61a8c2c485830cb90bee00284170dd20da429182fa8883110426642fb808e105c002948f05f63f342c4955685f7138c17d800486d3011c2718417000a1d843b18543291e0f749fe8fcd09160bee2c786a2808f011c17d85bd09661992023c4170b7a0bec29485270a5635b41a487310e5e0ebc25784b9008e2dbc0a3882085f716f436484e3082e1cc400287290a52075c0ef871d0a56149c17d8d6d075e12bc20f80f701f61b5435142fb8b7a14ac20b87630a5212cc6b78d1709521b2427180050d1212ec1b486a305f6162478d44a9800a1a2439481d70e3a18f432184a88b7b105c2de85290a56149c6b687611ae116f62598417000a14a429386e91b01138e20b87310e5e0014344867b0cf2138c35c876108820da639787290a52075c38e852b1a2e35c41b4852b0a52345c1a485bd069a5004665470f8e2650b466a46b98a4e138c29484170e5e1cc400286790a5611046b644e38e1e105c3968731000a19e427184eb03ca1ae40f8841f03ae1c742958527077a3f3430283af278a354c6bc8be319f22b6c28994a48e1f105c3968731000a19e420984e309d607c420f85590ec6555c1de8fcc8d731a6c00244e3800a121c2918543082d104e20c8413257111260668f6e88830ebc023c047083d105e002870f09c619e420b83af0881105e00284490d72105c29485270fc60014224848707be001427186790ade15b438786b9082e149c40786290822105442d8d6102f2079c0be92a708662b4c04a9409023d203e33d85250a4e4fcc1bc800f1b26312466144e388921c3c35c8417000a149c411880f090e27e44fa8d8f139e0f742b886c109c60ee24fac5270d72105c0028449090e27e4411870f0b1e16242c1931b1ac22b7c2198ad301e60ebc1e8841f011602546e1480f872e0e541c9880e9047112435c8417000a14a429387e3890e356a224c5290d72149c224870f082e12bc6ad44498e1e1124659849f1a011126387844903e210542718737094213aa224c70f08921ce41d7841e88931494002870f0fc60ee41ee8395104611246ed857088931ae420b85270891208e29280050e1e1f8c1dc86b9082e149c40f8449889227e23f1c67909d607bc0f9885b27e511263878525089213ac0f781f310b61d1c252841e8e1f1ae429585271af21ae4293852b17c6001438784170d721a7e1808319062e0c3429585271aa61a7c6bb8d190a2e392c78b8e811dfa0d44a8b803b025e40da387c0050d72105c293852b1aa61c3c34d8be31af212442788a050d121c940ee81d70e3a1c4c45087a52a2a073456d83fb07de3a449828f451e4a16a440f470f8d7214ac2938be31af2001427886890e4a1c746ba860b08661c3c56d88a10f4a311c0ee81d7013e4aca35cc0050fc6121c25987e309e2105c00286890e521c9438e852b1ab2)))) (q (q (ReplayFast.packedGroup 6 0x27426abcd45138e234c2138027003224ac06b95cc9aa30a34013839100320e5406b8f769a8f082c482c4c71209278626289e09a8b18d41c9839501fa10826a1c8c305a225226a0c5dd07a134f6314841883c30e441ca81e09a3f08547894d17a53e5252678d437298655ca668c6430fed332e16b8c2a997f1a449254cb398020b446154c7589e614342828bd89893143c10493d097ef142c2828c4497d32fec9098c2297cf259c4a382d312a12f962f985f50e8d2f5e0b5834f29c12f46a838a4c979f254446082d1128d29b6219842514d92f061a0834505e251e25ddd33514e52ec631985710bf24af25bfcbdd1a222dee6b095071ad12dde3a7850f2aed2dd628b94c096e344dc1f6912c96db5254b488b6c96df297c1688ba696db1dd41654b6b94662c3416b8b1496d331d489b857522692d9e5b3864729052d9e91b864324912d9616b8c2496bb30b462b950725e52d56432934096a738aca22958480130acc2f58e0500120a3a5a7c3fb20b5173e2e7908896870fb49164b398ebe011a58fc6a10a3d2c162138d028faf159c3eb4afd884e30da56fc041047a028a567c0f301da0f92510c66d05d128763158102943329ac1a68a66940b1cbc39e866093f33a7494f939f25aa4dca4fac6290b59279607882ce939f1d7c2ee938692f31aac0b6842d0c3603842068e930935244e21994ac91fb05d4a8e41558cda05523f2c6c52ba51f5e14a896c8f9b3ed4a9d40c981920fec8ef45bf8f9a1f5c16e424b8c7e16742ba87e505661f3495788650fae092c2df834d1d7d181e2ff84dd07cd1646133880900d64af2064c8fd071603241fd83f507fa47d486791ef271a124c24a89e50ae615642c891f923ee25e488f859b23e6088433583cb201e37546ec87b70f66219430348fd87f60ef48f440c981920fec1fe848523e903261fd83f507fa23f400a8023073a155c064843913e923f64e788fd07f60fd41fe89f9019323f4abf803707f6244c1de911f23e647a41108dd5071e04c402c95890f6a03243b349f9aafe4ca424f89f923ea21dc1e491f093f34ca424c8a0510ee27e48904a05a23a58a48f349f9ac5247aa4e7c8fd2afe159c2ac839d0026273a4fad1f523de396c8f949cf87f60fd4489911f23de37541f283bd0f6a10148f489158ed23da2489c3c923ed23f61fd83cb201d21de26b846290b708140668f348ca310bc328483786965142407ca7905ae30c23f2c2b31cd1088e09382230cda04bc3d9876704921192357c56708c514ce249868c812714cca26408996fe024c5bb8b4f0d5e2924582850f011203f45ac842b1d2a213c3cf934b101d02262878089257a0a2ca608b428d5f2c145bf8b4f01262ddc287808901e24af4145874f10ee2d0ca1b87f50fde1e9444b885f07f65462049c09316fe216c04986050112192e3b1865e8127024c5248b4f04222dfc3a88b05269620dca7840938d6e2dec04480f1257a0a2c5a18b7f160a20dca1b929b0e4902265a7862b16f618d45ac86150eb6022452482d7085a084407087832756219c401881d287102265bf8b17160a1f943158b7b0c161d6c28b8089018e53c2044c62b16f618d45ac86af16ee4fc45b88517084a182c10d80f10e860dec48b89131a8a0224049845503fe059c3258b42913f1564309464b8c6a2d643158b7b0eb60dc42968615036654644508897113e228c11e81e30fde548c43a8805253a0dac3258f5b05160c942db8349055e510459c486785ae10b464646af8d5e14dc4338b4e8d5f2dfc3158b7b0d5e292416b8b4e8d5f2c5c3158b7b0c6a2d642148b0510ee3f2474a884f11021e7c42687590a5a1854158891504a22ce45a187ef0a1e1bf40d994372a4654649518f0f0d5e1ac43e8487785161fdc5a1486796ee18d45ac862b16f610a430a8dc5191a18ac5bd860b16fd216e3058b7a908719ac0989376906f2dfc28b8b0490471244410c58f0739203e42f8b428fe355345bd43bf807e0efa3f4c37502d61eb2074c0e916ea10945aa40e9884603a23f1c751036a140c7b7478381c24de2394c6bf05da0d1a392c74d2591136626c845c8e3b318c8684147828e3aba37cc391051a3dda34bc3f907ee422a339c1350ce5191609a8ef30ce517b62bc82348bb344bc1f7912c8b9f49241fd92368b871cf474f83448ad317dc1f3454b841a5052292c5cf0bb215c226ad075240a0fbc90144b185b25a82221c5792415101e2c0861306df157c2ab85e485cf15942ae85e485b315ac2ae8612851b15a42ad861282170dec3b1862b0e8d03461bc81772b1a017e35d834280b70bac19f400780be37f4153805f05720c2c0038f431cca15f402d805f057213547768ec10bd63b34173800f1e120c8411a87b506321f2c0938f49051e0034232405f80b63b040038f431d9a0b9c73487cf0efe031c007805f1b762c7c02b8dec80bf016c76080071e863b341738e690f9a4abc0078fc51e3a1f5c1e38f3d0c7e042c16e405b854237f41bd8da91e46001c1fa8f42800f3b3400782a31d820b9c0038dbb00ae0ab41548dfd163e152c73240079d9a001c151800f055a0aa46fe8e651c9200e422140079d9a0a8c1738ec1001e091c6cb836f1e7a001c15682a91bfa39941408e49007256141a484070f6a1ef43dc805f00b61f2c3c187d9051a042c16c82dd01a2191410381b31e81) (ReplayFast.packedGroup 6 0xb0c3a882070a2e0e441ca890f143e0d441c188030ff61ff43d287ef110226e44f694372a32031c1458605252e038e18482ae80ab039c07180550a1e1d3c104938b109e22043cf884d0fde119c16195072ce626fc37e93ad06d64d9c6c092a3019e5512073c0e300aa143c3a782092716213c3cf80e71176356448040e781ce206c48340e78a1e1d3c104938b109e22043cf884d102e1fbc2118901275a50dca8c872505160fd44889449276223ea02ac8f31282083c071874f0a6e149c1c98395072e01543ca8799106a2144a25938b09e2284c27a949709ce340449381ef0e6e24bca9184ab08125434499405581c613dc1c9839700aa3abc073820f0e9e0e441c98397142624cc0b694e1032201dc0a5849709e24e2c428888b2a0a1b6a073c351058501561ad820f0e9e0e441cb80e7092e13c49c58851111601545eb892481cf052c0c8816b12490156107874f0a4e0e241c883970fce0154073892502d61ab4917959329d2064436b8227025e15dc2ce8057029600cc96784970f1a13c495581270f664e2c702814d109a1884a9140e78cde1a2c36b40558fce20e410794f700aa06440b589a080ab083c3a7852708ce0e441cb814b0066125c278938b109a216402a812d02b2039c3c6414d8d5a48bc51086d681cf0e2449388b3124a06e4ab894e880ab00cc233892714262494a9186db245e1fa4a7482bf0b2e04bc02a824d02b21e4c3e440e3928a038c0d989c281c7246c1078a2f0eaa038c278938b10a220e43cc884d01ce05340a884af1236234c517820f116e149c1c48a0f2a1a06d44ca8d450ca627cc1b8835107461ddca7080e101ca52420dac3770eee037c0758d7e81cf083c3aa84f126c24e2a071c91b11a628bc3aa820f116e13dc293838907220e4c1cb8497029625144918851109e1e6441c879f036a1cfc0e489cd0322063c1a8834f0062194c4d589951d5e0ddc507966d29ee038c06f80e7087a1daa469c393072e05b40b588d2939b06d41c98395072e285ca4b84e7138607bc0f887370dee1ce41b99367095610843298a0f13e6366c4ca41b5836206d4a4b8a168e7f14344a244f789ee28bc48d86890e7e0b0a491c755041e58d239fc755041e0e4c1cb835126f61b5c39f890b8d5a234a27bc689090e13dc32982151246242c4798a1306a24602485c395072e541c2878d8106a21bdc37d84e71215248e1ca83971282143c6c086f70df6139c50a44f7890e1a2429b8395072e248c27384f705865b0c9b6884f10b222044028d93112627341a8890a934312bc4d049238d1214dc37b8923292e13dc6c0494b87260e5c4af8eaf1295284e1c983970d561ab450949238e721bdc39b874f0a4e0e4c1ca8397036207bc0f884ab0842365c28788f31282248c499892f041e0ddc6cdc16d0d5636526cbc6f70d1236026cac6231e9d364e4e68a149b1b0d4466a4d818772527c10788f29aff23c440d89f290cf186c4334d778eba1d4451149ed9272217c4dc49e781e610824f0c4cf0a3d277616b82c293af033447849d381b2106a42dc43310b5221630e89ec87ab0f5444249cd8df61d4438949c78d760d023eec3210ce61f74957818c8473088401c80ab047126be2188213287524ae49589689333351494a497b806a168c209492b8c1625c20c6c5a30319211e109875d086215044298787108d234e4d58eaf141d211e2188391072617841e88077014221244ca891b0c564cb49dc8a2e89e713cc40c481b87260e546c242c38586279a38fc8810e250b0e49582c313c20b0c40d828d1afa271c38f884711a6544c28c89cd135e194c4bd86230a5a145c4cc9646908f0b0c40d89af0c0a145c10280cd27d61d2c4f042c390360a341c983951a7a0b0a40dc3931aee211c161881b1d222772161c9d704121d3c28b865312f6271cb3e853f109a213c40b879f110251244d782c32759211e6bb89d704121d3c28b88d3086214fc427879f1ab226ba40dc65312f60e4c1ca8ef51b0a234a38fc9d30a2e194c4bd83d5110a211c40d8eb7084e109446989dd0e3e544a6bbc027072200641ca8d7713ba1d8c7bb80d72a26197432f802700320e541c88f7701ae1c7c39c8395072e13bc1e7946a9afb0e4c1ca8d3c9aef194c4bd8393072a3bd44698d771b0a271a6bbc65312f618743a685170a5a26bc39288971aee548a329cd45138e24ac4f3852d0ca6277430d874d135e1bf428b860b0e4a109444b8c492a46275c6bbc99913c1194e329892b0d6e275c9d8828b13ce35dc3fb89ae9aef194c35b8d452cf913de27a84f7128935d604f83d09ae70cdc1334d71818e4eb2503c393072e05ac0b689a31d5e281a6b7c3d513d135b628488be9aaf0e544f98a1729fa288a27bc4f71445351e215843513d9284e4928eaf126513de27b8a1693a310c421389ea926b1bf462449058c3628d227ac4f50a06143c50944f5927213d449a46538ca618ac6a84653935e279c48288d31a8a271c0138019072a1bf449580d7040a033428b8d5921261e741ea87ef0ca6525c4e949059aae275c46989e71a8e13c41b98d45138e03842968393072a0e5c37e892b036635643ce87ef10821ddc756816713a6194c2778737095627440b689049aaf234c6a289c7084e084c6ab84f1135e279c3a7853f109e1e7c4958d59819a4eb24ccc393072e1ab435589991d5e)) (q (ReplayFast.packedGroup 6 0x841c98395072e3a444e785dd09824dbc33081c70e72059c0f784ef11ee255c4a4895b12c208340758027123d075e0eb8018822f006408b83a3813e514a08bc421074624441c983971d5e28240b682c3041a006401088e5022e01dc0c984c50f32286c3ff875d284e4b9c4cc8d46874700640108391074613146be862124090e8e04f80190bbe5a720f9c6b30875008601083a3044e0062010c3a30032132c00c85e307220e4c01083d0822f514c00c4021804207cc48788bb003201dc2608909022e24446be89070a0a03844d780cd11e5045e1098393072a1d649fc89dd086a214c2048787120e274c08b43a3874610862658018874723dc010c019098a0082160c75f0bbe1bd2010c0210032178c16082c2804300841c8839307a10b066bb8021051a0064260892b129e25944b88bf701cd0a3600c839107263502010c02100320b0c1a584c51036027c4ab894b129e25940b6875d051a25a42ee84c10cba256c4b886050a0e039a146c75d041a01dc214854110a2213c3cc888115020f3c3ae820d00320e441cb84c112b625c4283937d0dfa527ca8c863f247d06e60d98dbc80bf1cf49db402b896e0062010c0210586006426284c128a6253c4ad896526d6247a010c01903060d2499d83cf0056008435d83890586006426284c1041a4a44b5c875f1afa4cb432e86f50e72181434484f50a36355c28586b8804300ac1e78183267600641a4805f1196008432994d90371017e1a582c280570b0c1d1818326760f3c00c834907260e5401086bb2972091c015841b083207d4398961300bd00ae00c84c5098200ac47088db26d222fa015c183267601dc00c84c5098200ac4c489eb0c461884146402b841a1d7420489e9058225fc0158d4705191026070842b272e592a010d33b0042158c1348adf05010e8e0c1933b079e006426283911a8a194c1a583891346266c465842b23490e2612894b885834df4423428d90921e14160424d847a09fa113c5e3081107ce262801883af177c20441c78d760d120a6c7770f3a071a02ac74f2715009e294815303ad006600c838900aa15b42ad839107260e54013814d1afa1a8c4e1868b13650786356834d0dad053600c89bd051a15b42ad80550d460e2401380190722270c348860b2499009e00c80551369006602a8019004e24c2073d51927324db2013c3890032009c07385110e96284c4928cd30585039e013851107121a442b6855b00aa1a8c1c89247029a0e4c1cb8eaf004e14441c4874b0dfa00641b981e1126614ac073885d0c2a150c279893d0cc2178448f41e180aa148a0a6c3890032284a073c6910e96586a015c3a3110a25fa013c945003300ac02a81f30a4210842b6855b0d460e24013801901ce27dc0f08227029a035c38f95130f4a27fc4508724829b0e540a690931afa35ba113c0c7019a0534a8988da83c300ac1c4874b036601544fd820928da570c30280c703c1039e1c88691248d00ae02a81f30a4210841b9838901ce285c380802b14461d541139315109a18544208ead13e6093432d402b80aa280c50b802b00320e5c26381651236054c6d784b3141d07ce0f986fd058619bc02a8a0308420e2427b84c71235108628b8513140507ce337838900aa0e4c1ca83970db607cc39b873d09de139c0f884f109c2108437c8e8e8db70e541cb872d0a86139a0f9c395072e07cca4b84ef0e721384278824d0712015436d86f9818e1be439f874b0e3e1e9445087130e4a1a444ff473f86e60e2407389f3145614b43a9861b114a1e7c38fc85f05851be6156865e8db70534a39812089c315b42ad80550d460e24013839100320e4c1ca80d7029a35f427088db11e2235c345c691244d13860a68d7d019a13c40d9805507120e441ca8f770c0a54543d288a109c2280c3a5951889c30e541c88f770c0a56444f98427210907ce33781e50a8e009c00c868b01ae07cc337853103660e441ca84f109c21d1c7bb814d0c0a042c16183890eae081c36d8f6f2866275a36dca1d1a851a2e0f8866f0d160ab44c2468b83e619bc298868b09c21d1c2788389098e1b6c0a680c7196a194c9fa820710be2264af046dba04a51aa345c1e50a8e19be02a8393072e148c27a94970e6e1bdc0f781f10956196c9ed84cc8cb7009c00c80d703c218140d9838900aa196c4fd8a2311c2144c3a586911421196e0d98755041205a4a3688f083c3015429181e08c432744470842311ad165e1a8820d284913de3ab8351195d13ce1c983950c2a186c20c892e887710ecae5440987220e4c6ba43d5884613ca1d1c61b0c4626321c4c3a3143e2504104840900aa28042828393145e148cada8389109a213c74888410f3e27bc1ea8a15292e26fc0f281f1275a031c09144f5872a0e5c29184e6887b4adc75943a3881226fc517894103660b0c10383a31afa27bc35b899101d60ddc29680551402131c259891714164fb49de4409874635f44f788e9084e009c1c880191282035c0669084874728bc513839107260e54305828d1aa236144f7842524710e26513805514020e44517828d0a22182c922435b841e4dd215fca1d0cb509361c9839513cd089e3aa8dd283930d44aa041b985ae2692073c393072e1aac48540558986015407384bb127106d63a586d70e3e2222073c05501ce12ec511414d872a1be2073c0550976) (q (ReplayFast.packedGroup 6 0x444c80291bb1fce430c02b80a9071a04bc2a4491f80e2007c06f896f123a25440668ef680e3007c1588bce80db01c4036491b8bae17342b8491781f600b233cc579006a016408892311d4d16fe2bf8eb92a5e08d22b2c5bf1cd11116098844480eb15942d585a900ea00b2311c62329c5171e3ab86f9069a1ab4a1445c58e7a1cc437a447d88fa4caa2a4c2211be511fe33c847f265107ce2e385490b89072e0e581f292230284a29401980322ce2487c0191761242e00c94988faf00643eb43bf80320efa292c0190a49105e00c8416901b006440641b7803206da22ac01908a9011e00c8046921300649e446b580321ad2483c019282d240e00c940a9203006459248c980322322463c019118d23ee00c96c091f30064b2942f180320bc247bc0191b1d23ce00c967691e3006471f48e980323d32473c0192a05239600c8f4691c30064a7548dd80324b92319c0190c65236e00c940891b300649ad48d7803225b2469c019254905c600c817091970064953402d803200b22b8c0190ae1231674780c491870b1c15748bf807619b4a55437f825e19b47c04325803e0ddc117822b135227044a188ed2552278c3f281b301be0dfc5068325100522e64d488b9123122ee117822b06b2271a45cc22f04560d5c9ac48b7841a3a8245ac7390cc122ce3a880e68f2b08243ca48a78ea24eaa452c7512a31077e10a81de811b03e4046476d8ade1db239fc56f0e7d136634084d88a5f15e475d424f842a093a0dec2112849042e297810a80b705dc02d4085837a021244cc75d259500160028e429113001476d4885800a3cb2433c0051b9921660028f9690a700147c84849800a39da423c0051c1921060028f9a906b00147b8481b800a3e2a3f9c0051f411fa60028f548fa30064158801f26e11f3eb3096c48f4f0824ae347958e9e51b23c6c74f2bc518b6316873a8f0b080c9de477386a253ba3b6c6bf2d511dae2858e448e7f1afc790471f8a26398238ac20325e916be2d793568e030d2ca0e46f98eae56ba374d39f2ab91b8600f86e105a20b544ec46e1a962007a172d35106aa0b944cb46db8a8e079c1a346b9926e10c445e468ba76a4eac46f466f8ea24eac74c88bc8cb700d49914653814209fa310c5e1050515b63b689d5041e240a2b1c3c30e750c9629594a285cb08a4115834906be0d8448189df29b6512c03b88510506222cb2e42e3aa322332124c0e1287d087e46c88b92ce2239a0eec21110cd072e0ee88a6803f007c048d493045608b495f95ed0961007e4bb8921040e072c1b8822f0456087c1248091130e1d8c4c9875112ea06cc00f8605055a54644c293df28f2225c45180d912fa1fbc402852d06d60e0c3bb834906460cfc4b9401f80321bf44bb8751039624841038371003e15742b5822b0aca5a84961865f018e25f439e861510be14b43ce879f0fde21743fe836b07060d241928bc112e502464c98249043e24844bb89750dfa0b8c063885f0f4e0242171c1cb12425a843028c49084604844be83c51d21092610f89771242081c46295ed019a264c3a8897527d61814b50421f9242145c4c941cd8dfa50ca0e5c9931242072c2b1898b12ea18840e688f906be251a0e6c1cd12e60d544a341cd92ee081c44987fb0fde50dc1b586fd03661ff444088030f4a1ffc3f3875b116a087c17182e502d615b40a88517039a1c5495180a91cd21f443e786b10ee60924196456d92ee081c44988030f4a15b2310c977040e224c40187a5045e08a418e814b0adb145c9b341cb9242264c2b18977045e08a41158349063a072c47c8351069615b44c741cb92ea06cc0a5834912ee081c117822b02c24d644c189730a2a0d340e5898f0f4e024426489868ac7158c490456d938e25ca2b1c977040e262c4c986890eb625d40d986fd0a2e0bec06384b08ab748bc3f9836a81230824287885900a9021e00c82170ab6021c048940928cd156e00c812122d203bca0444f584064bb41b544f38c6a5a42270c5ab04ea4cca21dc6e10dd21d1a210c0b927f5102602c85a30f890e5e8e191cb218622348894395a34a3fb48d443938412081c1028ab88723081c10288d08587082428684311b31089e29184e8822f30fc5c58c252a0e3112015cc4116ca29ba013c433084a28f2010c5810c25006601082270586009c10a81df0eb6006426084cb005618e41c888bb022e2374948816d1a8a230c46b94530852579a1c8c227004e0b0c3ad80190982132c0158021074623dc4ad895f02da4d4c48f42278032131411388e107462592146c09f2d39089e161801909961314487820d140e009c01094250ffe1e640c9807728a625920ebc20d274a378208bc02700424e540ef81d6804f006408b802706c200841c8919683af35b446d40278032045c01394d90586045c01381d70032131426080212d724cb46be873909ea146cb188d56804f006426584c51436244411382c311ca009c4d2811700420064948875d1a8a351ca23807728a5089e00c8227022f045c010801900561084262895f11ee25940b684c129c2083c4ad879910a256d44b8411780ee00641c883931a8225a2013c01906b2009a075c75d14a1009e1c983971d5e009c5048421122205b416180210032130426289ff14361d749a9893c804f045c210802726760a32013c0190ebe045c16183710842) (ReplayFast.packedGroup 6 0x15b453549b796ea30724dac357280126ce5cb8c3116323164b398c5293631c5c133498393064a12360c30b0511024e04986c10ae1233e18c88ce92c3258469849adabd22b6a4d5ca5715662b4ca838ad893532acc56b834d152925d665b89751a51269655c8a91157a568c51d49a386ce2a624d0d4d32669266e25789998dd20f424cbc80d2c99265639993289327151410e49918982148a4c7cd1116c20d2c662498d8d861afc2b8498b88aa13b2252c4a526e5261e2178986931317fc35c498788622b224c1c46f248925fe0118180925b0efc496497d82921f424bbc1f103ea1f44656930892eb0d3c5a5497383d207d447d81ae92e307ac0fd812492db1ad437a4969ab7241e20aac6d10aee0552253c4a707a125963ba8f7692c332f41a78b5092bf16c46b9495b848e003c33f833b116215c24abc4af094614724a7c35129f11476113851c92971cdc39686f49293127c9b94947830207fa4a2d4c503f1250e3948364834f09c49eb4199834e066443f494180ae1674751493d833606a40ff493b827600b249cc931068924de22a84ea9267203427349318e5e1cf432f492f8e721a1c319492daab20c722a4c0630a911fc6aa695b30fe124ae683834b198124a61c5838f2365249e1688bfe924b203427649238b02555a490d063234a0fbc8d1491fa34a246654d91ac82ef05dc0a4491383d2507a47dc15b02be1f42476c21701e207fa471c5150d15237e2bb895291bb01bc03581fe91ab439c872846921d52346a699394919b03f499240bf817e07fa1dcc6fd077123061aa88fa917b0f941f185ff09d522e616396bc80db15f411a4001800201b221dc001087522c60008be4914b000495a48a380023e7a068c00101a121fe00096888cfb000433e487d80024fca422c001251d210e00094fa8e8f000472b467f800219fa3a1c00111b91cce00094d680cb0004032471780024cba36fc0010dbd1b8600092d0826f000409b46b980021d1a0ffc00103fd1a2e3a5928885f706cc37e82fa874b081c1d293668a6b15dc29a869483871234abf412d825a070c0ac466f80d209d49e742e585ca531a332c7b710ca1f4a2eac5590bc9102e01a840a8b970424ac440dd806a2112000c0dd1f3200022b6c42b184514d6958887e8a6309cc79b44d1864219ca240c6f32ac910f626084c306c90d6e01d840a854b10b469b41ed82da0d6a06ec1ed054a037479342a581ba0fac79740dd879207b406e83eb1e5e07b406e82a507d60f2c6e742a58ada07b406e83f307d60a946d68e0e854b15b421e854d054910f670e856d03da03741f983eb090210f42338fa31f1a1344098866b0cca20c441487bf10fa375475c8e7906123c42240c475087b51c470741eda8c210f206ecf271c3a03747b986471da9037606e83cb1b91037670e80dd03da39cc2bc85c103fb54c443541ed8a623934240807703fa07b41558ed51c12047408381c514bd14c6aa185cb0a6a14c42ea83e107923c9a2e5c3eb0e861ccc2e545d58e861ccc2ea83eb0b97172c79745d58ada17dc79387430e66172e1e486608adb10f4240c48107ee0fc47b944819f060fac7ce443d8a6214d4981843d07ee0ff4707443d9c420fe47ce438181e64f4c20f4367841a1c04b2d816b048e16dcae481c8864f175446c80470cbe172c48143258d66572a191c42507010b9629b836685c71a7434c857084474cb42ef95fd11b1087e21e953a8257062c421407189025602030c12b11da04ac10f801f01be01c40308377045e278c4e08943042206cc1118a290c5222249968a2d0eae4eac3ff88030fce078c1718323069a05ac172918e864708ac191832729d2454c172c35f12310b8e4f188b906a20c9210fc01f05a2278a095c071043e007c09582d100c21b844d68629265a277c3a58929040a009400b80d70e2e5a82095c025002e22f406b851711a25a842588751119a1814a8c88a3100a04acab9421f80e2087c17188e30e9a234445e866f119a1ff4440860b15390b8e171876311a2018431488bd119a197c28b82070dfa51ba171c8d10ea2237c345850b0ffa2204a1582e2843f01c4030821f0c52007c06f822904561784330828326a219743a4876300ee02841a486050ada1ae4a1f82e513a91ae621886b90f5226da10fc8a5086624ec4ec821f13752296452801f127627640668ef8914b007c30e8ef50c164efc4944071918224744b7807112a2087c4a648a187fa46b2095c3490255032e21880ca87231d34305891284471d6c00f8433019a3bc2067c60b10f5018606780610446109c4964223819e0184111842713e1088e0678061084e033c00f89c505a219bc40187a5262e26c210fc8a728aa200a095c5e126a1033e45e88d111da2354030842311be131c25d84c5043d032e28593ae80c3247c460891f11da235445e88d10722088c46688bd03661d44458801f045208acaf696a10a2e181445293eb10e655dc45080cf01960acc40e8e012216484c030812b0a91247e00f891f05a226b400f82d11252278c11595ed0a2e0334a6082b320b9247e48f8223804a15ac1f295ed124208bc114822b045a419c8ac917b2326444c8dd80a9007208cc1c685f10f6a4aac111919b26a20c841e3818d2361088e13e830b061a471c86191cb0af2088a490c22f045208ac116827f0616419c8ac917b2326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214669867b003135ae308822f0c1e26341bc86550cae19fca3c89030b560d12042c12105464ec44a68611003a08bc307898d0c0a16941bc808b012a51e445a85c30d721d2447080ed118a0f4c6b589b31aea2a446bb8539010a213437e8817183251245fc4d759aea30aa6bbcb391aea108c0738c189aeb31441a88b129ad701dc1e58d57913626cc54892090a4612bc517920518172ce421189ed074d2cee1e28120929b0074198832f0c2208bc307898d137516962d293e68e1f1d2c387447d89de11f44924907ac3e241a0a1c14311b516fe33585be803b00742f0894c950b48241fc9074929b00749f2801d004a25341559616942b50640e4969692eb0d441a68b3a8e331c644ba494da7ce007248ecc431816309200ec01d28ae355a00ec91d101200746ab8d6b19162a145068a911452035406980c7123a0154427879f275a009444a8217079e0f0c4a68a14803b35fc6ab82a1123a20246b580d501a616dc01283c91aee36046ba8087003a05c41e789e29aeb15ac00f92f91ae9360644d89b31b022a440c09335185e302435695789aef35dc48e4d81981e30acb2d8c509aff0ab46ab4d7d828607fa6bbc3c31d2135d68bf891f0566456a6abcd57024135ce14a93b09ad7177448e4d57879e247256fd4d315bd334e3af86f4923b1974156891c8f8b015c2ce87c4923b197409080770c0a247401295ef07960f14aa58e91113626cc54892090a4612bc5178cd313da0e9c6154cd388461d5248ec65d0c0a1d7c012891d0cc12ec65b28cda923b24741714025804a355c5d88cd30bc24f9404f968c976300946b986f3098e0d92012cd6b27ca35cc3798365004a0d242618c2b172235bc5d88c0f18a659246284d739ad619726b7c5130a2e35926b6cb912ae6081c28b945e9ad70ab46abd3e71aae04840d684c506c9355eaf78d569ab3081c1d34d57a7ce355a5a0cb7916962d0437e83a78ea20e9a6abc365098200946a8c34919b730ac5c88b13187e58ec6294caf8dfa32ba65dccdb06ce36225dbc80d0d0d240650486b8804b00942d289008eab4cfc29d8851109e1e644408bb7032605ac65d8cbd19561d54a8c4bb796a22cf43a7951892ab533c99a49018242027c012c0251202563c4aa85b70a6e0d2426184b9299e4cd46178a85184e2ce46304b31a48e48f446a49019202503a4aac4cb004924060d68025804a0d92454d5cf0a3d1d76285850d172d0606586950715e905be285850d179502163a7939b2be100962ee865d281a1d7c2ee8661012a01dc32e80250692130429b85230c220e743148029010a142c2828d14810b108c91a40299a1233fc5a28bbd0e9e0652012c3490bba1974376940d0bba1d7c33084c1096e18a432e8611116a01dc0458095079602140f2816f00320094014969114a226820b7c5370a4605bc3ae8423246a5344285850d288e2eda0b7c1810eba08540b741818a16141469d40858ebe4cfc21186610c5225543308611030218a43a288b50eba0854023808529a605be9c58851186a1e640b794df16610216454808483031d140fa818112fe00a44804d4785c20daa6a2d02d031643e26a1c5dd0cb9024e04986b89a83091c007806928d62372669c21b0d6e1d8c25d84b312c6334c138827327ca504409094712b35334e123800f270a4f3c45a871694270bac47348fd91fa085c5094cc581820f8a091d47902460d1c076822f05d600b20bbc473091205da660d023203a0fb480d4cb7841e318265ace9d07a132be0d98d94995b057c0ad802c98f3407c339900c85c7189431382e30b89312e007871686ff0dfc11b49418aee2502624d2352642421a60ac45509d103160f780c511a52a462858a9097ff0de4469802d03fe050c1a34085805a3e940424be588aa36925ebc0231f4917662ec9052979f0ec47484bc18e9e4e725d8cc3f266a30925bac75f140a00642c486f496cb2c4c615834b181d2ce661184231855251e1fc83eb210501960328946964b30ac6288c1d156a2e4256fcc4d0a022e4256dcc59163230c46228c4b0a970d442a54a9d80360eea54dc87d0d452a4628b8b90950303cc1dd4a5189da13bc2399328945f2c3c6118c3b2cbe30d2516c16d039128ae3158e9e92032404016873311e128a65ca8b83069a2e1a513c5792b0d0bde1a282f7068d288e2af83ba943f0fb484a4a1b8af200d4aca4a1791a605c41b24a15912a23e40b8899c825700cc09549d386ca274c4dd4a1391da4e12508c3e51eed283e1bc8571131a19fcb17490da0ee2432506cc1518620d3462c4a0b85fa0c241a14a098b4e1b1a4f1c21713c64d72503cd492892328a501c34313fe1cbc39e92a0940315f463c49ff931a0d0a4fdc98d280127de0b5956929d127ce91d93cb21c5198e0fa8663059d27c61e7891293df52d496049e783d607dc0d7496f93ce09fa0eac1d50a3d258e04593f6923b25344b789630f2a24724f6cc1d0dfa314a4f5c0ef01da278c48949e98cfe0c724f3c5ab1089278e0af88f893bf0b1c13f49dd85ea0c2c0a449d9877e0ae439949d78d8a23024eac15d0059274e39b8603131927460bf81fe92ff006c4bf49cd8cfa4ca245ac72d1169271e23a957e938b0d544e1ce1307a127064c686b8937f0dec16592bd00d626c24dec06b04cd26ee6b58344937318ac158801f06f61d7c35a86b88adb) (ReplayFast.packedGroup 6 0x6681282ad003107662ce835a8393184400e8061120623642da40298a4616a46244019803a00a43af85dd0cc2130422d86292d220f2c00c84c51aa2148c3ae8c488053007400c83cf140a00a41b2845b00c201049a18a1705ed00a6161801d07964094307845b03b20f94490801906ca0f3c45a8a050692184403b8061061a0bd403380a3002a00a43118763097650840238025145623c4394845f02ce07bc27684f10c961adc1688b090392301235bcb87161a0334b33464b94ee293453584f71465188e014801d00320d941e78a0505ea019c051802f06160c341e590250c1e116c0ec83e50bb20c7c1e283490c0a01dc2d6c89b046626cc51787b51522302c913812721c6110e7ab91de8053006417a830b061a07641b2831f069201dc25984af00510b0e00e83cb204a183c22d81d907ca0f3c50288b502160a8c9d081f10c45076600c8365063e00741e783c507960d24812860500ee18a4a319325119a508433080a301b21d2401f830d05ea26cc54880e7095e076422185ad19660b0c9988b868b5b04342188d6c81cf26cc548852319b6050c21880e683b346940ec84499c62418a0ecc89b088610c45a085ad116e07640b6844917c516b65e28d2b294a33a2221c89b08862d044d68ab888874cd422145a5a99e35bc2888bf288872a8455f879514a506c629191a9270603d6a678d6f17b500661e59025055200741e78a05204a184403080f519a61a6400c40f5888603d41e790250c2218140d8844309aa225407a801d079e2814812861100c21d8ca1080470c4e595a0d8c4d51aea225445a801d00c21d746248523090e22a4244831d03620b841768921008e1d244d980e71b0a05a429dc2d1170d110e00e845b204a3e94a3180a3005e0f1499281f5079e281431c853b068a22548928443046e1edc432920b0b821f4c2ce915c8a77007422d90251f4a518c051802f079e03d49eb85950a7644948cb920b0b32481229dc6290cc21d24a1083d30c0a35d400e889b0eba14ec21883fe8a7735d4073c9b314d2039c53540f5a04a18ac07a82a3059503d61e790250c1e0f1446688b50c2226e429d93a103ea183c31580f5003a018426a889504be1b74481453b8546409222dc013263d0bc649c920882eb5a2c43f87350cbd048e8d49087021a48d2012c025184902168d79191222222fc85f402594de0b445fe401d803a086c25984bb12c60214a10865d0c5216b4012888f02410096042865d055a00740429421013e544c32e8ec30c4a131c2628985159e048c012889509a9048e00e808528421adc10d8627013e4e1404a8a0512c6048a042c01d0436258c25d84c7098a1adca8985e10b92174c22d83cf270a0494090946b2c5a03b476f940d0c964d340ba86252d2213bc01295fb18b655840424175803a192c498862505e20d1a042c2a7063901560338bfe803b007404286bb00aa16940ba853b139e27fc090962d068e130474e888e93ff05d429d82ad003a021435d875f00aa1694330947914560d1a29dc65d02eb1774042c53b042e00740ba808500aa169415682a10cba24c49d883471a824f3a29dc085055a14ea4a3cf531f7619ca337cd2b1a521d2c337453b8b4a021415093b10cba007449880550a7658b41a393cf28c60d0c1a480c70f2f2ce44d9453b810a0ab48124085810a04820d3c9ff04560cfa042c085034e1844307801d00aa14ec11581ad26b114ee0d689fa834f021400e963f00aa543c0d69400810b58fc04282a90cb90216b1f80550b4a0074042865d1d1e51e450288b506860d1c0d38bcf0a751c5e57f8b408a7f00b447388c487ff0ffc3cb853e8a770de40d387170e92165403b83cb0a76188e45484ed15be312229dc3490c0a0c7c1e9830b061a226c01484af1d1a188c29d875d0cde0e0c5c888030a2e2074503466f913619bc5a5453b9136251c29d884f102a0ffa311c62307f2414c84490471bea418a311c89b0c46251e5a0866f070628543fe816d110235e4a8c8cf88cdf346463f8d2919d2340c5e28d2b0d5605b41bb8cae8c47108c99a8ce31a121e545de40298a4600a40a185a9a99e35bc5c84143a3ea43e493c9143025e00ec7c4402999b6108c4aa8028810f251c6244085ac7e4ec4151865c80ab01540428d4280ab007402a822f05d6021a03ac46b248501ce83191a507f646b202ac0550b4a3a4400e8629010a1974498807502863a746b980730b5235fc3374381982e2e1c27a8c3082870d140f3838080eb0cbc19889ba80ab169411782e1010a19bc06380d501a600744698d77269a24c41a2824705d6236c12e8d6b0286239c03a82ed0ba623642b889b311362a4459c8d7500aa213498088171832108c6c2862328920a2c1e986029b0b2c245c084f517f130665878c1909ea2e2259cca911ada4cd459c8d81982e2adc5c34d6d972230ac60e81b31ad924e690283f72419050e069822f01aa234c1bc8143127135de337822f003a0cbc6b58d7705d6236c1e196b69aff174c1784d77803a0cbc19980d3045e035408d811912c62ffa6b5c0850cb92cee00d82648cdf0bd4042822f003a51e409089310cba0d14337806927620a4c04a88e0929b310c61283511621021615680848cf7195432b85ab141d050e117811b023201a40a181fe810b021459d8e90810b57bc308801d045e183c4c6894d1ad6)) (q (ReplayFast.packedGroup 6 0x1a40518119023608ac46d82cd01a2051a166c019007a01a40518359028f0a8416640418796010202fc147099901565788d8708563532020c01910ee0074045811b0232010402a88d517ce236c003813680ab0c2c020c01910ee046408d808b003a031c462804100aa017c5f392f3112a236c15682f12a6a0a9c15c88ed063a121c59c405f80320a8440f40558082006443b88c50116007401e805501a60d6c5f386c311b64f5c02d4055808221dc0458019007a034c1ad82a100bd01061b28877003204641bc811b003a23145f3803d01a6285c0ff83c50116236c562862d198a23b439988f505420c2418685930082246c38380550e7a274a383c95f27ae3a7c38386b892371d9425d854300ea320a020c041276e257c49748f5855a0062476c13f1af9231643b808b118a235600c80d3023200f41509197112a0d6c39e86c3257a4f5c02d88db12d623d41a88950918b0d941bc88770032034c08c811b0116007401e807705ea0ab44628a1711b62b1448f9303078a18b2462c22b0fca25ac4b388f512ba23b44a848a1901a1ae243bc019007a396405140759662235423780749087396c2b38876903f0b347e447a9a0c622848d447558bf626222e1c5c327051c8e61f8c41086a29ba2e1c4d718250fce84283f3245116b66e88431085e29d229fc84313610cae20d8419298a07a40fa832a84530fec1f69092836353141f2401987960062061cc1705a62fe2033ca91136501064a18c0a80531c8ca1940198b5a14fc04583c5005206c4020822900ce00648b594790186225418b84c5079e13042e285230e7607e445545ad80523dda29fc53f078a00a40d8801914560254601453f805201ca1ffc379138106c601483c5032b3ddc1ff82ae812b53144b24029832a06c400c8be7078a019c74780290bee2b3c4c28e41113e025440f891b0b8a252c26084b70e76148ca278fa509d6008c99443ff9a061dd204ac019032a00a42fb8acf130a226c1e98605012a2f3c6ba842f0eb21d741ff4095832a06c41e28019005217dc5678985113651e4302806700ee26cc6258d5715221ceca628bab0b8610bc3aa4029812a13142608028812b019c26a801903622f9c0ca808b012a552c72082a30a7e231402d835b00be09920d8c1950032019c49085f7159e025474789850b5a0f3c26085f727fa148c0d8894b0d1a2e6427585688b5b065400c8067124217dc5678985232e2f3c6ba842f234906560ca806708b60f1400c8c03298a3e9426a86050b5a13042628c4b0a46203c5488c488b5b2dac95493c1179e1d4c1a8880f14d6305c3d48b86832b24842fb8067232e018400c8e41113e184c40f8581235e46ac36885ad09824ce40ca45ad979e31645ca850594ee508c6174067878a35ac033850506b20d2426084c5003201dc72082a3266600a40c0939f1a3a4dfa282c06706161bb42608195898a06c20a1cd172989019e184806681cf141491a4067878a35ac18580191a522f9c0339479012a0d941a4807701ce4f7c25984bb130a03c447382eb1c824f5c1a386a525e6320c59c8a2f0a262bfc296861b185e30c460b87532c89039e00c806728f20f141b2831f06920c3417a80e70e76531439e8e9f1375039e07381f913662a440a18473225e33e491991df2476438c0988f8881cf148c0fc8143299e336a033cd29078a006460194c500ce259407140679a520f1400c8c03298a116c7d2860506ca35449e08b6b032a0f3c18f834900ee0c3417a889f00ce00bc07384b3097600ac99489ff13e5039e2ec8c03298a039c25785ac81cf4f0432080e69ad7038c7bb8d0312c9354601f82f900cd34a61848365063e0c3417a830b20c6444401c837e90b71d4c42d46078c0e1ae2476c75b11d926e614a89b897c71aec1ad40c3848a2f8c0618601131a0d6a5f1c24517c60bf4505833f0d864f5a5e7cb15179e30b268cd19f233618f48ce4d03a98a36a267cc0390076411a65fd0c308de472a033c0671805242639e87390d0e23da1bfcc67235e44448c8837f217d019e0ca845b0146242439e80668bab15842ea4a37946e30c2657cc25267e30fa51bc2d3180d233e51b88ce97cf02445f34c7fa66a53e20c0c117175622640c092f2945701045158c02854b10d41524c5b95664e545694c4b9726315c6278795183d306647b841e981718cc1674bffa0c600dc85f4be39f924edc16686dd0c652ce662b8b3918592f3e1a88c5496974e444744b3998822c54b388c5495ff0b4c9798c07180a2c24b388bfc94574d0c9bf4a158fca13324ffc9ff101e191c65f49ff93fe04348238a0782a62e4a4ffcaf114be59c455d49cf86a22c3a166d52700d2549407882cc9373097c2b849ad970e1e5460b493986821afc3514239825e08e244fc567113d065600a9336830306540c08b18921f3a742d986e8921719fc1a048118af22042095c46d025523b61a895e8918b03b446244ed8e9613b2472c091121d23862868d6e825b00dc09641e18eae078246bd51f12151f5e2ab87d6918f1b1446348bf8122239245bc09111ad223e10492f682e70dec476408d82e6023235bc4d708f6155c1f380230ab2118a328c09b011e027c030802c8c97091c6254623840636f211cc38d047113b61a79638815b0894056445f8a1a19421add61f11c10bde23b9560858745848af83ef20b5) (q (ReplayFast.packedGroup 6 0xd540a2884491bb091c007821d04ca23740a2c14527fd2ce68d294f916721c7a5c7c2b5157d2e1622491a892fb0b240f881f512f92d465ad8a4b16a207745be4b5f942a2b445af8d0f1ac20b5c5694b5faa222d7a568cd3515a234340ee8d5c96bf2d1c68f8b5e8f370b2c45b82c90e7a1ce43e8813b0f352b266228c3f188229bc612952117152b1e3e892bc817b02f47d2471f8e3e2b1c2128ac8970710c4217939515751906320874f0eb2362a48bc0f7122d01ae035841e96734e5421784230a1a2f4a42dcb9114e6313c600885b18a11ace6678cdd0d6635ea598c45d26522f5cad44b058866362a3e6c66b0f990726720955703912ae691683ef21112ade5ee8bbf14ae07745e642a5899a26ac5bf83af054928d639696ac945359d46554a159a2a35a469d81dd15b1283e6128c411716508c5374a0dacd25432289c5130a222e5a27cc5110a2613e45f6418198ea06024f4c4f90a262faa272ca1506c905160a284e48e832e0c5c68b8f03962e121c0ca6f019a0e02049c7370e7a1d0404949e78bee36922ffc5ff25f113be00e8b8b14de30fc622943d1835072640684ee817f072426580be8adb2e1c0668a6a817f072426380bf050e07242b6801d140a4f744f3895d141a322c5148a91086203342618523212d279e51a865c8adb0ab42b649899a1e330c1a68d628adb02fc32e4175819a2ada0afd155031a4682073c219274d02fe05f82a90392039c1f9815b898e130c29140e7854e02fe13f81c9017e05840ad815f0ada039c276860f0cae160432a801d00c2131c2e48523141e21dc4ae8a29191603342868431212d039e00e81c9017e4fec15681a1032e05d205fc1c91226279c96080e709da195c32a801d00c2172426180bf120513b61578da91eed039e15681c912264b0413f893127ba007448984c709860f0c2768523264a0094178898501ce322a276c913003a131c1e19325130a466c8d891c92226430c80280592d9d02fe58289e8817702ec05f43819716310c60d8ab5184907260e484c509da18441c08287131207243b1801d00c2281402395ff112904ae368857702552a761a78caa93130e040e487631312135433086270c525a442598a9d07a126261c081c90ec6007433086270c5212cc6c883d09217295c568850315b113b632e83818bc217741c081c91312160432a87630b9222541bc801d00c2183c481898d12150e062ee81c91312160432a8763003a01842e48ab909763c2458291970c1e240c33e838103a60184507802518c629ac53b8a3314f2299c10684ec960b19544d84ab9855a26262ee8988942f118438e49898bc226240e48763003a018450b49c1819a2aa24c4d16b0bc2262455c858703921d8c00e80611382225255cc1c90ec60074030827f1312285e44a85d3138324c450b865e931307243b1865f2586189497c81368ebb331c1a58d128d070d3c1a88cb08857041c81041c9885607243af801d00c20b8c330442b8bba07221c0c2a3257d072600e806115720e0414388950d06183c308898d068a0d040fa82ed2582072448188d9073e0ec433087491aea226c3ae938b109a205c497842b17d227048d246838cba0e0655c801d00c2178444a83810b92174c32a86570c1e240c507898d07fe1a0c4f743819572007444a8d75078624c41a2834103ea0b849609325125e10ac8d289c10702262257ed0430212430a55ccab9160a2bf451ac2a914692c1600e85e115fa074c43b84f115092bfe5398a4d14f21e545344afd855a2ae655c865c83fb07f43e94ac594d629cc5e88a789573178400e919705e213c4542920502224052542cbbb14d51fe63fc8bad15f60d3c5e44a358c72482c8928579146a38cc11b40c583ea031251ac7b710ca17042ce915a945f02f40ff4a2b886203aa50cc4890a45285e1a082ed11b127fe29184ea93b3084c1048a30849f093c5a449d590fe035a4e9c2450b25273e4c48a32924f249c61349c193120d4430149b190fa18c214bc29701ad262658682d11611180e61782d118090a5e05c82970c0515b631588d6885724bc2b6842b139e30ea4c2d68715fa29ca09bd20d22ae481207fc0ff026d25ae1fa921092cf1d34439495d943229da4acd405111d254620f80fb279d074e83081d3233524be5198a7706a229aa2c8c5ab0b21070600d81c111b9246e4c6834091eb58bc40448d58b061792462c16313a922ae46e93ce9143187451a4877950a481240fc8f708311e8e243852287e70fcc455471f88661e8a34bc6970862577a34bcb0515710fce34b924507f6421a043c08707e63122383c42508662b02361c543114214821adc29513190b36458802080ab01541668aed085a3522166c429086a2b320c0c71f17b5046e230807482333e1c89740d199f208da051c7651161022e20e937280d34bcc0a98c8280330f3c00c404188aa13ba00cc8770146022c0348041098a130400c801d17ce236c08c811b0302034444d801d018e2ec444c94cf27160a844278fc90f3e4bcc67081cf190506061a48019003a01dc1508fc90301028e1e588770032034c01e808b0082028c5f184c1098a148c5d88bf72351028e185834910ee006402084c50116130425b86ed054e028a0a3c80d09d5028e06981190236031c15c80a311b627646098116814715bc4ac8995182501a60208019007a) (ReplayFast.packedGroup 6 0x174abf94710b1602a430985f905ea17d444f8e41270216f41b28379073a010c00a801100c21f5c472939f12be07c44588765077a1b0c2598a5116620f7c9e0802b09f219e42ec86910df7203c62b46798b1a49bc23690f8880b0d7c20245f3a4c2450c8c39279047643e22a4d007021241a2202c05d2afe162c1ce80430506091c00880a906920d543098e41113e17e413488e5273e07c417a8405113e39042de800f0b160e74021801528e255fc03083bd0a92249423183df87be2f6c27c84f3a39a431c23691d4880b39042c5889f11ca07c430985f9273e16f4007839d00860054a38957f00c218141de8549124a118c2028ad106a6285455b86fb2552140c5f68d59141e1c1c68844058c0a101427984f90bb21a4450445d9a07649748a78679250513ce2c68691011213cc0ee815308d243e22c6d0ff24e611ac93c45498c2617d49c088a90a86148425989cd039107765308bc917ea07745ea4405935a2d4495489e9179632f40a989f687bf0f7c20244f3a056450492884a924e1072e5578ae1153e072c573441584a623a2202d005222646c48e291932376419c8e1803500b23dd21efd1cb238a11a48e140a98a9a017602e80a9058709f4613411380c2227caab881f0e3d02a602e81ad00ba316c02e80190226261c08180a9011e027c1618c4917090b0e02e801902060e52089c05d035a01744c380a9003209c431a84f3055a021a054c05d18b601740d68987270216342f9889f00ba027c0308887003209c4047809b05862f942ec81130546312420a8405003209c42ec810301361d1404f899303fe0f7c257848908e6418c8bc8bff1252089405491a1003209c48aa835500ca04a40318dfb1efd0f7e4c9841500c20c2c5ff83df09663224494906322f202a485f91a7222245548d081310a910f7e266851b07be232a2ecd49509e50b0e156805d0032261c161810312410b0e02e801904e2261c9c0858d0ae6221c158830b1242176467c82350f6a4aac63182c3157216742cc4c6385863f149104a09935a022467d92a9074e34b46838bc927e2348a4c3c05d18b60c2c02e81ad003209c415182cb055a026c047889f1c82027c030888700ee0d241aa830d130e12ec2578a090e3e106420f80f70bee2f940fa891707ce11444ee49878596318c8d2898709661b1c4908b850a86148426e80070d71261e2919383130d31d648b841e941306b404f8077069228248d24c63a51a0ad49f786910e964a343c5864925521ab40b592c497db2fb456c487985262eb2279c87909e5316e0d683610031105e48b8417083531260308ec5082d309e0d68018813f027c5fbc09d00312826946878b1a4e5354b194887878a017232dc1452d650ad615a888680bb503402e41b7825e196a02ec05d036e1bcc25d85811c82227caab9381080e0ab403084b306aa282400386c3010d2fb61d38ab28c3b300c5fe8c41171629bc612861d0866081443d4be983d2151a5f3c42505a633fa5edc70715aa109c69c4b39822204347ed41b7855a06da331c5011b05169eaab8523010d06de090805d036e0f0c2c0834900c2227caab881f16710cae6d4832a836f06dc02e86f30b02130c5ed931d26c6586460183650b4e198a5edc1b7095e130c02e83c30de60d2413980610b0216dc010889f2aae1f5c40f871f17b506de02e86f3080e0d7c0db4bbb80ea4fba5c7c89f14120b320dbc05d07861bcc2c084cd036e09cc13c82a306920d5418580511776349c946878b0c924fbc7858367171d06de030858106de4c74b0c8c0306ca06dc331c2cb0cc60a7c1a382f905d6014446b4bdb9a4e4a34b198cb70f152f5e96f912e908b21141414bd19fd204347e94bbb916e05e45d6c7d105912e7e1d883d097072bd45c883e917192de662c8c510a1e2e525afc0cd1701283e8e29097020e40b2327c7530c9d25de5ca80cd14ed017602e84c7061a01747208977113e0a8c15682a900ba2d7c141830b05ea2de460184c5096612ec56d8a0f18264e0c70c892096f30b2416581f50e7a13145cf4b5f91ba0a8c9cf95a700b92a066e58cd493d31c0466f82d7153d0d4e1a98b60935b362c69882d715e525de10d896307a212cc540812491bb05141e846078a86181a045c08b07a121e63ba92d680bb0a8c02e43b7876e3ff238bd1a50e2e4072253c8dd180505160a28e9c80bb0ab402e418198ea27a40c043b7a27656fc8a543b599762de202ec12100b90a9643c861d17f50176186805d00c218141a482a905ea0c2c0288b83135a0d7c141836106aa087412384cd001e0f44253849f075e0edc1da8e130a4601d44bb82a503fe11545af49ad8c0a26b25c1c349234a2e0c1af8361099a0f4424f8c13054903ee20d841901f631c25c1cac91c5e2b14625843518a62e4461589ed072650ca4e2cd270f164a34ad18648935b2b1462582d7101e26b4615499b893e118246ec90f11b9141e99f85090a0e2f2a4c3c4491706316c2198d608e3f261c38f48dd916e1584374405d861a0aa402e4717820e42120a2c3551c25032e44d871680bb0c2c17a8e411336017460189c50505017672084c309823f9c3028349019605142398cb506aa384c134892900a646bc85f9063222204cc3da917923c201720a2c145092d032e44d8283158a16b462589b310b622840658bfa828b0874123800f11ba)))) (q (q (ReplayFast.packedGroup 6 0x30ea1ffc9cf04be0434213966717110e065c58025070108e600c8239004a273c12f86030d2614ec5c0425f949a29e4b1d8a6a82931214000c05d00320ab415182a90c0a018418582f5061a014424b80010c564e8456381f103ea05241ff82a300ba4afc9d080f912be0d9412f89030d02116408584cc8003125c186830b00ba0064156860500020ffe262842a8003125c18682f506160174307861100320ab4302806106ca0de44c6800107fe1b8432b86550cfa01d40128b848dc30064215876311ba13921ffc2ad0c0a0184023842a80030184308860f131a0de429185210ec6011c2b08703132e1b8434383ff07a2136c4fa89930001011e3b1861112061724023449789820c34185801906920ab4584849709762b0c2278663141e2b12561c30d06162c2424b8439095e12ec02e801906920ab4030890316622b144c28ac3141d2c26030805d0c22183c1b2898d061a0bd4584856109760752584c06100ba00644818b09166317245cf4b0980ba018448185c90c222364a10801906920ab456289850e2d05d65e58abf19de05d4695466f91362f041d3866e95d71c7c9024ae5877a106a569c48b2afd296e2e882550501289e00c8895221e454c8ce900103a6289a27dc4fb14b50cde19b91c495970f3c05f4ab984e25a146d189c295672a4455c8b968cc7198ca698bf309fe2faa552c48b07a127e64fc80be92bb0ce40ff454994ce29bc5398a6b14f229dc4ae86ad042a3c62215c52315fe10ac07a854909dd10ae289842a818313ac49b84e70182518c1f2442b88564e0a459caa515a62acc4598ad88b4b169407a4ac195822b4c2138d369583108c2188ac083772b9455e8af3155a06ec5654ad195d62bcc4598aac95872de45c18a91157314346294a2f820e41220eac51f03aa2eda507ca0f0a9328bc2a44ab7940a22d40858ab682271604166811306f6300c76c46b58c22183c2ee86b519a51b6e50a94c489cb0d9436d84e4956f0f4474e80be955f5344580400b8efe002c04049d98af237aa07fc68d01fe0592254d253205a450c2549274925727644954aa39cb23122331c50d0cc508a61fb8228950b0d645f149fd8122302a320c5370c811f5e04887d6927708bc49d480d80c200744fe447d901a11f24abc1ef12ad1f1631f87c494f72dd432e495b845e256a30cd215205a49e493a9253212e450c01886d10afe4c9a30bc6170c321eca528c5d10ae103164c680c48b6b17441e285b48b6717441e885b305050c4634883109387270c14149d986a22a8a1d8c2ed076115064ec8540933711e44cd442b8856421a482cbcf1aea24144d38c22942b0f1450a45b584e216d2517c111021a3f7a50ac3c305110d3e6288c0f069e2c4a504c9e712fe15a24ecc20f13b1279e4f38a2f0ad127de12891da8d7f158435f962e919318cc95e40c5818a23224f4c2d51541273653d828081271cbc04949c5a69e175445b48a1980635d45e7892f086a22844c3cb09180a0d445fd49298d224f021d8c98d0ae223dc2e88259076216d2109c2132be51dbe3b7947b2882522c39b873d0bf2176c1ff48e987920f2c14448e5975e2f7c1a68bbe91a7263446448b1a11e428482b84a91fbd221e6fb80cd0ff1216e12c82808edf51ec1288293053e09fc1a2809b11a51a4e066904920ba427482a8fdd02a61a4c06e46638a2e198a383ca610d22298a378c41908361cc45f444058866109c6a643db880a0f6c5e546e594c2054c524458d8b1a11bc23490f68a0f0b5cb3241b795fe336c2838a0e8153028c62d835906c202a402e858b0e0e1bc4372876f002a013c2de8613113e17e445882f3001e3af46d98ed31c5a3974764838d016206da383c0a306b20d84030805d0b161c1c601476f887a0e72383c6131c82227c3eb94a711c91876011814908a20f9a24ec1f117ca106a051c05d0792028a226ccbf238903ee20e8e9d01f50cde83491d1222a401c2e591b4847340148d88059238e430c8e591bb20ce444c8c98577047107067f49043219243042e590a882f3091c007856102f2265c0e0826883bb077421984271a9507765778425159507260e48433084e34fa0e4cadd084a2b0a051c0a309860722051c05d0b16184c2fc85bd03ba0d941bc80190392119c054844d180612141de84750976044c05190c3200a45ec8dd91c3238a0cdc19980330d0a02c43b79192889b162c30985f927020de416583370976028a202c5010a2e34920eec2a903b90c46355816d062212720eec1dd054a01721f7d1c107de41ba1efc71f1db107760e484bb03b90f6e27f8bc283bb091c007805d0b16077419b80a38146184a0eec1c900ba09ac0ee80a9055a091c2338061090a11d41ef871f138a471c8619067222647148e18579038a0f6a1efce130b16227c2de881e83bb017411e81dd04a20a961e5828283bb01740ee83cb2d6507760ee84bb03910776129825500ba07241cd837b00ba162c44f861327021d9447288e9116207c40fa86c7089a27720e4c1c906ae0724202805d0b160e7400880610c0a0d243098e4104ce1f5c30e8c030a260ef42638c4b150a216c0898ea505490726202805d0b160e7400a801101520184302834906ca16f49c08e41113e0bd41ef8c0304ca1f9430e93290a2613cc29081c903de07c41a386a515b64ae4af28b17185e58ec0ee43df880a) (ReplayFast.packedGroup 6 0x196123800f098612ec10e84af008e0aa400080410546018418e80650bee3904010806705124e7c047809b04d22f941758339122e07fa033c5f707c20f9401081bf00e20a22032c2a9008e000447482ad010e0aa402384bb00022854032841908361ce40f888a880cb0aa402384c30976000447482a9008e0c74123800f00821d9400082ad00c21c7c9029085234a48ec443876f06764a3416686d1246d011e020830d0145010600085e105460aa403080670512028404d8a05116a010431593a114b62b1c0f881f512060bbc0ae88ce808300042f088b5140a0aa403382810512026c050808f0c220ab4302806100820e7403294210ec6011c30a8629143a5a1417686dd119e079c18e85470d1213c48d28889232e01d42138099235602a410880c11a9e073467940c186a21d5c3668b3f2c3a2d6a054cd09177a341c6718b450dfa1d2c10181b88133418c0668bcc80eb46ac03a8dcb01320d4457981cd1559026652581cd147101d655e8aa1157e1d2cb6b40658082148c00082a90bc2019c144809b0c220e745028281048e0284047860f055a018450a84cd118e09a4b4285611cfe0194220932501ee24b2032c21d001e03fc18e95bb010e02f447640418002178445a82a900ce0a04123800f0512026c050808f0c1e0ab4151806111d2285425d84af043a01040328629264a34f424e8c7503ea279c22884ea80cb091c307861100c201944698259018a07bc48192ef07c101960078061010e2f94032404180020aa42f080670512028425d821d095e285447488b50502026c04780770c1e1844156806109e2121c76f8a1908e6115418e804100e24c941d880d904d2165403a87191bee221c4d74075a40a41d48cb920b16a64492038c247001e02f44ae8065817a0f94011806480cf00042f08611055a0a8c154860500c20d24185835f05ea0c3450288b500ce0ac431592bf27424e7c085949b04aa09c40f8890303aa1a1c49286630be6283ca6586971502021c3fe888108ea26ac4aa959115d9019e18682f500020d542f08611055a0aa40308067284212ec3148a1d157223c4b5983cb12423ecc26b8b8480cf00042f088b5140a0c3417a835f06aa18441568061043a019c48181d50d0e114c03a84cd093e265c0bc96b301360f2c038407580020d7c030806712060c342f08a05116a0bd434384530c2207541aa82ad055211d422789c301360f14038c071289e021a033c00106be226c2f08a0506aa0c2c1a48639055a0aa430286270b6a3f9c32d8067099a148c2d28499066e283c1db89ab04661ee43ec82df12aa2b445a08a5d2ce20ed2033c0010bc20aa450286270b6a0a0c12d824700c2158419387350cb60d544e1835f043a22d41a482ad0c0a119c257839b090a11d449b8a090cc621a469e8a0f0376019c34b89a11346032a033c075134a4cfcb1e806680eb19bc0ba8067a67e0ed2000c06700020a8c03080750786101c37186ef098a044a03ac3cf0792160430785c90cae195405f85910cf6256c9d081f51405019e033809909960062033c0990032019c00082ad0552130c26384b90796068c73a8523063a118403a802b1709026604c8067055a181426184c70151026603382ad0c0a030430282ad0002026403382a3024612ec73a41498a2e21ca04cc067055a181404c80c189821314054cac915fe148c05440998c0a0a8c156800100ce048c25d8099129a24bc5e784b3018239042898433141e150c0a4858b07a21ba460191a48293019c7208001055a0a8c15493810c26555c0a4854d063a11844ad87d7180640141cb818b218505261e884a71241048e625889b15fe074c6ba88a10c8210d42a0939f120a213c16b880f11022e1c28792fa818300041568605112a02660e98aff1466097c25d8a6e80e318a463a406780ce181415482ad000201c418c84c70602183c308806113f6048c0a48099116a0a8c26184b90f460f2c0d4819b1cfe558406093330cc64afc1c08aff0e82021c06682b913cd052626187a315fe074c50794cf1915019e038830100020ab4154860500c2006450288b50246019c023942102161a6c35f814882471a6453d407180020a8c038812305fe0584ac081a313f20f42091c071098e000430782ad0552181418e88b5038202642638061098612e41e5852308c2030403a8663024622ca0e0d345098612e457f852308c2283c275866280e3018400086b5055a006411c82ff140a22d40e08ab7008e01c434341c1803226cc54881c11432283a11cc0010552018435a831d116a281400082a900320ab4302806100ce12ec023942102160bb40a4c263112a289c0e989cf04be0092033c01900ce2bfc0e98a0f1aea148c24284310e2d000600082ad099605220dbc5230c3a2c7a0a4c4c7098606b4291834906ae152408b80a98a26283a000c001061a02a2000c0010bba1304262875f0cc218a415686050a46261400c8349036e13ba000c0010792052403080010b16183c1b2898d05ea0fbc1ce801104721d8ca1084e50c5631c21f7c4bb0473052400c82ad13662a4450781c19466293453b8a6b2ce629ca0a4c0012ada13c4030858b0c1e0d944c682ad055205241ce85230022004c02394210c525a441b294210ac218ac13280190c520d2417a830d0e522cdc0b389f504720e041ff83ef15b6070434886e5084e)) (q (ReplayFast.packedGroup 6 0x6dc0ea8071031e1cecb42805308ea169406591d5200e237c88a418f828a04840808cd908ea155c2d292f9031e0fb48de4071ad6651ac09082ad01a6066c0db81d5028a091c1b08355069201c439d94b70c5901c602e801d020203a4a7c807111a2198c5f883b5031e182c3e741d5828a091c1b083550692017400e810102061cec07494f903aa01c423a85a512aa063cb4a83b50c8658eca7241d5803a53e402e80e90202198c0ea41b7828a04040db8223a22640148e39589236106de08081450346198c1b081030e76169423a807081db5acc0a2822b2c5a51aca0d83550612086c07681250aaa239c0db89dc842f11ec1ce41b799b20f420cdc1210542034c15696b3045658b4a35941b06c20d541a482b12626094c0cd93b7273e00b4317969113ba06dc35086630be6085c8ea90c7222a45f411d91bc842f4c4c00e94f900ba03a43318247020225240eac9a1031e2fc432187ce839b46ac80191112b1246820cdc73905424eda0b9c63f05b9056e07780f314462b3a08fc03312810476251899481ef0acc03184e281db51ac422409d8fca53fc1dd405d813a25c4ac7805d039a12e4263809d0986085c00e810101ee0f24a3580ed01a603541509471073a15542ab8559110607e447e92f92656089cac58181230e4714816927724ea1f148b740ed898655fc1de83c900ba073425c84c7013a085c0c1801d023e03b448984950ee2155c2ac83e52656089c0fc958b0302186207bd58f00ba073425c84cb098e027410b801d01ee034c06a82a705420ab44b1819b05ce23e207bc05d013a085c00e811d096227aa02ec4c300ba0274a35819d042e37940ad957f077a0f241a481cd098e007408081f90346144c657405d82b6067410b809d28d607fc6f28173003a01740e684b90996131caf782a70542066c1b78acf072a07e407b9234833702740c1801d02020f445b4890f03f2066a0e6d3db01da0274b16821712c60d7cb2889e283830b94a5f41bf8186307a0ddc3f524c506a64b78288834749d481692532b12450a0bac1751a1d066e897901d16e645820c7d039229a496cac4928082f3495c81891472b1249ea0baccff085234420b7c9832205058e04984aa82bb134c5f74123867e0d0c2d893848227137c66240ff8afe254a07bd2f30a1a2eaa065d00923ae2ca488b40c5940244642ba91168183596c6668b488153313c3058c52814729d43058a7881371c843874075a80a1c52023c80b0f1d00be00093e500ea000404c8931078616dc25d84c109860d241848c6706ca026c8d294cb008e1a9c3548073269a247c97c85e70c4a0a5c01791112342088411b838b29e501d600080991262174c1e184bb0982130c1b2809b06ca0de4498934d130a0bd44d98075152248d204dd463264a03f40fa93cf13750266000865c80eb0d244d98a911136018423988f30d0e1ae43a480750eea038c06380991b0230aa04cc383267e200c60e8b910f4a4eb203ac06100ea22a44f789b903e24e8203acac519661e5c99f856c80e322f42744065a006042483140478d2e093ca6540218b122a6a000c0010552011c474800106c20082023c0010042178c15480470b12019402e93fd27020a042fa8247001e10ea033cdcb15f50196000802100c2011c2c48222808f000401085e3055a0a8c154806128a60d8448884c1011e026c14086b5129612dc262889f0a4608742d38557010e2e140308be5008e4cac34689370ad1011e18e807108c24e7c5dd4041966a2d12010c047004201042618e74808f0aa4000804711d200041548047142a00842c4804100c239d403284870976019a032c89f2aae207a010c065008e0aa400088e900820ab405482a9055a0004020804711d201941518075273e028c060860500422e142249197124246bc29089230b86052c04c80c5160a2bca062c0c5086634b45fa8cfd0ea22702062ca4915de1c1c55692a912cd026636891aa80430aa415680010082011c4748065054601d49cf80a301822854302928d02060ad404c878b0832107cac8920f25521e342fb80f7113a032c69380210f3212cc144963300ee19440b6818f05d64c32060d3ef170a465c49091af0a42248c26b91ab222216fc8d340bd81324fba051c065008e0aa400088e900820ab405180a98142131cb4f85810b4d028e02082a300ea4e7c03282a90002011c47480a3018a469203ac0750966131c0328047055200044748041055a018444f80bd17b60304065876f01522e144908e191f4a1a3460940cb8fe210cc6fb40a983ba1e2c04c8351015210942138aba818321dc26a8e191f4a1a3438e40bd808e0aa400088e9234a0aa4000804711d2019403a8041240a131c0518a15055a018405e80c1110e1dbc062c0992475030684c908d20aa56e42cd89d8817b12cc1548001008e2734123800f11d2010415680610b02555c043923b0a8602643b78b8e814700041568061240a42148d288870ede4fba04cc2b50d224a3203ac0650552000402389cd048e003c4748041055a169c44f85230aae1604043828907c23e9405e80a100461a340df84cd043a2744add40658552000402389cd098612ec00082a9008e285447482ad05460184032848902c60574033939f18ea040c5c24067808e010400082ad00c22bac38f9085234a48d4443876f1a4e1e2c94693b902dd) (q (ReplayFast.packedGroup 6 0xd240d741f7aa66001a0d7c24703ee07ac1bc82871b6606bc58545918b5623d22c6c6d11d6516268a4927f206649f492c863f03f9160648b841a8ae741b408491c88adf071481c4569820e044484d432986ea0ca22b1c01d00ba2c522a8c65d14e90cb635887a10f3a1f9c42e859f065914ce02c85a329cd13f64858a6309fa2b9a253c359038d0e3601589290df506c602183fb077a4952021c04320b255fc24290a107ee4262021c1bb21320fdc8508043213e04d635b847b073a004c00a8842808704d4826909907ee42840d890a71046010c7f0857d077a424402c8e07061a41f20d8c135209a42641fb90a10a92133c099838d0a4104d684c83f7214206ec24a8493271a429c2aa85570d6e427c17f9071026a0ef484883cb06163f8483e803500b2542c7c487dd03060c7c82f85331d1606c413443ad8f6a1eec3b4886f075a1544457438d8f7621bc33588af090a42820ddc1bb05230a442b480b18ade158c2be829107da557c0248f9524fa12141e592d3077a40bc92a8059016243ec0cb82f38d1a4b82058d02f24aa016401a857d04420e34703921702661ed43b482a1231202c43b38129025e129c8fb849905e64b8c1979170801700ec099953700161ef22b7c29107da0fc493a456385220fb41f892750ac60a442b4c3ed246d158e14883ed0bfa4512148d263168606ec1fb92692abe49b42bd80491ef6158c87a84932afe44fc1e583bd032e40a492785330521158e5a181bb07ee49a4aaf926d0af601247bd848507960ef4abf92d30a461484814924f227e12cc2a284cf00b21524933899501664b822a4cf8f0d3d06ee0dd83fb143d06ee0dd90988a8310a49c244518ade114229dc30f0e85085613385610456155446482608427085429b889b00ba084a27fc6c30a45105e01e841689df12cc4ab44518ac21142116c22d1371076e0ed81688847143c74a89350fee213c302828b0f3e35c415742e38bbe0d84171415d82ba10bc2118bd289cb176c52844e3840608141038a3a89b311a47f844d585020002269d0090212471a12fc05d04bd129e0948131265249c222cd12f0af248da113d0eb0792089c1e58ff6844f43342539107044e413c22c9589054e42c222cc3bd21e1089e22c9109018e01dc11344b18792125a253c11121fd1276158814489370f3c24bc01d01311206a508f6888b30fec87f44558af200d402b961510961edc2198b54857f1d8c15f445389120c3c9fd8045032e1a32228c6bd132d113e4469232889307d41a189bc88831224346442ba69e0dbc48d43df978e141c529430f800e0c3c02e84c707bd0c3e21583df061e07ec0f5825a87bf11041bd830f18061d149fd8dc707bd10ae187873503d60de41e58547271a14cc26281c30ae64fec1b288950856398a187c449061e0f240078247054911261e5800f048e0f2414344418e8a1cd433085e1001e091c1bc83cf0792120405f442b801e0de4080805d2b0e22546dc42c785260b1c39e89df047e241a214c0f104b51036920924d08da43a2204cd75085e2f3a1ffc053051100e601c8c6e87df243490c896b20f10f86288872487b3145c39241a185da1afa0cbc05d0342065c4ea43d584e200621dbc425161d0c9e297818b064d0ed62fa86de876315fc1cdc035046d0c9e96e808285df3acc3e98f692a7625e470540c9a3ca03248ca91f902220bba064d1e501920bbe1e5901281930324891832723fa5624177439785620b721cac1112da5029e41e81e3014e126a0fec57903f90e062bc86651d750cfe2bc833780b2066a193c3c923c9032615491ff054e032483942ef877a47b20ccc19908b50b9604f800085bf245c9e142cd847a225215cc039006a3f5a072c1310066166c3b488290c2e1ecc7b4844507b2039420642b3802627fc1f3402f803a00ba04bc0970fa10a8e10686ab06a23c52067c61b084a033a14bc87b10061e2440e943902290a0602e93e704bf0064090425b80ba0064092425984b21d64ae04259989e1d4c6284255a2c22d3c8b3424f872a38f45c240f78b4603da11dd23924520fc491a4227824200020cdc0352a1103ae00e800080d7384c035826881972a7c55f8af30e02292a060c0c1183a30dc6008819189903060758c1717f6308c1ea8c2880a70c2c0294071884a2d141698b2080a704841b0805304e609e408082ad05423f241e4931100e20304081856280e30ab40298273079209e4988810100e2030680191552b0e4442038c0530336017444d962d28d60f2413982a11f920ab41b0835504f216dc1a4801d02020f0c4ce807109e2148c2578473044e2774a7c88db18fe0304512407180ba226c988801d0202089ca7c8071019631fc32194bf2cb6335a0cdc053055a09cc1508fc90792086c0928361020658b4a358279262203541aa8101097612cc1e1823b0a86093c0cd89dd044e239c00f8be71019093e33e84d9120108ee9888101044e01c40658643230a488c8b28409204108e610d93e2844f407457c8bd683ab13fc6af8bd880a70bd402941b7a15e43b487d95891fdd066e8b18c5d00ae2ed44a98c5c831f42640dd927a81db163433c407187ee01c2065d039229a561c8ba4071a2ce44dcac3902280a70c24b59819b028a03b40298523090a0f42029d6b3033605141e896b30336051409080d3055a51aca0d83550202) (ReplayFast.packedGroup 6 0x2104246840e88bb0fa44208467110a103eabf8849081e0f2c433440f8792216401a83bd0fd20a1458d8812880f0fa4420888507fa214c1e483cb0bfa21644338849077a37543c887e887d30ab426a42e39d8a4ca2160c5830dd61792124d019202e0fec7ec420f8906117207acd69037a34ea015cc8300560ac4072407980f2009403c80e509c64fba03ccc9700f216dc1608c9301ca2a0c63d8249114e200443a860b0c9901e663d8c970582324c3ad80e5150631b445386fd0ffa220403c86890c161c4203cc2c1192601e410783e9164631ec1a58c5f0d760d240728a830dea1d8407a42c180f2083c1f48b2318f60d2c62f86bb17fa0d2400f85df05820b8c34c951b047a216c481424981ca2a0c03c84c50b4d083e63d8079098a03945418a2b192101e603c8c7a814f0f0c1e48379159501e65fe80e5150601e40728a83042232543ab8407041e16cc64887630b760e1c3ff888b10721e642638b230c7212cc64782a32a1a57dc9e68577090101e621380e51506084464a8757080e083c2d98c910ec616ec1c38803103a1e243ff888b098e2c8c1b8863913021a0c30a8629190e14b40708249022a103c03d80790966323c355816d054657dc05383a10aee3a6a341c20f0b66516464845bb943a504a2d9c5b3080e4cfa2d9c0e508622a0a2d3c4311921101e64a83e916460d4463d43e9841e10ac5fe420f9742325c63d8c9301ca508c54140f5886a3242078c50f080d03960728bfd01e2169c61f40f197160074620842f188a182c49a8c1a81cb039410793f507460174078801d035a2dfc0d6889b01ea1d6c7ad88030ffa215444086d51aca4b2467a420f874616cc02e8b2301ca32541a8801d19261d6c10681010b7632441078647084a0e1c34187ff02da1e6441c8de1032654340198680841f16ec648805d1646039464a8351041e0074649809f02420fa4144919b055654d21f4c09f0242086c4b1823928360fa22ddc05d1646039464a8351003a566464945b380ba2c8c0728c9506a2007464985b32b3232422d9c09f00ba2c8c0728c9506a2083c00e8c9304360484a0889632836321c212921707d3014c41083d1104e0a9c2d9420f87d23244072805d1646325c107801d1926027c11c8c870c3616dc072875b17421094305953f2ae50fa60728c9707d2541c5d043e981ca0174591820f86a2178c64a41ed8c0a101a0bac74d29e903960728d1307463092072c0e518f503c6078825125160d541c489e5059227f404f858713bd03960ba8d0b184a027c00e8d1101e2272c4e486c900ba2d1c08093f51a1e07b4217820f02da1aac3a9959f28ca509c428884d00b2222c40b80e483db0d240d682512516394c4fe40e582da1aac107946507d21d4ca6e8c6103da509c33585bb00660394a484175813e05d46128693861a014a0bacc25280601745a3801d27ea27dc0ba8d0f26aa32c2341c4b3187a4fd464746819ed20164ade467fa332467c8cd9001233a443c279c63d03f911ae279846b218a11a4113456f9fea15bc7f144d9a06a089c26c8ff288d713cc235846f239d0ffe6198c41184a1e0c537418785060514144414d830e062c0a6411383e2044c57185671831001e00383fe832f001c0cb40bb800e02ea029c00700a50476003811c8353001c0d44021800e008233ec00713a9181e00386068cf7001c4d84679800e22aa27fc00709fd19be00387548a7f001c29f4665800e2a6a330c007127910ee003843a8cb7001c4514651800e21fa317c00710f918960038de48c3b001c3a34619800e19fa308c0070e65183e00386b883ff001c0ff443585ae10d44d346038a1e082474a92ff27590a5e1068836837b084416b861b01c20a5c0de45f7803a07e22fac633276d16fe90a927909521b4493a45b5800e22920ccc00703325a9a220c44127f510560098023082916c600985b0880f213c3cf884d0fde101c9d645b1804621e220ac41511ad025e88082510e7a0934167805b012d169e10d84288b3f000496d421984324aea271c00127c910ae2f093b2880f5544a1b43b58cba1c7a1d3c4c700310dee25c846083f7001c2c181fa86f318a4a6289508643218c004c7cb25560022187c26f269d0a9602e801d085622520fdd3fd080e4e041da41f7813e08e20f5c6fd0ea207ac1a483a683d75464439889702961fbc6a3831c835f471c2cd91b0835b06b43418b33069a2d1a0d6c75d16c505562be857923ad03761de91b6808315fc0054039925601045ac400f8afa0372003c155000e003c1238039035e0a9201cc0390e8a07ec39a81eb06f6096c60180010cbd019e27192a900cd055601c81fb03d60dec11e81af04b63704601403982aa3b2c18481ad1dd2001ca998e5d007206bc77185790d920554765800f048e0de46d9828306ca060c06e4039800e0f240078ee31cba00e40ec8e2c835b397401c8e2d0076003c0d78ee318de003c72e857f02aa3b2c0fb8183035a03746d941f78d92001c00781af02aa3b2c123837903ed00e672e8039035e05547658007001e091c1bc81a503ef0a941b24039801e06bc771830f1bf21b2401c415582aa3b8c0d7c3c9000d05560aa8ec90602055476482ff1c5a556c76e800f0b3a3ba4368866b08da14d20aac155063206ba0aac155001d06be0078321035e07dc0aac1551dd106be716800f0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x131402e83bd262658b412d80cf112a048c1178a12819f017400e867f19c254d425d8c411726315cb1d8c2c81830304024813500a603b411c821b022e4c4c185825b2c5a1314184805d003a0d241e480c7077a12ec259904128e215542ab855d0a824be4473836505d60d1c39793a909e20edc067818121fa00ac9798c5509ee30b20c0d0c9215242cc22a8fe8819f0edc03485bb15b6033c8dc84250e162e4c6168aa9183d045e18580ed022e12ec02481350182014c184801d02020f241de9471044606dc0d1802b08de162208bc0c101da086c024813500a60c2402e801d02020f241de8485208231f412d822302f206dc2ab8acf0bfa02c431f8a07188103b607680f5890a148a076c0ed009204d4060805306120d241e480c7077a58b4a35811d08ea007408085a901ea16a402e801d1a0218941e9820119b6045c44c938b109e1e7c40a8401080610bc2fe81cf1725047627584e90e7202e439d88bc81db03041de83c9009204d4029830901da55d43168663003a040407ac1f9034503b602481350182014c10d962d28d6096c25d84b32082083c2ae89dd11cd0306184804901ae0f2406080f5016a02cc32d81cb01da087207ac3c9018203d4076854f016a02cc32d811d1a360874328411d817202dc05a802300360f241418061009204d4257904128e20b7c2aa83b504d20ac472387390d1a501c0c085f281eb03b4024848525a603d406b80b909de047207ac0d7004602d405c93290a3903b60608049079206ec26280ed0966131c07a41cb8ca2346c4bf40f5823a346c4bf80d681db12ec02480d701660c2c1568e591d8a36d415081bb0182018409a83c9077a410425984e315ca15542ac9329182a0bd4141834906aa09a415882f301ea03b426c84f90bb204440ee8691039503d65ed85f309f60f6c0ea80f485e711ac5ed85f31abe0bca0ddc4bb2afd06ae0dd92808183030402481ab098612ec29541ab879251c432e90410ab20124060811d0612018409a80c7077a36d4762867d0b0206ac185821d098a12cc994819d87fe03b42358513071a176208ec67d0a8a22b2060c049026a0f2406383bd03de079c0fa819d0616030482094710aaa156432e8f67023a0cc427882a11b6a3b1428e8bad083613bc262833587fe300c2dd86572372470c23690c28663012406382a11b6a3b145d6841b180611ac1ff40c1833a0c2c0fa81ef069201241e483bd08ea121425d84af054236d406b82ad09d2106c4bf865d076a0cc419a897d1806198c06044fda1f24854937902d24ea04ac93c440f930a34f42d64323907a103a067c323076e080c0a98c45186631040678c24876f0edc58a432397122e1c1918b9289f7242c27e851509f51a7e02e801d0ac62c6457a8ce1259a2c4a326c01d113d192e326864a804f009c5ab8427148d1a6e558842515751a0e219842514a9195e53681dd185a2e4c55a8c1e8657531419541e38366078c3fa836c86e30dd41b88373195517f658c860b162907f686883c9217a07f486845f18b622db2279c5f101ed07f60fe83cb1fd507f60fe90dd21ae13cc1fb83fb21b24114242865683fb436c86b8647077a434c0fe90ab0bfa43641fc82ab2089195e820858521b655fc30290d707da18f486a8db50cba027c1448c4089e74344233957f21560f241e583bd21b63fac86b84f321a5195686190052396471c8d8818b006615dc993464d965a0d4454e464b8db233b222ed46908b9191600e84e28c6746b441691a28bbf32cc539400b8aee002a2ddcc33184630ec587854b186916ce32386432149169e6848acd05ae35322b9c05304fd14b646181028a57087433e425d84ba2a12294d0b921be03dc85a4527806a2c72283c5690ae50cf657e8111145d0c1601d81330f7a1e4c3da8829060a1a7c28192ce83ff0cf40ff406d8c8a01b219dc507154d0cce199833b04fd136e3258264829b007403088d8803f0ac400f8632800b00140a6432d800a0cb2194c0050651124e002887089070014a914481800a1eba23dc0052901117600287aa83c700140f14457800a1dda226c0050f5910fe002872a881f00144304407800a21721f8d19b218606bc80291b12a72389433843ada22200ec85f439da35a46941fb91a885e7444c8c990c3089a28047144285a42a487431e921a84c718ac35f8263017d085e84c863f213504e623b81388283011402e8b98826b122c4104005910a00142458005026a557c429858f28e24e2442083f1106904d620388468043121c32b86550dd60082002c8850fe6101c42383e9108215ec1ce8135000a206c233904119ce161442488590a5a0f2c1de88670fda1fa2002c46708da221400280490bfa0f2c1de884910ce1fa40cb805905e504d61ce8407108e1fcc4428135103610fc41887bf0282124c00282a7026621220a0c43f1056202c41887bf208255fc2c2884910b20a143f483c11baa219a09ac39d080e211c44280490a5a14a42958527026a11ec10b855d028234dc6ad8d5308ae0b7a0a0c885073a101c423847b0a5a14ac0a084b31a65050623d92d30966083c99482e309b6050410d8624873b2214429845d07d221043f98407108e14b42958049081e0014240957f073a21242c2885907960ef443387e91baa01641d6448187920f2c42c85290a56219c23a83bd10361f343f4440f87d2) (ReplayFast.packedGroup 6 0x94412641ed8c023dda0d7c2150591055e601828904fe16ac134414f9d1624da018ce331ff200c4829403799f2414c01b90ac829318ac313862916765a4209ec42f24ed04ce9e78c710cb104c62c3861d0bc904b662793351859048e3758630822b178415f40db8e9a182c0a440ab83da223a04cc399022a0264055832b0d8102be000891e8133048c04c80af08e6430c055832b01b6466c1718461093e46c424c9005031600cc179877907e21da413792e322b1048e8d280ab11d2036e86191a506620454889832b200a00cc04c84391dae15fc09987b50f6e1da443283c9238e0ef48d8812301b60cfa08ad1a5138e0262057c099015e271c15580af81560cac0578399051102be19891a5015e430c88981330f6e21943da87690afe4714237832b200a00cc04c84391dae055c8d883c9238e048c00580dbab2e54ec7b487d30cd2199c36794f70c360c8a057c0ab06560e6418a828906260be48e591930cda055c09140ab8732055c096811501560cd408a812d062e02ae86191c7222615e4110832b200a46c402c838b0066026421c8ed71baa088c19f87b50f7a1edc105814f030a1da43bf88650ece0bbc06d80af01561202096d1c7022a026421c832b200a052c09e8315222600d42bc830b233646941de91b1025a472c238847f1066126425084a3096612e425b830710a2087cadf83431a420d3a096c6d12b2d048e1959005238e444c6ea87b710ca1ef43bf87b50ed215e401a8221013210e476b91b1035e088c1c58eb31ed21f4c3d982ef0d961b3c30f85e90bde124a08ac11521860e648e391a502460c241de831b233606bc8e583030da214d43369192824704548618399234a01348e3809908f204f48898123233604b48e5847f09720592096c57901320cac80283b10da21eec3db886f10ca54a42c69193133646c2091c1150616430a08ac39906564014091818b233606240c2809908723b5c8e38309222604c40ab86e7236206bc6ea822308161ed43b4953b1ed253dc070883b107e1e1c226812d0229055e1de91a48247026419590050066048c3738157025e464c1a9834708c10d4e04c847523490d1e25c8b10866b46948e5832b077a0c241e4919b238e1b4432a4123824604c63dd832b200a444c8d28dd50669048e3be832b200a46941de8309236219c48cd4099826202648e5848b234902663448131065602648d2848d07920c2409142ab970a0aac1ce40998d12026216fcb8502b30ab41ce40998262119c8d2848d090a0262098d1c3065640141a391cb0cd60d4c88980350afe0b7c861813108da0f4c3da87bd0f7620a43c9886f088a05645dc84cf0a0614848e243d385be430c1a99113068e04cc8e542df86160d1c1a98399238e472c889857f065640148cd83b1234a1edc432858d05bd0e661e491a4868f0d1c1a9d57f23490d1e1a3832b200a444c01a830d2336062c8d283c9238e14bc3de877f1c160b7a1a3d0c3092a4692179c2f320090cd61e491c686630c348e5409981324712195c3cb23490c1626a807285c70b8c8d242f39c1646c2171c3491f5e4694802818b0066464c097957f08ce055c3c7877b0ce20b7e1de91b085b30f440458e1284cf084c1c98bc4845b1b74116425b894e05ec02d820f91b64cf2100c20116c20b4c5a3420181ca0d4a0bfc5e30c6101be03785ab003a17849e7826702fe13343b1859e839713548b541b78172000409b41a3803e4af204bcd671a220d445b08097098e358204bd5551a22359c620834906a22d8404b8ad52bd634445ee93490a1e35a20cec03b22a1060687090e90bd214a20bec2d1275504ae3ab87511b15045e1fd804281d7045c1e4865d01d6045e1de84bb01ea1c7c19580f50002001c15780f5097608f42d640f5800e0f2c09040ed89d228d427340cf8e5a151a060c32b055d001e1e580068133470c8e59113060a430a024c3f707d646fa003c3c9000e000432e8099097602640dd80070092035c0598ec51b6a033c06083c90512131409a80c7077a410425984c715ca156499496030339033e06083c9013206ec14484c5000e01840248135018e0ef4278848518fa4b4c2a284b3098e19741718db51d8a035c33e84410b0202dc059897f063a0ce41648334813303d400383c90132001c6da800700c20124076812b019e11d466c8559022e39644c541179d8a118a067c3bd000e03041e4840f009204d42738117019e035c0cb868c822f0ef4003840f0182012409a83c9091a045a095c0c10792267a076c0c10792267c0764123a186466c8e39005239604ac8e140ed800e0ef4024813501820f24076848d0a9a070c8208555032e252c39b84cd18d23abc25581e703ea54740be853b0592300c44a867e81db001c1de873908321c7c024813501820f2407684fd00c2012472c8c1515bd03b639c8007077a106438f8049026a03041e489c708ea16a42df40cf8b5213f2003c2a701820f240248135000e03b4067805d003a0ef409181f90e7653142e284090cfe2eaca9a8b5c824703041e48049026a001c06783bd02460e642d485230b7d048e06083c9009204d4003946b019e0ef48208cd9091a121408e811795be13f2076c0cf003a0304024813507920ef42c58c7d0c9a184c16c85bd19b2207c15588e91b4e198c0fc85be819f516c1e48049026a06ec00380c10436)) (q (ReplayFast.packedGroup 6 0xd6ca3d40c9858e51ea061c3c307920f3c04c8225298a073416f83e9123201cc05c80ff0e7658b411c862d0e7a1cc42fd84d70956044c09184c10192176c02991972ca2242406a823d0185032611283c905be0fa403983c301fe18b409184c108ce07341e782390132246426b80a70812465c21e831f099e0bd40644123844a0f2416f83cf01fe08e42914113890e1bac26640ff8792089416f83e9039a026448c80a701fe06142e883c300c2160c08986eb090e53141e781230cea121c763956100c208f418687a309fe09fc2a285af063e04a20c2c48703c103fe1e183c9044a0b7c04c83e900e6073405394c5079e08bc48c842109e20a841538ec501fe170c60986af25e103fe1d680c700f246b480191af06ee45e488891a1217e01642f582330716010407f87b50312061421980df015a11745ee422f8792246421084bb08e60a9c8d79111234e42fc4f08548844b0f24112824f0739089604c83c9079e089414b8121123217fcb3f92f90b6a0242112c00101320f2448c807325f210849818567044a1c7c25d81230b862f6a112c09907922464039967f0172178449886071309073604c805d00c2130c26383c9039a000448c822f0b92174c11282350ae108be04c83c900ba000448c8073045e0f2402e81cd0002026448c80610986131c2d684e5046b0f7428d422f8172017421083c3298a132c2ea822f13e2107c02e80d71cb208fc32992072d0908be1af85d4844b017400085590ac201842618629126213fa0e6c0010739029e49885dd0bc20f0c05388cd264a07340fa89bb06c907362f08e9d05c500e66fb87f1085a00e20adc4c306f504b61e5924c8193469c4a39190818708bc04f805d003a0a2427285b70eda18643fc87190fe21854081845e8123073404f80d30192056c28f83dd09e2007406180910eca19ba048c557003a0a842b38091018e0174096817d03f226cc34f92f3175659cc3018c16825b159c2af82a7013e12bc363848709120ccc18e40c38542159c2ab8091013e1a4c00e8349018e0174096889b1366030c05792f2839b0a5c06482a7003a027c069815b0a3e0f7426f81010eca19bc80191ad039a2cbc88841cd8ace15ac2af82a7013e00740809155094a12bc0e686c706de095c199817711b5056e28c82c081930a842b38557012215ac15380d301aa0a5c04f85231df6148410d84cf09be135c4b1812511b6056c02981a9063e0bac0648129a35a44448d3806d23210326080809f1df60a5c988821b0ace155c0488053035208e44b1855f0ad6275c1dd81290bce0322094d12f203a5b4c91040c98436258c04f80530352275c1dd82eb063e04a414b93110a6e0404064910d226e08943219139223644c4895866d08ca0e3c3f087df105e20942a98447074210da064c21b013e014c0d482eb063e0a5c98882350f6a049c18d80c90ce6490a18dc2972622027c10d89630635056e259815a863704a410d805303520c7c4eb82eb046a0eec3da812708ca31e41ca91dc82b7027c00e815b159e0dbc1e842c184720f8a14bc09f281906066af818083c31bac73f82c08087010c852411f86a205ac37c81e1052e53a408f8de08627081406680ae861f12cc56d4307847230ca181c3030a262e2c28b8c44860712ec55942f98a962e1a0dec35103790bcea5793c683b71d3c0ed94ba85df001c1e841fb8a2e3d8a0f6c5f903d9008601081fa85c717841bc41bd884a06f2048c0910be906665fb819885a715dc2c6412b8eb604aa15fc587061d0a461068d8c845b1564228407981ca01e20dbc3ad06fd019659c8064832f01140cb417d82fa06da014c029191905f60be8b9483ab1d8c00e859e82fb00740ea8c510ec6167c62c8517003a25dc617875114ee07546288c0502fa200c3d284bb098e310c0e78b1683ab08b462a842f172a3164610822d18aa1bf410481d4845b2e5461081b318b21d3c00e816914ed075628587ea836f31645ca822d036e3154617809f03aa0b4c9898c0483ab06dc62a8c5903aa2e52116c50518a907560ea8515296507566178e990ffa22043928c20836f315462c860b036d05460a89544836f31545ca8c5918a210bc49a8c20830313e40ea8be082eb3a64a2e8784816f0ebc058c8f70e7502be3058174814b029404f8aa280d70ac403540a5831a02bc04f80a501625a9c13e81b68163027c000818d015e027c0c080a5ad4e00041e083cd016e02940588271045902c6058921e845b08b4148925f24d646342799176845b02c48eb418185224922057c0af013202bc04f96a7016e0294003818d057e09c4000830b078a15e473e81810f6e21941d5822d24c9060675d8180857f001c1568136815f027cb538007031a02bc0db827100020c2c17183ed22ce0afc87442e3a1c20afc8af40af813e001c057422d845a495c8b690ef057f16746fa422d8b3608b4279918b1bea42ea116d1731bea42da0c6cbf72d4e116c05980b50cc1021e8b0818d244101be1c293bb025501361f99557010d012e02284d5008a00fc0268072807f012c026804500260c2c01f84d5055e07b44b286db27c100fe022804b0616004400b8013118a32b401f804d0296048400082af05160aac05f865d28ee17742e9806f045a4f3a155c06700561bec10f8223170e2e4c16b8a4c84471454a54421f94d2305c16b8c1e842b) (q (ReplayFast.packedGroup 6 0x48ec18c90e2800b0fa491c82a1230617ac1a4912f0afa031c910838b01323ca403b803500b20e6c0cd895305121ed410581050bc602b400287f880db0404063912f24420e2c04c8f2905ca481412b8019203a00d402c83e907a248e42be839b03d2381c0cd87b5020a043c871804b05420bfc8c18c6923be17ac056923300da00141a58b8684af095c1598605204a1814159809901c20f3c5b342e585ca0c2c87142e5984e40741f4923924420264897857d07361edc43296d5246e000491d82b10f6a4aac7e29161024e0b94379836505cf0c7c197844285cb309c159d01d07d248e4910912f0afa0e6c3de877f00b200d496c42a5892e03841728b6684c71edc43287d304bf0fa45b341738ce648ca080d4c507d2044a029c57d04ad008604f802104b244bc0808099203a097c1f48053247200042be923705060e6cac487b924421f6424e817284bf008480e8259225e0a24080829703d215f491c41a9a8d64bf40d440218132097c00e80e100420ab45b3402184b244bc181923504c615f42bf9239004248ea131c259225e017400c901d020207a64a9805903d1096604f82a70241095e1f4923883d30f0c91040bb856207a4030912f22c20264902827f078e48847e287c725561f7c3da951721c600fc05d83bf23be134491941e9813e00042b941e1aa6a34620dfc1bf07f60fe490e41bfa0fe0fdc83d4185a27a45341fa9056815708240554129825231ac4f4812919d504ee3e9959510c6109c48a40bb827624ec05d8bac82ff149c11b4169929e07020b1c1630999033e0f881e9019e13aa0a7c19d215901366018098808b0ad428b8188800300040a787a28003053c02283cf07921bac2c1817f000201343b281850e3e06fc11d855f0ace0dbc77d866f02d2108426184af0d8e48d41aa8aaf02820bc20c2c04502fe00042c186eb05ee053c03083c3079253140c285d103c208ec499866324560fb492241e1808a05fc1e194c5030a053c2c186eb05ee0f2402683cf0172108406b81e109860d7c3518efb268a19dc15941e1879205fc02283c3298a1bac0a780010d120c3406182f1056a4a34693878b03120d443b583b919d505fe1e483e907e6011472c85c90bc20f3c1e4893102fe078418082a127420c3422441e185424afa0bfc5c90bc209940bf41bf8e3e4be411d41859806030a0a7c14f061a06fa0bfc30d017d053e25d83c307921bac2c183e9029e0fcc0c2817f05ee1a8c77d867725e213ac0f281f1299a151a0bfd2f90ace05fa0c2c5e1008a053c1e186f10dd60f241f4823b03ba12cc0e486ab098e009c1e78cc10b6e030c08887730d35053e186814e82a30774013842508660d44558414f8a860fa42f084c7097601141e183c90dd6160c18b86a31df619ec0a7928b298a030c4e6852d018e4be403381370fe237dc0a887f8829f150c37584bb0cf6040c0614045861a01140df804504360f3c9fa946b029e08f40d4414f8b061bac02284bb079e5944b168efb11a504767638938808b0f3c090818507861bac0228123018501163d185830dd60f241e183cf052e06142e8830d003a01740f09205008a08ec97c9303029e095c23b946b0239095e100839c829f119c77d40458f4608ec42b92f9260615ac0228141a03a062c871404580ba123c0228141029d078607494f903820d441788137090e3bec97c4185852e00741e486eb030a0c3400e82e70b060bc418082a4837f0f3c1e486eb0b0612ec0f086a31d8e1d8c131862e81cb07b415740979a22025c12c80e516c2263c0df8256812f0964265809684b3039456a8bdd040a35a412c82c6812f025c072c0e51a2201745b0835101c20e8c6b340e581ca344215ec2ef0241039602e8b6105d635540b68bdd040603945bf84c51ace1d5c3558377070635a467b87fb0dfa06cc24187ef06da0af422b42eb97ba12cc5bd42df8366078caa8845c815702ac3ca40e387d2038a163c0cd03f509660d98cf684af2b5468893ef1ad2084412b875119ee0e1c40187a5262e2f7212bcad500f2037c9f782110692025c5ee8d6904ae3a644c787fb0d7633dc37e81b308f5095e2658096837f20341a4835101c2359c1c4947b25160a5429240dba5e606fc06d8a36844718cc97c87a882eb1c7c11d4169954613042108e590abe1dd426184bb095e019c38f938f02d2481404c817528f61c64286923482eb349c3c5850d1a8905a62db834904e602643eb928d2c66318469341518c960b5c057896081c3315c0a88a7502d22c541058257188230b45c98c1f0ea2054c28a967103661bf41119365074a05f40ba828b0f3a0d246088c03273e1aec61c80e108f505a65c9815114ea0b1c60f81b3098e313c12c8168858f307c2648c4f02a229d44ac8c5684af2e4c62b84bb189e054453a888f280a307a0a8cc2d1726095c2b1820d18ae0b1c627850f111e541c427879f183e312c1dc936509ea15ec0a842c784ae12ec62042c186064d2212bc56304ae313c262817d17260c0c27b42579726158c9b58c1e849f08345068f00846b0bcc74c422f927e041c10b41ad91ca06b402e89a9123a08f421580012aaa08bc4c482350a1e1c6c68a834d199108d610293191d4a34540788ce4845f131c0d641cda6ce4bfc9b6418987be0cec5b74129a52631cc1688aaa82475314081873a8227259415740ffa8fa) (ReplayFast.packedGroup 6 0x13142638543061a00541574017948e054c52f40158cca3bec45c8299051217c408e889507dd004624583e9000e00042c7952b002a005c26284cb0dda033c0088108802f03dc00a8135002e004c24583e92afe001c000858f2a560ef424a83691df639fc186813907ce051c0f79345021e021a07bc01509160fa4abf80070002163ca9583bd092a014c816927524a60cfc18680f6827306140d5822924b6428c2e59038821f0c341de81f103ca151c398841f286a001c2c7848b2a563f2c0f78015098a3b1c77d84c707d2033c08781a7004e221c00440cf89160fa4003858f2a56125400a80f6810f122c2c783691df6058a00ac135002e005400983bd0916163c2d28181098a021c1b48efb1cfe0f940678147083e07940e840f781ee043c6a283fb2206062c81c410982722c0400e800d086228c2008c109002255fc1de8aa48213122c4704011892a004408781090d920ef425483fb116104e65838b031602182c09e41098ade49dc881914d21464a040848326821f06fc90a40218b520082082c49701c1040601784cc80371a4400d40f7a09641ec0c58fde81eb081c3f1823507ea50c2076c04b003a33a42178cea81cb012c02e801d02d203a205ed20d0c7a482a006c4970792000a004d085001241540e1908520920034000953321323f7405e905501da423402c80e4817b42148248ad3001b421405e800920aa0f2c7ee83c9077a4234184909d213215dc83c89692a8d002684283c9213200340049048801b421405e884b0f6e21942bc85b701da42343e983e9001903b61de908481cb421405e884b0f7a1dfc040818b061a41e205ec03307963f7205dc3e90cbd02b637e88e2811b137428f408781da0bdc25a813880fb06cc0fd406399a22dda029d055228e0ff48a1404d80020a22025c0f50005008661f802b275e309200dc6ab0f8500462488522801b085c04c400986160fa400183c9079612340a583150012001c04c865d024223a4157828b055500260018315079212541de83cb091a060c02e84cb00125a7c04c865d07190026819925922920cfc93e40058a460fca001c0030786125c04c825f000a48dc0049085001a48dc2bb8459062e48ea006c0e105620264008912f001a4814154829b2472460c2b2824b020e4584136901c80230ac4ac287b90f6e1f6443282dd268217040f9810722c21654364901d04a238dc90280a10fe1002615092370132000c00283e916ce03840048349247215d4158939f001a006c9b984af093e0c2c18689f3012d003613b826b203a1f048b04009854e026491b9205000a0fa45b380e1056244bc00490e30a5e1ee43db87d910ca0b6cae28289014223fc0f94009a25e48dc2f680050f6a1f2c006804b0042035a002c01107d213b4008912f07d248e491b82a123060024002401ba25e02941414009800602642f687b5028a00248b040058022001450a8002802308f4002c0210099000e04c800507d2000c24b8b6701c1000e00280030042026460180110586407437983e900024c3c91d80050006006c1848365225e0c7c1cd87b52556049c04393cf05ce0cbc87191df1d1611e40b9401b80220d5c00882c3203a069487180330306488402c86f307d20004987923b069216dc91c80050006026440491610612168c897817d08262dcc15d82d1186230243858709065100461e780bf000a000c9e7801b00220fa401080530aae161c06b93e080a70fa405f800500064f3c00d80111262164440483390b56008403082ed0ae2035c50580e4800b488404c823d225e014c1e7800480a748dc22c82630bd90016910901d00b2001403187c90efe014a031c3d1000a09bc8b0901d24420264299807c800b0fa491c9221203a016404c912f0afa00140838952800b0fa491c912f0afa026480e8035046e1eec43787b525561f2c3df822107a2178491080590006008479490850542460c2f5853322c209cc90280012476018c384870d0e16001491a82b7011a02f40c480ad0d1e4fba056c6c907161a543d885a1080e21343ce85391a4e073c264878a811b122423990e30282113a031c273240a48ec91c82a1230617ac2be8099203a00d411b87b910da1ed43e5860d25be0b54002400380060c24031407d8536460a031c003298a4884031901d00b20c5404c82a7210a4074083930b240a0ac40a0807d0ef21f2c04691831cd20aa491c40638006018c15394c501320914046806d0549023614f81ed05262842036c01900da23ec00c89f100db0b240d1920709c1018e11e800280a702641538db12109000e910912f00da000c0c18053246e0cfc050901c80a701b489782b12442014c031920504e609f48b0901d00ae25ea031d12f00da014c001808d03060404910834900c60cdc80e400d85620a4c05c800c80c744bc02982b10042018401e827522c216c42d1806302e2104c05d803b033e438a006d1830fb648a2002c2a1230617ac3ed828f2452003400290e302822234a9b923308ce11bcaa79234800b0084210400380da44bc158922101320fa491c857d0006481400283d504fa458491b8b672b050016910901d07a20e6c13987b52afa4582001c349225e0fa491c857d00da0404158922101320a848c1947b0bd6001480e80ad04ea45842d1806301ee000c20940ad87d248e42be8099246e2d9c2cd8ddd0702)))) (q (q (ReplayFast.packedGroup 6 0x3e0cc8041000e0f440b7804106160a9c0038199001e4c1c94f831f061a06da007c3e902aa0eb411b87b5255646b480190bf235645540ec800f1e621b240c1831f06c9010600383c302de0fa40008a0106160a9c1d682370f7a1dfc3da81270332086c85f80410de6054403890030d0a0202038c46703060d9417a87e500e101061f4800114020eb411b87b52556400c8d7804103061bcc1b2831f036e14c40af416f854e001c888415185ea51dc18f90bf235e3d5c8c8401d854e001c17a830d061600740a8830307d205bc17c817d0332001c0ce83e9262244cc92383071de60f5a183d23523c64084899924702223d5c0d395870e0254b217cc0070606439a0b7c007060649120a8c303235100763798497061a0fa41858007003a0b94260802b0a220384305816e803b1b24185830d05ea001c15393830109005600e8014802f007400b4129803a04a2022c01d008903fe00e81508073007401c404b809603fa10fc01d043d0aae00e82aa82af00740ab4267803a099a17bc01d0d050bce00e85a685e300741ff42ed803a177a175c01d0769009e00e802680cf007403342e7803a15420c4c01d03110b9600e86fa85bb007422940cb803a032a16dc01d1581028e00e80a285ab012c48d41dd803a07720e4c01d03910b0e00e8bda856b007415a42bd803a221a15dc04b082d0ace00e8a808127012c04942a9803a26b2152c01d15890a6600e856c852f00744e7428f803a532a146c01d13090a1602584fe850300744974055803a015213fc01d0e4509f600e871e84eb007434b4025803a0092137c04b12d909ae00e842084c700749fd425f803a0e4a12dc01d2781096600e8a6c84af00745b5424b803a203a11cc01d1b6908d600e85ac8457007497d4229803a4fa2113c01d1805089600e8648843b00749f7421b803a396210bc01d2c65083e00e878a841700746934203803a4a320fbc01d1d8907ce02588ca81af007406b41ef803a08720f6c01d147d07a600e8a4683cf007453e41e5803a23ba0e8c01d11d500b6025802c839f007453841c3803a29920dfc01d14cd06a600e8a4c834f007453541a5803a2aaa0d1c01d151d068600e8aac833f0074534419b803a28e20c2c01d149d060600e8a8c82f7007453f4177803a2a1a0bac01d159905ce00e8a3c82e300745254169803a295a0b1c01d14dd051e00e8ad8828b007454a4141803a2b5a09fc01d15b904f600e8ae88273007455d4131803a29ca092c01d1465048e00e8a9882430074545411d803a2912087c01d1481042600e8a4881f7007453c40f7803a2a7a079c01d15e503be00e8a5e81db007451840e5803a298206dc01d14b9035600e8aee81a7007457840cf803a2a2205ec01d147502de00e8a5881630074531409f803a2bb204ec01d15c1021e00e8abe80d300745214061803a05d202ec01d0312011415a8d27015604a2025c061003b021c04f869300ba00740708069009610bc629405d80d22acc14080c700d2021c1a4805d113602746158b911126200c3d2885f1839027600e80e1085e012a046c6910c4501c60be8adb0d22089c0a982f9171901a6043809f0d260234025805d003a027425d82392626089403892f300d2080c06d409d813e0a04177808700ba1314349836505ea086c259812503ea03cc07793730139024631e8116811b0074043809f0d260382043c08d01620a0414b8087000e0bc409b852325f21304048408d813e04840588297010e027c04683af05de12bc1e480ce811b001c058829700960074046828d017a0382046c087003a02c405b876500ba226c14b804b05e204dc27885230a3e02341ee84df0c3a034c09888d501aa1904217938b0786122442694c5063a465c3f7933505c24bcc076836b1a5d035600e80b7010e0a5c1788523026e147c1ee84df01a61d94046861d232e2eac15086e92989034e06980d5013e08f4b2884e52c5a465c09183b3118a4e4a067c52305e102de05b83c9052e021c4c882f0816f0e8c2608297010e00742d28523050a0382058c09f019e0e8c05b810901ca22ec07b825b016203ec2088e9d25d6391c06a825c81cb0e8c04380e4816302c4a3a873a82130e8c04385f7009502de1d18087009617dc07288bb074603dc2eb85cd013e096c07d9347016e243c05840f783421b740f3842881cb012c02e801d16ca10bc60840cf810e033c146809f2c5a021c06785db2ca20394025805d021210bc07b87188213021c06785db01ca017400e87f101ef1b741e180b0819f012c02e801d0811021e12c84c50436033c04f81a90502001c0438d4101a6506c39f81250456239c14480010b5651ac07b872f06661b149d481770bb61394290831d012211f207bc21b019e027c0d48281010e08aca0d80d31181033e043821b013e51ac2148e9d0cf2027c15e4087898a027c090805d019e1f540438895013e034c11c84b3003a012c14b80e108ce001c09b842501ed021e00e80e1009601748ed80870e7a1aec0be84250502034c08481f7076e0d44611410988ce012c00e80e1084a0a040038297026e03dc39d83c3017903de00e80e1009601742dd83e506de4a62043d61f010d033e25d801d012e012c04f842504fe0c1a043c09f06820d140bd813f041d00565e78433125d00462c7848b026a54ac00080072afe0fa400980110a46) (q (ReplayFast.packedGroup 6 0x7c9cf806d098e0092036c58700d903ce14e829f22d503c619083aa81bf0f2c06c40db8512041206cd01507d2001c12440cb85120c0a062c50101e902d61a8824e8167001412d409f825a40fa04ec3e912610236081801e810b0fa49a6407f841203c203ec3e912c901d61aa8214804b0fa4175401384be084c0098266804711845da401f800a05f4011807f0366007c0e1820517f601f43ab802518022d7c18182c705f6261c34884bf00f1009600f807d038601fc4ac8022803f008c03f801f013a0b44618401f813a007c4ac82ec803f027400f8205000a05f43a582d106060a6425f82fb0d22009200fc1b30dfa0274002817d05a22c34046802500ea0bb400f879d262d007e002817d0e960214355801e813b00140be807f034e008c03e8757013a04c4053809f05020a92053c84d111d027603f81a7000a05f43ab807d0046027404f8897015a029625f8162813f00140be87ef010a0dac35286ad05c226d40df409d87d208a417385b700fe01f40d3800502fa1d5c0928281056659c43ff8163111657dc00f408d8e960232043c4af00f1021637e83770fde101c15b943680ff2e045c382d10351007e256801e80fb30c460382d101f5008e60b8bf905a2067a00fc927039d0016030822700c2038403e800506b20d8c12b8023000a1bcc1f4806121fa054c00f40238616001200fc43d0055001601180050d321a7400f843a8047130400284cb00c21bdc011406380fa0382011c02b05ca095c34480e1043e1d3403381b900f9001626580050b8a018c121824500fe008c04387610109021e2e2894b137e0a54137408580c2087c00285c500fe018c1218085004709740118b4a810b0184070807d036601fc94f89450982038403e82e50e9a095c01585a91762054c3d3406380c20014070807f04ae0b942e2894b043e01f403381b3010a4af4145943700c61fd43d28785005612f4040408580c2038407c80fd0a7e1d840fc8423010101fe0308257000a0b942e282cb059e038414580d903ea087c0e383730dfa01f403381e300c605ac60684b5181d001603f82a707d2131426083c9000901fe03f82ff00fe0c0403f83c9098a018426084b70a46046c0154081999604c203fc07f00020c7203fc07f032e01fc0fb803f0982059203fc3e9055e0a2c0a5806109961304155407d83520b5c5c3406187d2350a02ec3e900ba09e400582ae80bb1784105939f0bc616dca3d83c900ba0184123800329f207042e38cd705ae048a030c0010bb62734164823f0f3627c202ec5e1041651ec2f1871907924e7c13e920480af125c25985e1005e0036146800c805f125c24d84b100ba02fc02b8001005d017624b83c305c5015e24d84b1017e015c1f484c70016001202bc3e9014e125a020cfdb07f6408a01ec04101ee00f40f280f303a2021c02e80cb02e20a443ff87e7245e1e640b5820d0eae224435683750322064c7e786d7023e04bc02b80330b3a15dc336807f0ef2049c30b87b314421bfc21f405d898e027c07980870eae0104448883f01ee00f435684b909864cd436b809d028e11a4192404181ee00f40798805010e201c148809f098e05c201ec0f3069a021a009c21101b5003e293814e8017004c0618013001e0c2c15382f5061a0d7c00391ab235e0fa48d68067018a0d240058467270614842e1891e8017021488890bf018e02940bf828320061ed43dd9191036e091c005812710de04bc3368e2929d20ba445793d52759004e00980b3008200f4003800f054e0a8406383e906be0d841aa811501024e7c02e96b326e60bba02ec3e906c20d7c1aa811501024e7c2db83e9022a0d2425d805d00c20bcc212800280c3019c1a4806105ee000a030c07d015e02d403082d706ce068a030ca2919c9017603386b30c6e025c5a48cb91a5e2f1cb3a8b4c802702cc020803d0026001c00782a705420fa418680df0bc209cc02e939f16da0b2c03082c881bf0d841af96b3020201749cf959a8167001c00782a7054212cc05940b5967a066c3c18b3e80fb0aa405a8d2d00fa33f205ac0af19da33cc3c181a081670fa405985e104e601749cf82c90be20b2c030c1f100c21ce445440b387d202cc9cf93e500b902ce1f482eb0005010606b80b9000e003c15380c707d20d84020835f06aa25fc32881ef022a02042d8827104e60b62040c37100ce085c0a8804503120ad4094820f044a080c1b3816d190204e437e80df05bd010606b8041061a0d2405280070616149c11082a707d24c4411b87b50f6e219415383e9000e4c440078361017202d405982a10436031c1a482f506be0d540338371010204cc278814d03120ad4094820f044a080c0a8874b0dfa06cc9f593ad05f6156c0b581fb0c120cb433689db0f65053620a814d0e7a1ce4343822d089614820a8c189056a02bc094414d87d216c445f82730b2504ce05c83e9096601849cf805c810318e49d085e126be0454310940704d2147c33185950b8206aa020c0d701720fa4153800716e244ba00ecbb3178e2c0c3808bf4801f001c00782a1003a089c9cf8080803b0104007801d0002066410d80c707d20d2400689310de617242e9802f050a148c39886290c560534b3f84c7026600944a18cc102ce044414b966703510206070825900050106007849700820382038d60d293901061f4800716cd) (ReplayFast.packedGroup 6 0x284202dc3e9007213141e483c3012a059c2c382ae807f018c059816b2ce204f201cc2a1273e0ab406c8007098a12cc25d807500160a9c00384c50966131c25d80250072016c01f8a170639016e06b81a080730a9c0038025007200fc13596030176022c02d4075804a000473f899880730c742308c5d0006304c01c811100ea0a0206cc4bb018e0364150939f0311036601284bb098a03640038075035a002c8cb40d9897600ac1568097000e13140128075035a002c9068643240902160429196818b0094818401d87d2007205ecc3101c2069c5c38313182d02ee44a82cd051102d6012828880f712bca0182da80d340ec0e28fe4805f05c4091860b00f600bc03480ed017a03149f88133016a05ca03dc02f00d203b42818170805f066c0b880ed005e04cc05e8e990ffa22041ec8122805f05c403d811d0966036403d811d017614640cd81ed021e0fa4091860b0e9a0f8444e88971116131408486ab0d22120c93f86d3063218ec01740bb81da145c091860b017603660768123004e182c28b80b582461d34076939f051655dc0cd407b824610bc03d89a7017901ee09e96c301da08f4211819a808f08441c387ff111620e43cc816d279a57dc15180b529ee075c02c807b0b720ea402392ce8137026c3e140d5804a0362060c0d5024604142a5810081770fa493b40a192c225d4120408fa57a06bc39e940080e7000c5b391ab006f191c05d402587960f3c012808f01fe0284138827707d2173c12a8073023216742cc830b006d028607f823d011e02840a683e9004a0f1406040a1822a131407f80a1011e00941e283cb079e0fa42e780730c8e01b40ca4115804a0f2c0e540ff811e0e9c09c408f8796000a012c3cb0006063404780a1078a0f3c03b800b004a06cc26281f70576009c0b2835101fe045421381008367063404783c5029a07dc15d40d7aa6a036a04ec0d702a203741b3809c83570f3c01f4073810a01ca0d2c0850f51068e0af842501a503e634880892c7603e20d0c04f232d067605c804f810a0fa4027419981c21d344d3850f1d2a213c44087130dfa065a00ec60b00ad0036006801c802f003400b4015801a0052010c00d004104a60068128808b003402240ff801a03fa04bc00d012d038600680e08073003401c406f801a01ba0cbc00d043d055e0068156825700340954193801a17f20c8c00d0401062600682f0804f0034013417f801a0afa0b7c00d031105ae00682e48153003405440a3801a028a0b3c00d1389059600681dc82bf0034202415d801a07220acc00d0585055600682b481d300340744151801a0aa202ac00d00a9053e006827e829b003413e4149801a05720a3c00d0ba900ae006802a827f00343f840b3801a02ca09ec00d04ad04ee006836e8273003411a4137801a089209ac00d043904ce006820e825b00341054127801a080a092c00d0ec9048e00681e8823f00340d2411b801a320208bc00d164d04560068d048217003464d4105801a04fa081c00d02790406006813881df003407740f9801a34b207bc00d1949035600680d481a7003406940cf801a033a07ac00d18e503ce0068c9e81e300345d340e7801a319206fc00d169903760068b7c81af0034697409d801a337a048c00d194d021606e80850792001c06b8575013a0ef41e59051013241947eb82b9012204ea06bc3c9022e026205cc3cb0172035c06ec3e900ad035e042800720d502e600680b904620a2407080bf81320fa405dc63d00ad02e604e809901720fa402b863d0796036a05cd117013b55fc075809880db003411e8bce80c70034031403f862a0fa401f83c90786065201fc09d007e0fa41e480b905ba01b411d40b985ba02741e483e900024c441e180b90176408c1ca922481770f241f49136817302741f483c901720f24000931107860f241fb9021072a488a05cc3f7226502761e4830505ba0562042c3fb01310126024900b2a6646b202bc04900ae402a024c049062a00ba024c085000e021488c80350092475c1de80990a0e46dc340842514350216039804900ee00bc18582dd05120c0c8e94049a35a00bc2c2938d0132474c1fc8049047241b2017c033005e013e0058072806700bc184805722320f240aa91d72196402c019884b0f6a1ef43db80990ed21dfc4328eab01b900be042919f005e013c1e491d6809f013c86580572016062c01983bd236e382c3c0886b05a604d48ec4085a196015c805919f0316446404291d7067e46dc1de91ac810b015c80590cb031600048ec950b00b20f0c8db4057879646b2017c2a700e50036006805707d212c47bb400d805e015c1f48775055e0c2432284b1093602fc0a4800d0ec602ea006c645001901865c88131136e314a02bc497079e015a00dcc47185605f400d8c5280af002c030864500ae00bc25d800c80af001c05f80b90c8a021404e80570ec6042c10d84da8173191405c8197000e02fc06b83e90436098413280e70abe148c0178222817325cc05c40d781ae015c32281d5003d035e322801f0c56391c1318645003e244c05cc2a12741015e02b84cc80db02e406b402581be0364012919707d204dc90583e90006483489283fb20ea18fc13581fd07020f14900402581be036401283e9241900968cb80f322fe0094136827b22b6482c2ce80f0804b465c00180f30032))) (q (ReplayFast.packedGroup 6 0x121449f800d008a027200bc009002e001c01283c91fc240241f4834901c60a2c49f902f021a006200bc007001208c41e480250506091c1aa835f06c20d24186804f0c7e038c006809d0516006400b84f100861214022c067012e01d40a9808901f2026c06f404380963fba00bc025002e01a438680cd1fbd005e7e983fd1fe50026003803504661ef43c983c906aa0d7c1b083e9001e010c019830d001242948fd9105250e04bc03c9281090a011403a400987d2010c0198009020e08c41e4802507d20d24071828b0032191c1de817880130fa41a485690012038c00b828b0031010e040804f07920fa402181b1020e016496f40818692013c31f80e3051600640838111001101e6237953c801f01e405e800f07920b8417a80b900520384059803101f606a40cb836b0fde225c05380ad014a020203cc00f079208c401282f50511019631f80e080830384014834902c6131c0ef8c3e8043053c010400f802a003a017c037028d003e180804100160fa400780290306038402080c7004a0a8405e84c70996130c0ad80390b524e7c0178189086a3174a96840c801f0104170800e808b0044291400f854208c4012800f262208dc3de877f018e2854001806504360114008939f029901960129197217e400c33891a0808b0114012823102aa05bc094815706d6521c0b78025046202ac096821900ce4eb2020c2f507d208c498880d10f7a1dfc01280870786000c032916b0082020c03c818b07f643a2043c02504620a2403980e080f3411c338908080ef0fec00140418082407203ac133026e049c0b781552cea04d2038c2db029209d414780e92ce20152036c067057a02843fc864b015e04fa02dc349003100a601484c500d900a602d80fb005202f40be8351041a01c444987fd110203840518303045501c602d802902fa02f41a8820d01c22a5c3fe888101f60c0c392819e80b703840368029017a05f42cb880110ea016c25d801d072202f407082d7061e01b60368139005202f4181807106a202cc9d74071860604e499880bc80db0fa407080a90102015a017c0e101022c92014c0bd027a00bc1088b1901c2064c18184330051012e19e8bd08073007c1f480570072011e26380a880730b0405e401d803a2e7400e8c8502f6046c1898098803b01b4263801d007200ba00ec047009600740238077195205542a58070808f022c00ec077012a01d40bb801d0122165c40088750ffe222c1a8812d0eb610cca1181bd0c16011c3278c990e4e5844043407589760074058942300f2007405882d7016e152c03a40b780ee2ea2058c077024212ec03c96710309024604a8ca08117025465140398072007203bc4c500db025400e8ca302ee508c5d2401d812203c40458117019e0074073834b016203cc218933e803b022c08b80cf003a01b403b945301ee0a4440187a5262e0262036c09501e6022c08b801d016e0d7407b9671145a01b403c40b781aa0d4405b40b1816202de26280f68163022c08b96710095022e04a808a81332e6c0f380f518ee508c6354095813202546428435012102660c08095812a033c217860b030a24d40f34095812a03c421a8b9c812b10c4066860303b603d416b8c6a8117131c079407589662e8a038c4b3193901b6256810a809712ec03c40399656508c57b401d980e038400f801c806f178c00280c2804f0324025401981de047c0698cf1020100561858015062a00940d58288802b005405e80310296009c00c816100c600ac098819f0a12073200cc315002a0fa40d580bd0062001400c82810616035a013c027002900c616b80e0804f004400f4015862a0094185801503560a2405f80e0802b009400a81ab23a20c5418580ca802b06ac0188099004a013c01b919d098e131401c8027002900e601884c5098e06ac012804f006e4674153906b09a608f41404037891200c404c83e9006e025c0d5804f01b60a9c26384b3098a01b40e980c080630c5401281ab004e04e404c4027809e0a2200bc3e9006d004601284bb098e131401c83e900b6005c05b8027012a013c08681110b66025c01883bd298a00440b2815f0d223f92018c039004a009c0328016804f009c1de94c5016e005c02d83e9098a12cc25d8025037600440588289033a0d240ae816502b21444355869100e206d437e811e804f01d49cf829b004a12ec262803907d2016c00b80b707a20e7c01384b3056200c41448349009e0fcc27885cf0232022c01b881080eb009405b83d107d200e403a40b780b60fa401c83c90786531411e81128163068c0ba4027802e131c05883c3298a009a058c4c7005e005c02d83e90072131425d8025012a013c0868111032202242d980dd0d220c347f2409583a602ec1288286802f00e4004809907d20094158800307920ef400b8107045e40bc06290270aea1f4c431886b0f961efc7348ed11ffe0a6c7fd4017877a0f2402d83e90072131c25d8025012a08f4004809905120c2c0bc818f0c7e0fd404b801721e502561de94c507d200e43ba81bb055d022e095808b012a02dc058831102d102561c4823d06ce13dc0a2408b82a20504b1d80e480b7016c1f48039098e12ec04a808b01fa4e7ca4a8635083a050c149829507e615143038ae303fd02560ce803f817a00fc015408b80b60fa401c802507a201d6ad287d70b62) (q (ReplayFast.packedGroup 5 0x465a007c029000a00241e484c3098e12e400b8020801b00141e480328013001400485e304e609e41a483c906be0d5401a8003001a01d4008806100e1003603380050bc616dc1f484bb095e002c030804d00ee015c03c808100a601fc38a400b84ea052402a828f1692541c5494009861200141e48035003e0062002c005001200a401294528013132c002c0050692002400580b500510026004800507d24ecc05e803106fa0b9c12584c7033e53b40984009a766130c2638013017a01bc40187fd10aa22040044005800a00741f4801b001708f40144005802a0c340024007802212cc02c846100e500160078309004600741f4803f06aa01d400881ef000a274c00580250506010c00884cd07d20abc028803d0076010401681f301261844b5f807c800b009418483e9000e0abc02580050019003e005800f061200ce1f48068801f001c18483e9001d008e02780b9232d00769d984c70986007405e83e9010a018c018802b03c257e4081401d8612007200dc02501ae008a002c0050222043400d401d87d24ecc00e802300660194022401da7660fa4027804b01c1006600c801c80eb0ac403a4039856200e203dc07b00390046008801c804f009c00e401f8562007a040c2b1025101e6158816e800b00147fd407785620552039c005176901a6002811880c3525400e405b8562023202cc2b10269015e158813280a70ac4096404d8562049a025c0051ed90126a62801c808f22dc00e4045800a449a021c25300390106162801c807b0a5400e403b8526007201ac005222100ce002912880470014887401b800a3f5200bc00500460c72004c00902f9003e24280eb000a014a004c0130b52008429e8c5313da1a2a002c3e9002a00140128009002e00a448980bd00660a8410d800f003e006c024400f8012003c0474033801208c401482af0516131c05e80e10d1204e43d181a500c2018c0cc824a802f08c4002800f002d006e0708029014610d402340058012013c0148357032e0c3400480bd00620c0c002823100c600f410380a303d500660148357087a0d8c07080bd0692004425c8041054a077c009801a802f005418e4009802a00241188025001e013418e400980160fa40048025002e408c02b82312116041c00c800104e64c44ac391668033005c1f4805700120094811803504661ee43ec800907d2009411883d1000601cc0c38111072d005e005800900ee00241f4823120c60abc145802500062ce4321805a801b0a2c02d4009802a001c1e4802500120fa400b903d0bda1ef43c98ff50076003c808812f006608c4141824706aa0d7c1b083491fc60c3404f80792072) (ReplayFast.packedGroup 3 0xa0f3c00a8005001e001c0008002800f001401b823d048a05fc14d802f003e011a001c005001200dc1e4831d0022176c00983c30016001c09284cd0006009c463833300be016c382860e80070c7400384cd00ea5564001807300f5002e00283c90012004412680130786176c2e880370b6e0fa425d84af001a0a8402e800b004e01dc03c808100fe223a005c00b0092016c035400b80ce01b4005920480270f2426184c709720f0c00b805900920b6c00140118052130c25c80170055003e00283c9001e08f401a400f800a00040028009006e04ec01783c9001e09140bf829b05fa0b540238039059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36492 : (runProg 6 (evenMask 217) (s36492,get4 s36492 0) p36492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z6794 u88 88),(R u1 Z3 1)⟩,⟨Z758,Z4668,(R Z7643 u34 34),Z758⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5218 u20 20),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u113 Z2745 113),Z6066,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3847,(R Z6992 u34 34),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1018 u88 88),Z4805,Z7849,(R Z1018 u88 88)⟩,⟨Z2171,(R Z5461 u96 96),Z2171,Z2171⟩,⟨(R u113 Z2955 113),Z6219,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,(R Z4076 u93 93),Z7159,Z353⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4917 u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2357 38),(R Z5726 u96 96),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),Z6438,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,Z4341,(R Z7427 u104 104),Z562⟩,⟨(R Z1628 u30 30),(R (R Z5058 u20 20) u78 78),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2568 113),Z5864,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,Z6622,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z6844 u34 34),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u126 126),(R (R Z7734 u34 34) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R (R Z5256 u20 20) u93 93),Z2029,Z2029⟩,⟨(R u63 Z2821 63),Z6096,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3878,Z7031,(R u100 Z187 100)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4838 u93 93) u96 96),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 Z2218 108),Z5504,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3011 90),(R Z6256 u34 34),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4130 u78 78),Z7223,(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,Z4958,Z1343,Z1343⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z5744 u96 96),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R Z6536 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4448,(R (R Z7522 u34 34) u88 88),(R u108 Z604 108)⟩,⟨Z1782,(R Z5095 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2608 49),Z5939,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3454,(R Z6651 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z6884,(R u65 Z64 65)⟩,⟨(R u90 Z905 90),Z4745,(R Z7757 u34 34),(R u90 Z905 90)⟩,⟨Z2105,(R Z5295 u20 20),Z2105,Z2105⟩,⟨Z2874,(R Z6142 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z238 65),(R Z3982 u20 20),(R Z7086 u88 88),(R u65 Z238 65)⟩,⟨Z1154,Z4876,Z1154,Z1154⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5630,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3061 127),(R Z6310 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4184 u78 78),(R Z7272 u104 104),(R u65 Z447 65)⟩,⟨Z1389,(R Z4998 u93 93),Z1389,Z1389⟩,⟨(R Z2479 u44 44),Z5826,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3259 127),(R Z6560 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z4510 u93 93) u126 126),(R Z7545 u88 88),(R (R Z669 u78 78) u93 93)⟩,⟨(R u100 Z1848 100),(R (R Z5142 u78 78) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5994,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3498,Z6699,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R Z6947 u88 88),(R u1 Z103 1)⟩,⟨Z964,(R Z4766 u78 78),(R Z7799 u104 104),Z964⟩,⟨Z2133,Z5437,Z2133,Z2133⟩,⟨(R (R Z2910 u88 88) u104 104),Z6182,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4036,(R Z7129 u34 34),(R u15 Z309 15)⟩,⟨Z1235,(R Z4893 u126 126),Z1235,Z1235⟩,⟨Z2331,(R Z5652 u126 126),Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z6388 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4236 u20 20),(R (R Z7355 u34 34) u104 104),(R u90 Z501 90)⟩,⟨(R u90 Z1435 90),Z5039,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2531 113),Z5847,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z6591,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4548 u96 96),(R Z7591 u34 34),(R u15 Z738 15)⟩,⟨(R Z1918 u102 102),(R (R Z5177 u78 78) u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2692 100),Z6026,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3560,Z6728,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z6803 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4684,(R Z7648 u34 34),(R u15 Z762 15)⟩,⟨Z1983,(R (R Z5236 u20 20) u96 96),Z1983,Z1983⟩,⟨(R u38 Z2761 38),Z6072,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z173,Z3859,(R Z6998 u34 34),Z173⟩,⟨(R Z1022 u88 88),Z4810,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 Z2175 108),Z5484,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2965,Z6227,Z2965,Z2965⟩⟩,⟨⟨Z366,Z4096,Z7172,Z366⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4922 u20 20),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2361,(R (R Z5731 u96 96) u126 126),Z2361,Z2361⟩,⟨Z3182,(R Z6454 u34 34),Z3182,Z3182⟩⟩,⟨⟨Z576,Z4356,(R Z7471 u104 104),Z576⟩,⟨Z1659,(R (R Z5065 u20 20) u78 78),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z5871 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z6630 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z6860,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4726 u126 126),(R (R Z7741 u34 34) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2038,(R (R Z5263 u20 20) u96 96),Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6108,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R Z7039 u88 88),(R u1 Z200 1)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z4845 u93 93),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2229,(R Z5508 u126 126),Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R Z6266 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R (R Z4146 u78 78) u96 96),Z7236,Z406⟩,⟨Z1356,Z4964,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6541 u34 34) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4466 u126 126),(R (R Z7527 u34 34) u88 88),(R u108 Z609 108)⟩,⟨(R Z1788 u36 36),(R Z5100 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),Z5962,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z6660,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z6894 u104 104),(R u65 Z68 65)⟩,⟨Z937,Z4749,(R Z7766 u34 34),Z937⟩,⟨Z2110,(R Z5301 u20 20),Z2110,Z2110⟩,⟨Z2879,Z6154,Z2879,Z2879⟩⟩,⟨⟨(R u38 Z251 38),Z3998,(R Z7092 u88 88),(R u38 Z251 38)⟩,⟨(R Z1176 u88 88),Z4880,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2287 108),(R Z5637 u126 126),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,(R Z6350 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z455,(R Z4196 u20 20),(R Z7277 u104 104),Z455⟩,⟨Z1394,(R Z5006 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z5834 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6566 u34 34),Z3264,Z3264⟩⟩,⟨⟨Z693,(R Z4525 u96 96),(R (R Z7550 u88 88) u104 104),Z693⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5146 u78 78) u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2679 100),Z6000,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3505,Z6704,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R Z6955 u88 88),(R u65 Z117 65)⟩,⟨Z969,(R (R Z4772 u20 20) u93 93),Z7812,Z969⟩,⟨Z2142,(R Z5442 u126 126),Z2142,Z2142⟩,⟨(R u49 Z2917 49),(R Z6196 u34 34),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4044,(R Z7135 u34 34),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),Z4898,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R (R Z5659 u93 93) u96 96),Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R Z6398 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4244 u20 20),(R Z7361 u34 34),(R u15 Z513 15)⟩,⟨Z1465,Z5044,Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z5851 u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6598,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4624,(R Z7598 u104 104),(R u79 Z744 79)⟩,⟨Z1923,(R (R Z5182 u78 78) u126 126),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6031,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z6734 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z6816,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4694,(R Z7660 u104 104),(R u15 Z766 15)⟩,⟨Z2015,(R Z5244 u20 20),Z2015,Z2015⟩,⟨(R u86 Z2792 86),Z6079,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z178,Z3864,Z7006,Z178⟩,⟨(R Z1048 u22 22),(R Z4827 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2179,Z5490,Z2179,Z2179⟩,⟨Z2977,Z6234,Z2977,Z2977⟩⟩,⟨⟨Z372,Z4112,(R (R Z7205 u34 34) u88 88),Z372⟩,⟨(R u90 Z1329 90),(R Z4930 u20 20),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u38 Z2365 38),(R Z5735 u96 96),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3199 u30 30),(R Z6468 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z588 u44 44),Z4364,(R (R Z7491 u34 34) u88 88),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5069 u20 20) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z5891,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3417,(R Z6639 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R Z6867 u104 104),(R u1 Z36 1)⟩,⟨Z864,(R Z4733 u78 78),(R Z7747 u34 34),Z864⟩,⟨(R u38 Z2045 38),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2849 127),Z6120,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3895,Z7052,(R u1 Z213 1)⟩,⟨Z1129,(R Z4851 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2272 108),(R Z5601 u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3036 63),Z6280,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4164 u78 78),(R Z7251 u34 34),(R u1 Z415 1)⟩,⟨Z1370,Z4983,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5752 u96 96) u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6546 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R Z4482 u93 93),(R (R Z7532 u88 88) u104 104),Z618⟩,⟨(R u100 Z1797 100),(R Z5121 u78 78),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2635 113),Z5970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z6671,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R Z6903 u88 88),Z87⟩,⟨Z948,(R (R Z4756 u78 78) u93 93),(R Z7776 u104 104),Z948⟩,⟨Z2116,(R Z5308 u20 20),Z2116,Z2116⟩,⟨Z2884,Z6163,Z2884,Z2884⟩⟩,⟨⟨(R Z268 u22 22),(R Z4006 u96 96),(R Z7108 u34 34),(R Z268 u22 22)⟩,⟨Z1190,Z4884,Z1190,Z1190⟩,⟨Z2300,(R Z5642 u126 126),Z2300,Z2300⟩,⟨Z3086,(R Z6368 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z470,(R (R Z4210 u20 20) u96 96),Z7290,Z470⟩,⟨Z1413,(R (R Z5011 u96 96) u126 126),Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z5838,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z6571,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4532 u96 96),(R Z7561 u88 88),(R Z697 u30 30)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5168 u78 78),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2683 100),Z6007,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3525,Z6711,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z6968,(R u65 Z129 65)⟩,⟨Z1004,(R Z4778 u20 20),(R Z7820 u104 104),Z1004⟩,⟨(R (R Z2160 u34 34) u44 44),(R Z5450 u93 93),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u49 Z2930 49),Z6203,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4048 u126 126),Z7144,(R u79 Z334 79)⟩,⟨Z1277,(R Z4902 u126 126),Z1277,Z1277⟩,⟨Z2348,(R Z5683 u93 93),Z2348,Z2348⟩,⟨(R u108 Z3116 108),(R Z6412 u34 34),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4252 u20 20) u126 126),(R Z7380 u104 104),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5049,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z5855,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6603 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4646 u126 126),Z7609,(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),(R Z5188 u78 78),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2719 49),Z6036,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z6742,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z6827,(R u65 Z23 65)⟩,⟨(R u79 Z791 79),Z4710,(R Z7671 u104 104),(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),(R (R Z5250 u20 20) u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6090,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3874,(R Z7019 u104 104),(R u100 Z182 100)⟩,⟨(R Z1075 u93 93),Z4834,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨(R u90 Z2995 90),Z6244,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z380,(R Z4118 u126 126),(R Z7213 u88 88),Z380⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z4936 u20 20) u126 126),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2375,(R Z5739 u96 96),Z2375,Z2375⟩,⟨(R u63 Z3233 63),Z6480,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z599,(R Z4428 u96 96),(R Z7503 u88 88),Z599⟩,⟨(R u100 Z1752 100),(R Z5089 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2596 49),Z5918,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,(R Z6644 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z6879,(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4739 u93 93),(R (R Z7752 u34 34) u104 104),(R (R Z888 u20 20) u26 26)⟩,⟨Z2083,(R Z5289 u20 20),Z2083,Z2083⟩,⟨Z2859,Z6135,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3974,(R Z7072 u34 34),(R u65 Z227 65)⟩,⟨Z1135,(R Z4855 u96 96),Z1135,Z1135⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5605 u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3050 127),Z6290,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u78 78),(R Z7256 u34 34),(R u65 Z437 65)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨(R Z2475 u44 44),Z5820,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6555 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4500 u93 93),(R Z7538 u88 88),(R u15 Z632 15)⟩,⟨Z1808,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1808,Z1808⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3491,Z6692,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z6914,(R u1 Z92 1)⟩,⟨Z952,(R Z4762 u78 78),(R Z7781 u104 104),Z952⟩,⟨Z2125,(R (R Z5312 u20 20) u126 126),Z2125,Z2125⟩,⟨(R Z2906 u104 104),Z6170,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,Z4022,Z7114,Z300⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4888 u126 126),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2327,Z5648,Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R (R Z6374 u88 88) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4226 u20 20),(R (R Z7313 u88 88) u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),Z5034,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),(R Z5842 u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z6579,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4542 u96 96),(R Z7566 u88 88),(R u15 Z731 15)⟩,⟨Z1885,(R Z5173 u78 78),Z1885,Z1885⟩,⟨Z2688,Z6018,Z2688,Z2688⟩,⟨Z3547,Z6719,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3831,(R Z6975 u104 104),Z146⟩,⟨Z1011,(R (R Z4783 u20 20) u126 126),(R Z7829 u104 104),Z1011⟩,⟨(R u108 Z2166 108),(R Z5456 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2946 113),(R Z6208 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4062,(R Z7154 u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R Z4908 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2353 38),(R Z5694 u93 93),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3125 63),Z6426,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4327 u96 96),(R (R Z7401 u34 34) u88 88),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5053 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z5859 u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,Z6616,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4658,(R Z7617 u104 104),(R u79 Z753 79)⟩,⟨(R u38 Z1939 38),(R (R Z5210 u20 20) u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2733 113),(R Z6046 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z6754 u34 34),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R Z6796 u34 34) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4672 u126 126),(R Z7644 u34 34),(R u15 Z759 15)⟩,⟨(R u38 (R Z1949 u34 34) 38),(R Z5219 u20 20),(R u38 (R Z1949 u34 34) 38),(R u38 (R Z1949 u34 34) 38)⟩,⟨Z2750,Z6067,Z2750,Z2750⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3848,(R Z6993 u34 34),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1019 u88 88),Z4806,Z7850,(R Z1019 u88 88)⟩,⟨Z2172,(R Z5462 u96 96),Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z6220,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z356,(R Z4078 u96 96),Z7168,Z356⟩,⟨(R u90 Z1322 90),(R Z4918 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2358,(R Z5728 u96 96),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6442,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,Z4342,(R (R Z7446 u34 34) u104 104),Z565⟩,⟨(R Z1629 u30 30),(R (R Z5060 u20 20) u78 78),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2569 113),(R Z5865 u126 126),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,Z6624,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z6846 u34 34),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4720 u126 126),(R Z7737 u34 34),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2032 38),(R (R Z5260 u20 20) u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2826 63),Z6099,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z188,Z3879,Z7032,Z188⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z4841 u93 93),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 Z2219 108),(R Z5505 u126 126),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3012 u126 126),Z6258,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4132 u78 78),Z7226,(R (R Z403 u88 88) u104 104)⟩,⟨Z1344,Z4959,Z1344,Z1344⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5745 u96 96),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3238 63),(R Z6538 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4456,(R (R Z7523 u34 34) u88 88),(R u108 Z606 108)⟩,⟨Z1783,(R Z5096 u78 78),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z5954,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z6652 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z6887 u88 88),(R u65 Z65 65)⟩,⟨(R u90 (R u86 Z907 86) 90),Z4746,(R Z7758 u34 34),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2107,(R Z5296 u20 20),Z2107,Z2107⟩,⟨Z2875,(R Z6143 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z239 65),(R Z3984 u20 20),(R (R Z7088 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1155,Z4877,Z1155,Z1155⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5634,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3062 127),Z6318,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4186 u78 78) u126 126),(R Z7274 u104 104),(R u65 Z449 65)⟩,⟨Z1390,(R Z5000 u93 93),Z1390,Z1390⟩,⟨(R u108 Z2492 108),(R Z5827 u126 126),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3260 127),(R Z6562 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,(R (R Z4512 u93 93) u126 126),(R (R Z7546 u88 88) u104 104),Z676⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5143 u78 78) u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5995,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3500,Z6700,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z6949 u34 34) u88 88),(R u1 Z104 1)⟩,⟨Z965,(R (R Z4767 u78 78) u126 126),(R Z7800 u104 104),Z965⟩,⟨Z2134,Z5439,Z2134,Z2134⟩,⟨(R (R Z2911 u88 88) u104 104),Z6186,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),Z4038,(R (R Z7130 u34 34) u104 104),(R u15 Z314 15)⟩,⟨Z1247,Z4895,Z1247,Z1247⟩,⟨Z2338,(R (R Z5655 u93 93) u96 96),Z2338,Z2338⟩,⟨(R u108 Z3105 108),(R Z6390 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4238 u20 20),(R Z7356 u34 34),(R u90 Z505 90)⟩,⟨(R u90 Z1436 90),Z5040,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2532 113),Z5848,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z6594,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4550 u96 96) u126 126),(R Z7593 u34 34),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R Z5179 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2693 100),Z6027,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3561,Z6729,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z6804 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4688,(R Z7649 u34 34),(R u15 Z763 15)⟩,⟨Z1989,(R Z5240 u20 20),Z1989,Z1989⟩,⟨(R u38 Z2767 38),(R Z6074 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3860,(R Z6999 u34 34),(R u100 Z174 100)⟩,⟨Z1023,Z4811,Z1023,Z1023⟩,⟨(R u108 Z2176 108),Z5486,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2966,Z6230,Z2966,Z2966⟩⟩,⟨⟨Z367,Z4104,(R Z7181 u104 104),Z367⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4924 u20 20),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u38 Z2362 38),(R Z5732 u96 96),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3188,(R Z6456 u34 34),Z3188,Z3188⟩⟩,⟨⟨Z579,Z4358,(R Z7472 u104 104),Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5066 u20 20) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5872 u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R Z6631 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,(R Z6863 u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4728 u126 126),(R Z7744 u34 34),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,(R (R Z5264 u20 20) u96 96),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6112,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,Z7041,(R u1 Z201 1)⟩,⟨(R u86 Z1121 86),(R Z4846 u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2241,(R (R Z5587 u93 93) u96 96),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6270,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4148 u78 78) u96 96),(R Z7248 u34 34),(R u1 Z408 1)⟩,⟨Z1364,(R Z4965 u126 126),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5749 u96 96) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6542 u34 34) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4468 u126 126),(R (R Z7528 u34 34) u88 88),(R u108 Z610 108)⟩,⟨(R Z1789 u36 36),(R (R Z5101 u78 78) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z5963,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,Z6663,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z6897,(R u65 Z69 65)⟩,⟨(R Z939 u20 20),(R Z4750 u126 126),(R Z7767 u34 34),(R Z939 u20 20)⟩,⟨Z2112,(R (R Z5302 u20 20) u126 126),Z2112,Z2112⟩,⟨Z2880,Z6155,Z2880,Z2880⟩⟩,⟨⟨(R u38 Z256 38),Z4000,(R Z7093 u88 88),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z4881,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5638,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3073,(R Z6354 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z459,(R Z4204 u20 20),Z7287,Z459⟩,⟨Z1400,(R Z5008 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z5835,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6567 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4527 u96 96),(R (R Z7551 u88 88) u104 104),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2680,(R Z6002 u104 104),Z2680,Z2680⟩,⟨Z3517,Z6706,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z6956 u88 88),(R u65 Z126 65)⟩,⟨Z998,(R (R Z4773 u20 20) u96 96),Z7815,Z998⟩,⟨Z2143,(R (R Z5443 u93 93) u96 96),Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z6199,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4045 u126 126),(R Z7136 u34 34),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),Z4899,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,(R (R Z5660 u93 93) u96 96),Z2344,Z2344⟩,⟨(R u108 Z3111 108),(R Z6399 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4246 u20 20),(R Z7363 u104 104),(R u15 Z518 15)⟩,⟨(R Z1470 u30 30),Z5045,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),(R Z5852 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z6599,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4636,Z7601,(R u79 Z745 79)⟩,⟨(R u38 Z1926 38),(R Z5183 u78 78),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2707 49),Z6032,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,Z6736,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z6817,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4696,Z7665,(R u15 Z767 15)⟩,⟨Z2016,(R Z5245 u20 20),Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u126 126),Z6086,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z179,Z3866,Z7012,Z179⟩,⟨(R u86 Z1052 86),Z4830,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2180,Z5491,Z2180,Z2180⟩,⟨Z2979,(R Z6238 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z375,Z4114,(R (R Z7208 u88 88) u104 104),Z375⟩,⟨(R u90 Z1330 90),(R Z4933 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2366 38),(R Z5736 u96 96),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3200 u30 30),Z6472,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4366 u126 126),(R (R Z7494 u88 88) u104 104),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5070 u20 20) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2593,Z5903,Z2593,Z2593⟩,⟨Z3418,(R Z6640 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z6868 u104 104),(R u1 Z37 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4734 u20 20),(R (R Z7748 u34 34) u104 104),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z2046 38),(R Z5285 u20 20),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2850 127),(R Z6130 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3902 u78 78),(R Z7054 u88 88),(R u65 Z221 65)⟩,⟨Z1130,(R Z4852 u96 96),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5602 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3037 63),Z6282,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4168 u78 78),(R Z7253 u34 34),(R u1 Z424 1)⟩,⟨Z1371,Z4984,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6547 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4484 u93 93),(R Z7533 u88 88),(R u15 Z621 15)⟩,⟨(R u100 Z1798 100),(R Z5124 u78 78),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2636 113),(R Z5974 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z6672,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z6907 u34 34),Z88⟩,⟨Z949,(R (R Z4757 u78 78) u96 96),(R Z7778 u104 104),Z949⟩,⟨Z2119,(R (R Z5309 u20 20) u126 126),Z2119,Z2119⟩,⟨Z2885,Z6164,Z2885,Z2885⟩⟩,⟨⟨(R u86 Z276 86),(R Z4008 u96 96),Z7109,(R u86 Z276 86)⟩,⟨Z1191,Z4885,Z1191,Z1191⟩,⟨Z2318,Z5643,Z2318,Z2318⟩,⟨(R Z3092 u44 44),(R Z6370 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,(R (R Z4212 u20 20) u96 96),(R Z7308 u88 88),Z472⟩,⟨(R (R Z1420 u20 20) u26 26),Z5030,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z6574 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4536 u96 96),(R Z7562 u88 88),(R u15 Z726 15)⟩,⟨Z1871,(R Z5169 u78 78),Z1871,Z1871⟩,⟨(R u100 Z2685 100),Z6008,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z6713,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,Z6970,(R u65 Z130 65)⟩,⟨Z1005,(R Z4780 u20 20),(R Z7822 u104 104),Z1005⟩,⟨(R u108 Z2163 108),(R Z5451 u93 93),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2932 49),Z6204,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4052 u78 78),(R Z7145 u104 104),(R u79 Z335 79)⟩,⟨(R Z1287 u93 93),(R Z4903 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u38 Z2350 38),(R Z5685 u93 93),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3117 108),Z6414,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4318,(R Z7381 u104 104),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5050 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z5856 u126 126),Z2541,Z2541⟩,⟨Z3325,(R Z6604 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4648 u126 126),(R Z7612 u104 104),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),(R (R Z5189 u78 78) u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2727 113),Z6038,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,Z6744,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z6840 u34 34),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4712,Z7682,(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R (R Z5251 u20 20) u93 93),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6091,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3875,(R Z7020 u104 104),(R u100 Z183 100)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z4835,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2212 u44 44),Z5496,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3001 90),Z6246,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z390,(R Z4120 u126 126),(R Z7217 u34 34),Z390⟩,⟨(R u90 Z1334 90),Z4953,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5740 u96 96),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3234 63),Z6487,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4440,(R (R Z7505 u88 88) u104 104),(R u108 Z600 108)⟩,⟨(R u100 Z1753 100),(R (R Z5090 u78 78) u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2597 49),Z5923,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R Z6647 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,Z6880,(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4740 u96 96),(R (R Z7753 u34 34) u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z2084,(R Z5290 u20 20),Z2084,Z2084⟩,⟨Z2866,Z6136,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z232 65),Z3976,Z7080,(R u65 Z232 65)⟩,⟨Z1136,(R Z4856 u96 96),Z1136,Z1136⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5606 u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3051 127),Z6292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4178 u78 78),Z7261,(R u65 Z440 65)⟩,⟨Z1382,(R Z4990 u126 126),Z1382,Z1382⟩,⟨(R Z2476 u44 44),(R Z5822 u126 126),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6556 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4502 u93 93),(R (R Z7539 u88 88) u104 104),(R u15 Z634 15)⟩,⟨Z1817,(R (R Z5132 u78 78) u93 93),Z1817,Z1817⟩,⟨Z2658,(R Z5990 u34 34),Z2658,Z2658⟩,⟨Z3493,Z6694,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z6922 u34 34),(R u1 Z100 1)⟩,⟨Z953,(R Z4763 u78 78),Z7792,Z953⟩,⟨Z2128,(R Z5431 u93 93),Z2128,Z2128⟩,⟨(R Z2907 u88 88),Z6172,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4024,Z7115,(R u15 Z302 15)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4890,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2328,(R Z5649 u126 126),Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R (R Z6375 u88 88) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4228 u20 20),(R Z7333 u34 34),(R u90 Z488 90)⟩,⟨Z1428,(R Z5035 u126 126),Z1428,Z1428⟩,⟨(R u113 Z2528 113),Z5843,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6580,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4543 u96 96),(R Z7571 u104 104),(R u15 Z732 15)⟩,⟨Z1887,(R Z5174 u78 78),Z1887,Z1887⟩,⟨(R u100 Z2689 100),Z6019,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3553,(R Z6721 u34 34),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3832,Z6978,Z152⟩,⟨Z1012,Z4800,(R Z7830 u104 104),Z1012⟩,⟨Z2167,(R Z5457 u96 96),Z2167,Z2167⟩,⟨(R u113 Z2947 113),Z6211,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R Z7155 u104 104),(R u79 Z344 79)⟩,⟨(R u90 Z1318 90),(R (R Z4910 u78 78) u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2354,(R Z5700 u93 93),Z2354,Z2354⟩,⟨(R u63 Z3127 63),Z6434,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4328 u96 96),(R (R Z7404 u88 88) u104 104),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5054,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z5860,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z6618,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4660,Z7630,(R u79 Z754 79)⟩,⟨(R u38 Z1940 38),(R (R Z5211 u20 20) u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),Z6050,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6757 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z6799 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4678,(R (R Z7645 u34 34) u104 104),(R u15 Z760 15)⟩,⟨Z1977,(R Z5220 u20 20),Z1977,Z1977⟩,⟨Z2753,Z6068,Z2753,Z2753⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3854,(R (R Z6994 u34 34) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1020,Z4807,Z7851,Z1020⟩,⟨(R u108 Z2173 108),(R (R Z5463 u96 96) u126 126),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2958 113),Z6223,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z359,(R Z4080 u96 96),Z7170,Z359⟩,⟨(R u90 Z1323 90),(R Z4919 u78 78),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u38 Z2359 38),(R Z5729 u96 96),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),Z6443,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,Z4349,(R Z7449 u34 34),Z567⟩,⟨(R Z1630 u30 30),(R (R (R Z5061 u20 20) u78 78) u93 93),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z6627,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R Z6847 u34 34),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4722,(R Z7739 u34 34),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2033 38),(R (R Z5261 u20 20) u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2834 127),Z6104,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3880,Z7034,Z194⟩,⟨(R u86 Z1112 86),(R Z4842 u93 93),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2223 108),Z5506,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4140 u78 78),(R Z7228 u34 34),(R (R Z404 u88 88) u104 104)⟩,⟨Z1345,Z4962,Z1345,Z1345⟩,⟨Z2401,(R (R Z5746 u96 96) u126 126),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z6539 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4460,(R (R (R Z7524 u34 34) u88 88) u104 104),(R u108 Z607 108)⟩,⟨(R Z1786 u36 36),(R Z5098 u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z5955,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,Z6658,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z6889,(R u65 Z66 65)⟩,⟨(R u90 (R u86 Z908 86) 90),Z4747,(R Z7764 u34 34),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2108,(R (R Z5297 u20 20) u126 126),Z2108,Z2108⟩,⟨Z2877,(R Z6144 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z244,Z3990,(R Z7089 u88 88),Z244⟩,⟨Z1167,Z4878,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5635,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3063 127),Z6342,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4188 u78 78) u126 126),(R Z7275 u104 104),(R u65 Z450 65)⟩,⟨Z1392,(R Z5004 u96 96),Z1392,Z1392⟩,⟨(R u108 Z2493 108),Z5832,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3261 127),(R Z6563 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4522 u96 96),(R (R Z7548 u88 88) u104 104),Z689⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5144 u78 78) u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5996,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3501,Z6702,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R Z6950 u88 88),(R u65 Z115 65)⟩,⟨Z966,(R Z4769 u20 20),(R Z7801 u104 104),Z966⟩,⟨Z2135,Z5440,Z2135,Z2135⟩,⟨Z2912,(R Z6194 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z4040,(R Z7131 u34 34),(R u15 Z315 15)⟩,⟨Z1248,Z4896,Z1248,Z1248⟩,⟨Z2339,(R (R Z5656 u93 93) u96 96),Z2339,Z2339⟩,⟨(R u108 Z3107 108),(R Z6391 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4240 u20 20),(R Z7358 u34 34),(R Z507 u78 78)⟩,⟨(R Z1445 u96 96),Z5042,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2533 113),(R Z5849 u126 126),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6595,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4551 u96 96) u126 126),(R Z7596 u34 34),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R Z5180 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2695,Z6028,Z2695,Z2695⟩,⟨Z3572,Z6730,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z6808 u34 34),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4690 u126 126),(R Z7650 u34 34),(R u15 Z764 15)⟩,⟨Z2001,(R Z5241 u20 20),Z2001,Z2001⟩,⟨(R Z2775 u22 22),(R Z6075 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z175,Z3861,(R Z7002 u104 104),Z175⟩,⟨(R Z1044 u22 22),(R Z4812 u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2177 108),(R Z5487 u126 126),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2968,Z6231,Z2968,Z2968⟩⟩,⟨⟨Z369,Z4106,(R Z7192 u34 34),Z369⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4926 u20 20) u96 96),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2363 38),(R Z5733 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3194,Z6459,Z3194,Z3194⟩⟩,⟨⟨Z586,Z4360,Z7486,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5067 u20 20) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),Z5879,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,(R Z6632 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z6865 u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4730 u126 126),(R Z7745 u34 34),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,(R (R Z5265 u20 20) u96 96),Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R Z6114 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R Z7043 u34 34),(R u1 Z211 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4847 u93 93),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u108 Z2269 108),(R Z5596 u93 93),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3025 63),Z6272,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4158 u78 78),(R Z7249 u34 34),(R u1 Z411 1)⟩,⟨Z1366,(R Z4979 u93 93),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5750 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6543 u34 34) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4470 u93 93) u96 96),(R (R Z7529 u34 34) u88 88),(R u108 Z611 108)⟩,⟨Z1791,(R (R Z5116 u78 78) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z5966,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z6667,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z6898,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R (R Z4751 u20 20) u78 78),(R Z7768 u34 34),(R Z940 u20 20)⟩,⟨Z2113,(R Z5303 u20 20),Z2113,Z2113⟩,⟨Z2882,Z6156,Z2882,Z2882⟩⟩,⟨⟨(R u38 Z262 38),(R Z4002 u93 93),(R Z7094 u88 88),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R Z4882 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2291 108),Z5639,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3080,(R (R Z6362 u34 34) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z460,(R (R Z4206 u20 20) u93 93),Z7288,Z460⟩,⟨Z1401,(R Z5009 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z5836 u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z6568 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4528 u96 96),(R Z7553 u88 88),(R Z695 u30 30)⟩,⟨(R u100 Z1860 100),(R Z5165 u78 78),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),(R Z6003 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3519,Z6707,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z6957 u88 88),(R u65 Z127 65)⟩,⟨Z999,(R Z4776 u20 20),Z7816,Z999⟩,⟨Z2146,(R Z5447 u93 93),Z2146,Z2146⟩,⟨(R u49 Z2921 49),Z6200,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4046 u126 126),(R Z7138 u104 104),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R Z4900 u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R (R Z5661 u93 93) u96 96),Z2345,Z2345⟩,⟨(R u108 Z3113 108),(R Z6410 u34 34),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4248 u20 20),Z7368,(R u15 Z519 15)⟩,⟨(R Z1471 u30 30),(R Z5046 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),Z5853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6600,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),Z4640,Z7604,(R u79 Z746 79)⟩,⟨(R u38 Z1927 38),(R (R Z5186 u78 78) u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2713 49),Z6034,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3585,(R Z6738 u34 34),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z6819 u34 34),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4704,(R Z7669 u104 104),(R u15 Z768 15)⟩,⟨Z2019,(R (R Z5246 u20 20) u126 126),Z2019,Z2019⟩,⟨Z2806,Z6087,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z180 100),Z3868,Z7013,(R u100 Z180 100)⟩,⟨(R u86 Z1053 86),Z4831,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2182,Z5492,Z2182,Z2182⟩,⟨(R Z2989 u26 26),(R Z6240 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z377,Z4115,(R Z7211 u88 88),Z377⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4934 u20 20),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2367,(R (R Z5737 u96 96) u126 126),Z2367,Z2367⟩,⟨(R Z3201 u30 30),Z6478,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4368 u126 126),(R Z7500 u88 88),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5071 u20 20) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z5907,Z2594,Z2594⟩,⟨Z3432,(R Z6642 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z6870,(R u1 Z38 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4736,(R (R Z7750 u34 34) u104 104),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2050,(R Z5286 u20 20),Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6131 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3915,(R Z7058 u34 34),(R u65 Z225 65)⟩,⟨Z1132,(R Z4853 u96 96),Z1132,Z1132⟩,⟨(R u108 Z2274 108),(R Z5603 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3045 127),Z6286,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4172 u78 78),(R Z7254 u34 34),(R u1 Z426 1)⟩,⟨Z1375,Z4987,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5818,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6548 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4488 u93 93),(R Z7535 u88 88),(R u15 Z622 15)⟩,⟨(R u100 Z1799 100),(R Z5125 u78 78),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2645,(R Z5975 u88 88),Z2645,Z2645⟩,⟨Z3488,Z6690,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z6910 u104 104),(R u1 Z89 1)⟩,⟨Z950,(R Z4760 u78 78),(R Z7779 u104 104),Z950⟩,⟨Z2121,(R Z5310 u20 20),Z2121,Z2121⟩,⟨Z2886,Z6167,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z285 86),Z4018,Z7110,(R u86 Z285 86)⟩,⟨Z1192,Z4886,Z1192,Z1192⟩,⟨Z2319,Z5644,Z2319,Z2319⟩,⟨Z3093,(R Z6372 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z480 u26 26),(R Z4222 u20 20),(R (R Z7310 u34 34) u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1422 90),Z5032,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2525 113),Z5840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z6575 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4538 u96 96),(R Z7563 u88 88),(R u15 Z727 15)⟩,⟨(R u38 Z1873 38),(R Z5170 u78 78),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2686,Z6014,Z2686,Z2686⟩,⟨Z3545,Z6714,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R Z6972 u34 34),Z139⟩,⟨Z1006,(R Z4781 u20 20),(R Z7827 u104 104),Z1006⟩,⟨(R u108 Z2164 108),(R Z5452 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2940 113),(R Z6206 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4054 u20 20),Z7149,(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4904 u20 20) u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2351,(R Z5689 u93 93),Z2351,Z2351⟩,⟨Z3119,Z6416,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),(R Z4322 u93 93),Z7393,(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5051,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z5857,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z4650,(R Z7614 u104 104),(R u79 Z751 79)⟩,⟨(R u38 Z1934 38),(R Z5190 u78 78),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2731 113),Z6040,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,Z6746,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R Z6841 u34 34) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4714,Z7683,(R (R Z810 u78 78) u96 96)⟩,⟨(R Z2027 u104 104),(R (R Z5254 u20 20) u93 93),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6092,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3876,(R Z7021 u104 104),(R u100 Z185 100)⟩,⟨(R u86 Z1108 86),Z4836,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2214 u44 44),(R Z5498 u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3006 90),Z6248,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4122 u20 20) u78 78),Z7219,(R Z400 u88 88)⟩,⟨(R u90 Z1338 90),(R Z4954 u93 93),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5741 u96 96),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3235 63),(R Z6534 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4442,(R Z7509 u88 88),(R u108 Z601 108)⟩,⟨(R Z1763 u102 102),(R (R Z5091 u78 78) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),Z5931,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R Z6648 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z6881,(R u65 Z62 65)⟩,⟨(R u90 (R u86 Z901 86) 90),Z4743,(R Z7755 u34 34),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2096,(R Z5292 u20 20),Z2096,Z2096⟩,⟨Z2871,Z6138,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),(R Z3978 u78 78),(R Z7083 u88 88),(R u65 Z233 65)⟩,⟨Z1145,(R Z4857 u96 96),Z1145,Z1145⟩,⟨(R u108 Z2280 108),(R (R Z5607 u96 96) u126 126),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3056 127),(R Z6294 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4180 u78 78),Z7268,(R u65 Z441 65)⟩,⟨Z1387,(R (R Z4991 u93 93) u96 96),Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z5824,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6558 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4504 u93 93),(R Z7542 u88 88),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5140 u78 78) u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2668 u36 36),(R Z5991 u34 34),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,Z6695,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z6925 u104 104),(R u1 Z101 1)⟩,⟨Z960,(R Z4764 u78 78),Z7793,Z960⟩,⟨Z2130,(R Z5432 u96 96),Z2130,Z2130⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6178 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z4028,Z7116,(R u15 Z305 15)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4891,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2329,Z5650,Z2329,Z2329⟩,⟨(R Z3097 u44 44),(R Z6378 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4230 u20 20),Z7334,(R u90 Z495 90)⟩,⟨Z1429,Z5036,Z1429,Z1429⟩,⟨(R u113 Z2529 113),Z5844,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z6587,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4544 u96 96),(R Z7588 u34 34),(R u15 Z734 15)⟩,⟨Z1911,(R Z5175 u78 78),Z1911,Z1911⟩,⟨(R u100 Z2690 100),Z6022,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3555,(R Z6724 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3842,Z6979,(R Z162 u20 20)⟩,⟨Z1016,(R Z4801 u93 93),(R Z7831 u104 104),Z1016⟩,⟨Z2169,(R Z5458 u96 96),Z2169,Z2169⟩,⟨(R u113 Z2952 113),Z6212,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4070,(R Z7156 u104 104),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4915 u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2355,(R Z5705 u93 93),Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z6435,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4338,(R Z7407 u88 88),(R u79 Z556 79)⟩,⟨Z1623,(R Z5055 u126 126),Z1623,Z1623⟩,⟨(R u49 Z2548 49),(R Z5861 u126 126),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,Z6619,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z755 79),Z4662,Z7631,(R u79 Z755 79)⟩,⟨(R u38 Z1944 38),(R Z5215 u20 20),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2739 113),(R Z6062 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z6760,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z6802 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),Z4680,(R Z7646 u34 34),(R u15 Z761 15)⟩,⟨Z1978,(R (R Z5221 u20 20) u126 126),Z1978,Z1978⟩,⟨(R u38 Z2756 38),Z6070,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z172,Z3858,(R Z6997 u34 34),Z172⟩,⟨(R Z1021 u88 88),Z4809,Z7852,(R Z1021 u88 88)⟩,⟨(R u108 Z2174 108),Z5481,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2961,Z6226,Z2961,Z2961⟩⟩,⟨⟨Z365,Z4092,Z7171,Z365⟩,⟨(R u90 Z1324 90),(R (R Z4920 u78 78) u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,(R Z5730 u96 96),Z2360,Z2360⟩,⟨(R (R Z3175 u93 93) u126 126),Z6446,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z573,Z4354,(R Z7470 u104 104),Z573⟩,⟨Z1631,(R (R (R Z5062 u20 20) u78 78) u96 96),Z1631,Z1631⟩,⟨(R u113 Z2571 113),(R Z5870 u126 126),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3395,Z6628,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z6849 u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4724,(R Z7740 u34 34),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2034 38),(R (R Z5262 u20 20) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2837 127),Z6106,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,Z7035,(R u1 Z199 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z4844 u93 93),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u108 Z2224 108),(R Z5507 u126 126),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z6262,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4144 u78 78) u93 93),Z7235,(R (R Z405 u88 88) u104 104)⟩,⟨Z1355,Z4963,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5747 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6540 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z608,Z4464,(R (R Z7525 u34 34) u88 88),Z608⟩,⟨(R Z1787 u36 36),(R Z5099 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z5959,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,Z6659,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R Z6891 u34 34),(R u65 Z67 65)⟩,⟨Z917,Z4748,(R Z7765 u34 34),Z917⟩,⟨Z2109,(R Z5299 u20 20),Z2109,Z2109⟩,⟨Z2878,Z6148,Z2878,Z2878⟩⟩,⟨⟨Z247,Z3992,(R Z7091 u88 88),Z247⟩,⟨Z1168,Z4879,Z1168,Z1168⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5636,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3068,Z6346,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4194 u20 20),(R Z7276 u104 104),(R u65 Z452 65)⟩,⟨Z1393,(R Z5005 u96 96),Z1393,Z1393⟩,⟨(R Z2504 u104 104),Z5833,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6564 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4524 u96 96),(R (R Z7549 u88 88) u104 104),(R Z692 u30 30)⟩,⟨(R u100 Z1854 100),(R (R Z5145 u78 78) u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5998,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3503,Z6703,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R (R Z6952 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z967,(R Z4771 u20 20),Z7805,Z967⟩,⟨Z2136,Z5441,Z2136,Z2136⟩,⟨(R u49 Z2914 49),(R Z6195 u34 34),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4042,(R Z7133 u34 34),(R u15 Z317 15)⟩,⟨(R Z1259 u26 26),(R Z4897 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R (R Z5658 u93 93) u96 96),Z2342,Z2342⟩,⟨Z3108,(R Z6395 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z512,(R Z4242 u20 20),(R Z7360 u34 34),Z512⟩,⟨Z1464,Z5043,Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z5850,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6596,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4552 u96 96) u126 126),Z7597,(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R Z5181 u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,Z6030,Z2700,Z2700⟩,⟨Z3575,Z6731,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z6811 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4692 u126 126),(R Z7651 u34 34),(R u15 Z765 15)⟩,⟨Z2002,(R Z5243 u20 20),Z2002,Z2002⟩,⟨(R u86 Z2783 86),(R Z6076 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u100 Z177 100),Z3863,Z7005,(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),(R Z4826 u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2178 108),Z5488,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2971,Z6232,Z2971,Z2971⟩⟩,⟨⟨Z370,Z4108,(R Z7203 u88 88),Z370⟩,⟨(R u90 Z1328 90),(R Z4929 u20 20),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2364,(R Z5734 u96 96),Z2364,Z2364⟩,⟨Z3198,Z6460,Z3198,Z3198⟩⟩,⟨⟨(R Z587 u44 44),Z4362,(R Z7489 u88 88),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5068 u20 20) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z5890,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R Z6638 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z6866 u104 104),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4732 u126 126),(R Z7746 u34 34),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2044 38),(R (R Z5266 u20 20) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2847 127),(R Z6116 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3886,(R Z7046 u104 104),(R u1 Z212 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4848 u93 93) u126 126),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5600 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3031 63),Z6278,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4160 u78 78),(R (R Z7250 u34 34) u104 104),(R u1 Z414 1)⟩,⟨Z1369,(R Z4980 u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5751 u96 96) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6544 u34 34) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z612,(R (R Z4472 u93 93) u96 96),(R (R Z7530 u34 34) u88 88),Z612⟩,⟨(R u100 Z1796 100),(R Z5120 u78 78),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z5968,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z6670,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z6900,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z4753 u78 78),Z7773,(R Z941 u20 20)⟩,⟨Z2115,(R Z5307 u20 20),Z2115,Z2115⟩,⟨Z2883,Z6159,Z2883,Z2883⟩⟩,⟨⟨(R u38 Z265 38),(R Z4004 u93 93),(R Z7100 u104 104),(R u38 Z265 38)⟩,⟨(R Z1180 u88 88),Z4883,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,Z5640,Z2295,Z2295⟩,⟨Z3082,(R (R Z6363 u34 34) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z463,(R (R Z4208 u20 20) u93 93),Z7289,Z463⟩,⟨Z1404,(R Z5010 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R Z5837 u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z6570,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4530 u96 96),(R Z7556 u88 88),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5166 u78 78),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2682,(R Z6004 u104 104),Z2682,Z2682⟩,⟨Z3524,Z6710,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z6958 u88 88),(R u65 Z128 65)⟩,⟨Z1000,(R Z4777 u20 20),(R Z7819 u104 104),Z1000⟩,⟨Z2155,(R Z5448 u93 93),Z2155,Z2155⟩,⟨(R u49 Z2926 49),Z6202,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4047 u126 126),Z7143,(R u79 Z331 79)⟩,⟨(R u90 Z1271 90),Z4901,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,(R (R (R Z5662 u93 93) u96 96) u126 126),Z2347,Z2347⟩,⟨(R u108 Z3114 108),(R Z6411 u34 34),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4250 u20 20) u126 126),(R Z7379 u104 104),(R u15 Z531 15)⟩,⟨Z1553,Z5047,Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z5854,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z6602 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),Z4644,(R Z7605 u104 104),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),(R Z5187 u78 78),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2717 49),Z6035,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R Z6741 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z6822 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z4708 u126 126),(R Z7670 u104 104),(R u79 Z789 79)⟩,⟨Z2022,(R (R (R Z5247 u20 20) u93 93) u96 96),Z2022,Z2022⟩,⟨(R u63 Z2808 63),Z6088,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z181,Z3873,(R Z7018 u104 104),Z181⟩,⟨(R u86 Z1059 86),Z4832,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2187,(R Z5493 u126 126),Z2187,Z2187⟩,⟨(R Z2990 u26 26),Z6242,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z378,Z4116,(R Z7212 u88 88),Z378⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4935 u20 20),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u38 Z2368 38),(R Z5738 u96 96),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u30 30),Z6479,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4426 u96 96),(R (R Z7502 u34 34) u88 88),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5072 u20 20) u78 78) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5915 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3433,(R Z6643 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z6873,(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4738,(R (R Z7751 u34 34) u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2055 u36 36),(R Z5288 u20 20),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2855,(R Z6132 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),(R Z3970 u126 126),Z7066,(R u65 Z226 65)⟩,⟨Z1133,(R Z4854 u96 96),Z1133,Z1133⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5604 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3049 127),Z6288,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4174 u78 78),(R Z7255 u34 34),(R u65 Z434 65)⟩,⟨Z1376,Z4988,Z1376,Z1376⟩,⟨Z2454,Z5819,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z6554 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4498 u93 93),(R Z7537 u88 88),(R u15 Z630 15)⟩,⟨(R u100 Z1800 100),(R (R Z5126 u78 78) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2647,Z5978,Z2647,Z2647⟩,⟨Z3489,Z6691,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z6913,(R u1 Z91 1)⟩,⟨Z951,(R Z4761 u78 78),(R Z7780 u104 104),Z951⟩,⟨Z2122,(R (R Z5311 u20 20) u126 126),Z2122,Z2122⟩,⟨Z2896,Z6168,Z2896,Z2896⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4020,(R Z7111 u104 104),(R (R Z295 u78 78) u102 102)⟩,⟨Z1202,Z4887,Z1202,Z1202⟩,⟨Z2326,Z5647,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R (R Z6373 u88 88) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4224 u20 20),(R Z7311 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1423 90),Z5033,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2526 113),Z5841,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z6576 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4540 u96 96),(R Z7564 u88 88),(R u15 Z730 15)⟩,⟨(R u38 Z1875 38),(R Z5172 u78 78),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2687 100),Z6016,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3546,(R Z6717 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z6974,Z141⟩,⟨Z1010,(R Z4782 u20 20),(R Z7828 u104 104),Z1010⟩,⟨(R u108 Z2165 108),(R (R Z5453 u93 93) u126 126),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2943 113),(R Z6207 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4056 u20 20),(R Z7152 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1316 90),(R Z4906 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2352,(R Z5690 u93 93),Z2352,Z2352⟩,⟨Z3124,Z6418,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4326 u96 96),Z7395,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z5858,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,Z6614,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z4656,(R Z7615 u104 104),(R u79 Z752 79)⟩,⟨(R u38 Z1938 38),(R Z5209 u20 20),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2732 113),Z6042,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,Z6747,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R Z6842 u34 34),(R u65 Z26 65)⟩,⟨Z811,Z4716,Z7685,Z811⟩,⟨(R Z2028 u104 104),(R (R Z5255 u20 20) u93 93),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6095,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3877,Z7024,(R u100 Z186 100)⟩,⟨(R u86 Z1109 86),(R Z4837 u126 126),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u108 Z2217 108),Z5503,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3007 90),(R Z6254 u34 34),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4124 u20 20) u78 78),(R Z7220 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z4955 u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z5742 u96 96) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3236 63),(R Z6535 u34 34),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z602,Z4446,(R Z7510 u88 88),Z602⟩,⟨Z1765,(R Z5094 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2607 49),Z5938,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3452,(R Z6650 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,Z6883,(R u65 Z63 65)⟩,⟨(R u86 Z902 86),Z4744,(R Z7756 u34 34),(R u86 Z902 86)⟩,⟨Z2104,(R Z5294 u20 20),Z2104,Z2104⟩,⟨Z2872,Z6140,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),(R Z3980 u78 78),(R (R Z7085 u34 34) u88 88),(R u65 Z237 65)⟩,⟨Z1148,(R (R Z4858 u96 96) u126 126),Z1148,Z1148⟩,⟨(R u108 Z2281 108),Z5628,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3057 127),Z6298,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u78 78),Z7269,(R u65 Z446 65)⟩,⟨Z1388,(R Z4994 u93 93),Z1388,Z1388⟩,⟨Z2478,Z5825,Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z6559 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4508 u93 93),(R Z7544 u88 88),(R u79 Z659 79)⟩,⟨(R u100 Z1847 100),(R (R Z5141 u78 78) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2669 u20 20),(R Z5992 u34 34),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3496,Z6696,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,Z6929,(R u1 Z102 1)⟩,⟨Z961,(R Z4765 u78 78),Z7794,Z961⟩,⟨Z2131,Z5436,Z2131,Z2131⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6179 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4034,(R Z7128 u34 34),(R u15 Z308 15)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4892,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2330,(R Z5651 u126 126),Z2330,Z2330⟩,⟨Z3099,(R Z6386 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z499 90),(R Z4232 u20 20),(R Z7354 u34 34),(R u90 Z499 90)⟩,⟨(R u90 Z1434 90),Z5037,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2530 113),(R Z5846 u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z6588,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4546 u96 96),(R (R Z7590 u34 34) u104 104),(R u15 Z737 15)⟩,⟨Z1912,(R Z5176 u78 78),Z1912,Z1912⟩,⟨Z2691,Z6023,Z2691,Z2691⟩,⟨Z3559,Z6727,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3843,Z6980,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1017 u88 88),(R Z4802 u96 96),(R Z7832 u104 104),(R Z1017 u88 88)⟩,⟨Z2170,(R Z5460 u96 96),Z2170,Z2170⟩,⟨(R u113 Z2953 113),Z6218,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4072,(R Z7157 u104 104),Z349⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4916 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2356 38),(R Z5725 u96 96),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3139 63),Z6436,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,(R Z7424 u34 34),(R u79 Z557 79)⟩,⟨(R Z1627 u30 30),(R Z5056 u126 126),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2550 49),(R Z5862 u126 126),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),Z4664,Z7632,(R u79 Z757 79)⟩,⟨(R u38 (R Z1945 u34 34) 38),(R Z5216 u20 20),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u113 Z2743 113),(R Z6063 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z6786 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36492 ok36492)
